import QuadraticPair
import AbsoluteDML
import ReturningLines

/-! A quadratic failure has at most one returning prime curve.
If it exists, the prime and its supporting line are already fixed. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension

omit [CharZero K] [IsAlgClosed K] in
theorem line_returning_prime [IsFinite f] (l : Line K)
    (n : ℕ) (hn : 0 < n) (hl : (⇑(morphismIterate f n)) ⁻¹' l.carrier = l.carrier) :
    ∃ x : space K, ReturningPrime f x ∧ closure {x} = l.carrier := by
  have := Line.integral_source K
  have := l.closed_immersion
  let x := l.incl (genericPoint (source K))
  have hx : Order.height x = 1 := by
    unfold x
    rw [l.incl.height_of_isClosedImmersion]
    have h := Scheme.dim_eq_height (x := genericPoint (source K))
      (fun w => genericPoint_specializes w)
    exact WithBot.coe_eq_coe.mp (h.symm.trans (Line.source_dim K))
  have hc : closure {x} = l.carrier := by
    have h := (genericPoint_spec (source K)).image l.incl.continuous
    rw [image_univ,l.incl.isClosedMap.isClosed_range.closure_eq] at h
    exact h
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  let g := morphismIterate f n
  have hx' : x ∈ l.carrier := hc.le (subset_closure rfl)
  have hgx : g x = x := prime_eq_of_mem hx ((height_image (base K) g _).trans hx)
    (hc.ge (hl.ge hx'))
  refine ⟨x,⟨hx,n,hn,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hgx)⟩,hc⟩
  intro y hy
  change g y = x at hy
  have hy' : Order.height y = 1 := (height_image (base K) g y).symm.trans (hy ▸ hx)
  exact prime_eq_of_mem hx hy' (hc.ge (hl.le (show g y ∈ l.carrier from hy.symm ▸ hx')))

variable (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (bad : ¬ FieldDML (base K) f hf)

include hf hp bad

theorem quadratic_prime_fixed {x : space K} (hx : ReturningPrime f x) :
    f x = x ∧ ∃ l : Line K, closure {x} = l.carrier ∧ (⇑f) ⁻¹' l.carrier = l.carrier := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨_,_,_,⟨w,hw,hi⟩,_⟩ := closed_obstruction f hf bad
  have hd := (by decide : 1 < (2:ℕ))
  obtain ⟨l,hl,_⟩ := returning_line hf hd hp hw hi hx
  obtain ⟨m,hm,_⟩ := returning_line hf hd hp hw hi hx.next
  have hback : (⇑f) ⁻¹' l.carrier = m.carrier := by
    rw [← hl,← hm,preimage_prime_next hf hd hp hw hi hx]
  have hnext : (⇑f) ⁻¹' m.carrier = l.carrier := by
    have hfx : f (f x) = x := (prime_square hf hd hp hw hi hx).ge (mem_singleton x)
    rw [← hl,← hm,preimage_prime_next hf hd hp hw hi hx.next,hfx]
  have heq : l.carrier = m.carrier := by
    by_contra hne
    exact bad (quadratic_pair_field hf hp l m hne (Or.inr ⟨hback,hnext⟩))
  have hfix : f x = x :=
    (show IsGenericPoint (f x) (closure {x}) from hm.trans (heq.symm.trans hl.symm)).eq
      (show IsGenericPoint x (closure {x}) from rfl)
  exact ⟨hfix,l,hl,hback.trans heq.symm⟩

theorem quadratic_prime_unique {x y : space K} (hx : ReturningPrime f x)
    (hy : ReturningPrime f y) : x = y := by
  obtain ⟨_,l,hl,hl'⟩ := quadratic_prime_fixed hf hp bad hx
  obtain ⟨_,m,hm,hm'⟩ := quadratic_prime_fixed hf hp bad hy
  have heq : l.carrier = m.carrier := by
    by_contra hne
    exact bad (quadratic_pair_field hf hp l m hne (Or.inl ⟨hl',hm'⟩))
  exact (show IsGenericPoint x (closure {y}) from hl.trans (heq.trans hm.symm)).eq
    (show IsGenericPoint y (closure {y}) from rfl)

end DML.ProjectivePlane
