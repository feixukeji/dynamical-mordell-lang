import StrictCycles
import TwoLineOrder

/-! A deficient cycle rules out every returning pencil at its
vertex and lies on at most one returning line. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
open DML.Extension

include hf hd hp

theorem StrictReturns.no_pencil {p : space K} (h : StrictReturns f p d)
    (hc : IsClosed {p}) {a : ℕ} (ha : 0 < a) :
    ¬ Pencil (morphismIterate f a) p (d^a) := by
  intro hpen
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f a).1
  have := iterate_dominant f a
  obtain ⟨hs,ho⟩ := (pencil_iff_full _ (iterate_over f _ hf a) (one_lt_pow₀ hd ha.ne')
    (polarized_iterate f hp a) hc).mp hpen
  change DML.Extension.fibreIdeal (morphismIterate (morphismIterate f a) 1) p ≤ _ at ho
  rw [iterate_mul_hom,mul_one] at ho
  exact h a ha ((iterate_apply f a p).symm.trans (hs.ge (mem_singleton p))) ho

theorem StrictReturns.unique_line {p : space K} (h : StrictReturns f p d)
    (hm : p ∈ maximalCycles f d) (l m : Line K) (hl : p ∈ l.carrier) (hm' : p ∈ m.carrier)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hla : (⇑(morphismIterate f a)) ⁻¹' l.carrier = l.carrier)
    (hmb : (⇑(morphismIterate f b)) ⁻¹' m.carrier = m.carrier) :
    l.carrier = m.carrier := by
  by_contra hne
  obtain ⟨hc,k,hk,hr,hu,_⟩ := hm
  let n := k*(a*b)
  have hn : 0 < n := Nat.mul_pos hk (Nat.mul_pos ha hb)
  have hr' : (⇑f)^[n] p = p := (singleton_return f hr hu (a*b) p).mpr rfl
  have hl' := line_invariant_iterate l _ hla (k*b)
  have hm'' := line_invariant_iterate m _ hmb (k*a)
  rw [iterate_mul_hom, show a*(k*b) = n by unfold n; ring] at hl'
  rw [iterate_mul_hom, show b*(k*a) = n by unfold n; ring] at hm''
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  have := iterate_dominant f n
  have ho := two_line_order (iterate_over f _ hf n) (one_lt_pow₀ hd hn.ne')
    (polarized_iterate f hp n) l m hne hl' hm'' hc hl hm' ((iterate_apply f n p).trans hr')
  change DML.Extension.fibreIdeal (morphismIterate (morphismIterate f n) 1) p ≤ _ at ho
  rw [iterate_mul_hom,mul_one] at ho
  exact h n hn hr' ho

end DML.ProjectivePlane
