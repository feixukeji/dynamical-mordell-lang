import TwoPrimeBound
import ShortCycle

/-! Under the wandering hypothesis all returning prime curves are
lines and their periods divide two. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

variable {f : space K ⟶ space K} [IsDominant f] [IsFinite f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {w : space K} (hw : w ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] w))

omit [IsAlgClosed K] [CharZero K] in
theorem ReturningPrime.next {x : space K} (hx : ReturningPrime f x) : ReturningPrime f (f x) := by
  obtain ⟨hx,n,hn,hs⟩ := hx
  refine ⟨(height_image (base K) f x).trans hx,n,hn,?_⟩
  have he : ⇑(morphismIterate f n) = (⇑f)^[n] := funext (iterate_apply _ _)
  rw [he] at hs ⊢
  exact singleton_next _ f.surjective hn hs

include hf hd hp hw hi

theorem prime_square {x : space K} (hx : ReturningPrime f x) :
    (⇑(morphismIterate f 2)) ⁻¹' {x} = {x} := by
  have he := returning_prime_cap hf hd hp hw hi hx hx.next hx.next.next
  obtain ⟨_,n,hn,hs⟩ := hx
  rw [show ⇑(morphismIterate f n) = (⇑f)^[n] from funext (iterate_apply _ _)] at hs
  rw [show ⇑(morphismIterate f 2) = (⇑f)^[2] from funext (iterate_apply _ _)]
  exact short_cycle _ f.surjective hn hs he

theorem returning_line {x : space K} (hx : ReturningPrime f x) :
    ∃ l : Line K, closure {x} = l.carrier ∧ (⇑(morphismIterate f 2)) ⁻¹' l.carrier = l.carrier := by
  have hs := prime_square hf hd hp hw hi hx
  obtain ⟨_,hw',hi'⟩ := wandering_return hf hw hi 2 (by decide)
  have := iterate_dominant f 2
  have hp' := polarized_iterate f hp 2
  obtain ⟨g⟩ := exists_planeForms _ hp'
  obtain ⟨_,_,_,l,hl⟩ := invariant_factor g (iterate_over f _ hf 2)
    (one_lt_pow₀ hd (by decide : (2:ℕ) ≠ 0)) hp' hw' hi' hx.1 hs
  exact ⟨l,hl,by rw [← hl]; exact closure_singleton_fibre _ hs⟩

theorem invariant_iff_square_line : InvariantCurve f ↔
    ∃ l : Line K, (⇑(morphismIterate f 2)) ⁻¹' l.carrier = l.carrier := by
  constructor
  · intro h
    obtain ⟨x,n,hx,hn,hs⟩ := prime_return_of_invariant f h
    obtain ⟨l,_,hl⟩ := returning_line hf hd hp hw hi (x := x) ⟨hx,n,hn,hs⟩
    exact ⟨l,hl⟩
  rintro ⟨l,hl⟩
  exact invariantCurve_of_iterate_line f 2 (by decide) l hl

theorem preimage_prime_next {x : space K} (hx : ReturningPrime f x) :
    (⇑f) ⁻¹' closure {x} = closure {f x} := by
  have hs := prime_square hf hd hp hw hi hx
  have hfx : f (f x) = x := hs.ge (mem_singleton x)
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  ext y
  rw [mem_preimage,← specializes_iff_mem_closure,← specializes_iff_mem_closure]
  constructor
  · intro hy
    obtain ⟨z,hz,he⟩ := Flat.generalizingMap f hy
    obtain ⟨a,rfl⟩ := f.surjective z
    have ha : a = x := hs.le he
    exact ha ▸ hz
  · intro hy
    simpa only [hfx] using hy.map f.continuous

theorem no_curve_iff_no_lines : ¬ InvariantCurve f ↔ NoInvariantLines f := by
  refine ⟨no_lines_of_no_curve f,?_⟩
  intro hn h
  obtain ⟨x,n,hx,ha,hs⟩ := prime_return_of_invariant f h
  have hr : ReturningPrime f x := ⟨hx,n,ha,hs⟩
  obtain ⟨l,hl,_⟩ := returning_line hf hd hp hw hi hr
  obtain ⟨m,hm,_⟩ := returning_line hf hd hp hw hi hr.next
  have hfx : f (f x) = x := (prime_square hf hd hp hw hi hr).ge (mem_singleton x)
  apply hn {l,m} (by simp) (by simp)
  have eq : (⋃ a ∈ ({l,m} : Set (Line K)), a.carrier) = l.carrier ∪ m.carrier := by
    ext z; simp
  rw [eq,← hl,← hm,preimage_union]
  rw [preimage_prime_next hf hd hp hw hi hr,preimage_prime_next hf hd hp hw hi hr.next,
    hfx,union_comm]

end DML.ProjectivePlane
