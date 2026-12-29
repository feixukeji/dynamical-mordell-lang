import ClosedAttraction
import QuadraticPencil

/-! Apply the quadratic local alternative to an arbitrary-extension
counterexample. Here the singleton-return points are already fixed. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (hfix : ∀ z ∈ exceptionalPoints f, (⇑f) ⁻¹' {z} = {z})
    (hn : ∀ l : Line K, (⇑f) ⁻¹' l.carrier ≠ l.carrier)

include hf hp hfix hn

theorem quadratic_obstruction (bad : ¬ FieldDML (base K) f hf) :
    ∃ p : space K, IsClosed {p} ∧ exceptionalPoints f = {p} ∧
      localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2 ∧ Pencil f p 2 ∧
      ∀ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x) → p ∈ closure {x} := by
  obtain ⟨hfin,hdom,_⟩ := failure_expands f hf bad
  obtain ⟨_,_,_,⟨x,hx,hi⟩,hall⟩ := closed_obstruction f hf bad
  obtain ⟨p,_,hc,hfp,hs,_,hnil⟩ :=
    fixed_attraction f hf bad (by decide : 1 < 2) hp hfix hx hi
  have hfull : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2 := by
    rw [← iterate_germ_mem_iff f p hfp 1 2]
    intro u hu
    by_contra hne
    obtain ⟨m,_,hm⟩ := quadratic_invariant f hf hc hs hp hnil hfp hu hne
    exact hn m hm
  have eq : exceptionalPoints f = {p} := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hne
      obtain ⟨l,_,_,hl⟩ := second_vertex f hp hc hs hfull hz.1
        (fun e => hne (show z = p from e.symm)) (hfix z hz)
      exact hn l hl
    · exact singleton_subset_iff.mpr ⟨hc,1,Nat.one_pos,hfp,
        fun z hz => hs.le (show z ∈ (⇑f) ⁻¹' {p} from hz)⟩
  refine ⟨p,hc,eq,hfull,pencil_of_full f hf hp hc hs hfull,?_⟩
  intro y hy hiy
  obtain ⟨z,hz,hze⟩ := hall y hy hiy
  have e : z = p := eq.le hze
  rwa [← e]

theorem quadratic_no_pencil
    (h : ∀ p : space K, IsClosed {p} → (⇑f) ⁻¹' {p} = {p} → ¬ Pencil f p 2) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨p,hp',he,_,hpencil,_⟩ := quadratic_obstruction f hf hp hfix hn bad
  exact h p hp' (hfix p (he.ge (mem_singleton _))) hpencil

theorem quadratic_two_points {p q : space K} (h₁ : p ∈ exceptionalPoints f)
    (h₂ : q ∈ exceptionalPoints f) (hne : p ≠ q) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨z,_,he,_⟩ := quadratic_obstruction f hf hp hfix hn bad
  exact hne ((show p = z from he.le h₁).trans (show q = z from he.le h₂).symm)

end DML.ProjectivePlane
