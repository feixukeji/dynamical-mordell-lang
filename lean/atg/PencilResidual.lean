import PlanePencilReduction
import ExceptionalDirections
import VerticalCritical
import SecantDegree
import QuadraticObstruction

/-! The remaining PCF case is localized at horizontal critical curves
through the vertex. In particular a wandering critical line suffices
for DML in the absence of totally invariant unions of lines. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open IsLocalRing

variable (f : space K ⟶ space K) (hf : f ≫ base K = base K) {d : ℕ}
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (h : Pencil f p d) (hn : NoInvariantLines f)

include hf hd hp hc h hn

theorem pencil_residual (chain : GrowingChain f) (bad : ¬ SchemeDML f) :
    exceptionalPoints f = {p} ∧ (⇑f) ⁻¹' {p} = {p} ∧ Nonempty (PencilBase f hc d) ∧
    (∀ B : PencilBase f hc d, LinePCF B.b) ∧
    (∃ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x)) ∧
    ∀ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x) →
      p ∈ closure {x} ∧ 2 ≤ weight (hyperplane K) x ∧
      (∀ l : Line K, p ∈ l.carrier → x ∉ l.carrier) ∧
      ∀ (B : PencilBase f hc d) (z : (punctured hc).toScheme),
        (punctured hc).ι z = x → ¬ IsClosed {B.map z} := by
  have hbad : ¬ FieldDML (base K) f hf := fun u => bad (FieldDML.to_scheme _ _ _ u)
  obtain ⟨_,_,_⟩ := failure_expands f hf hbad
  obtain ⟨hs,⟨B⟩,hall⟩ := all_pencils_pcf f hf hd hp chain p hc h
  have he := pencil_exceptional B h hf hd hp hn
  obtain ⟨_,_,_,hw,hit⟩ := closed_obstruction f hf hbad
  refine ⟨he,hs,⟨B⟩,hall,hw,?_⟩
  intro x hx hi
  obtain ⟨z,hz,hze⟩ := hit x hx hi
  have eq : z = p := he.le hze
  have hpx : p ∈ closure {x} := eq ▸ hz
  have hl := wandering_not_ray B hf (hall B) hx hi
  refine ⟨hpx,secant_degree hc hx.1 hpx hl,hl,?_⟩
  rintro A w rfl
  exact wandering_horizontal A hf (hall A) hx hi

theorem pencil_small_critical (E : IntermediateField ℚ K) (hE : E.FG)
    [Algebra.IsAlgebraic E K] {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (hs : p ∉ closure {x} ∨ weight (hyperplane K) x < 2) :
    SchemeDML f := by
  by_contra bad
  obtain ⟨_,_,_,_,_,hall⟩ := pencil_residual f hf hd hp hc h hn
    (plane_chain_failure E hE f hf bad) bad
  obtain ⟨hm,hdeg,_⟩ := hall x hx hi
  exact hs.elim (fun h' => h' hm) (fun h' => h'.not_ge hdeg)

omit hd hp hc h in
theorem quadratic_residual (hp₂ : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (hfix : ∀ z ∈ exceptionalPoints f, (⇑f) ⁻¹' {z} = {z})
    (chain : GrowingChain f) (bad : ¬ SchemeDML f) :
    ∃ (q : space K) (hq : IsClosed {q}), exceptionalPoints f = {q} ∧
      Pencil f q 2 ∧ Nonempty (PencilBase f hq 2) ∧ (∀ B : PencilBase f hq 2, LinePCF B.b) ∧
      ∃ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x) ∧
        q ∈ closure {x} ∧ 2 ≤ weight (hyperplane K) x := by
  have hn' (l : Line K) : (⇑f) ⁻¹' l.carrier ≠ l.carrier := by
    simpa only [Set.biUnion_singleton] using hn {l} (finite_singleton _) (singleton_nonempty _)
  obtain ⟨q,hq,_,_,hpen,_⟩ := quadratic_obstruction f hf hp₂ hfix hn'
    (fun u => bad (FieldDML.to_scheme _ _ _ u))
  obtain ⟨he,_,hb,ha,⟨x,hx,hi⟩,hall⟩ :=
    pencil_residual f hf (by decide) hp₂ hq hpen hn chain bad
  obtain ⟨hm,hd',_⟩ := hall x hx hi
  exact ⟨q,hq,he,hpen,hb,ha,x,hx,hi,hm,hd'⟩

end DML.ProjectivePlane
