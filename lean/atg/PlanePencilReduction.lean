import PlaneChainFailure
import FiniteTranscendence
import ClosedAttraction
import InvariantDirections

/-! For a failure over an arbitrary extension, keep the growing
chain on the very same plane as the exceptional points. Every pencil
on that plane now has a PCF base map. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open IsLocalRing DML.Extension

theorem scheme_pencil_algebraic {E : Type} [Field E] [CharZero E] [Algebra E K]
    [Algebra.IsAlgebraic E K] (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} {hc : IsClosed {p}} (h : Pencil f p d) (B : PencilBase f hc d)
    (hn : ¬ LinePCF B.b) : SchemeDML f := by
  obtain ⟨L,hL,_⟩ := fg_subfield (F := K) fg
  exact pencil_scheme_dml L hL f hf hd hp h B hn

def AllPencilsPCF (f : space K ⟶ space K) (d : ℕ) : Prop :=
  ∀ (p : space K) (hc : IsClosed {p}), Pencil f p d →
    (⇑f) ⁻¹' {p} = {p} ∧ Nonempty (PencilBase f hc d) ∧
    ∀ B : PencilBase f hc d, LinePCF B.b

theorem all_pencils_pcf (f : space K ⟶ space K) [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (chain : GrowingChain f) : AllPencilsPCF f d :=
  fun _ hc h => ⟨pencil_singleton hc h,pencil_dynamics hc h hf (by omega) hp,
    chain.pcf hf hd hp h⟩

theorem pencil_reduction {k : Type} [Field k] [CharZero k]
    (f : space k ⟶ space k) (hf : f ≫ base k = base k)
    (bad : ¬ FieldDML (base k) f hf) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ IsDominant g ∧ 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ AllPencilsPCF g d ∧
        (exceptionalPoints g).Finite ∧
        (∀ z ∈ exceptionalPoints g, (⇑g) ⁻¹' {z} = {z}) ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2) ∧
        ¬ SchemeDML g := by
  obtain ⟨E,_,_,fg,g,d,hg,hfin,hdom,hd,hp,he,hfix,hw,hm,x,Y,_,hY,_,hv⟩ :=
    attraction_failure f hf bad
  have hb : ¬ SchemeDML g := fun hh => hv (hh x Y hY)
  obtain ⟨L,hL,_⟩ := fg_subfield (F := AlgebraicClosure E) fg
  have chain := plane_chain_failure L hL g hg hb
  exact ⟨E,inferInstance,inferInstance,fg,g,d,hg,hfin,hdom,hd,hp,chain,
    all_pencils_pcf g hg hd hp chain,he,hfix,hw,hm,hb⟩

end DML.ProjectivePlane
