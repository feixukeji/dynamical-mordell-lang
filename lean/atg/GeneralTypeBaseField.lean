import GeneralTypeBaseChangeDML
import AlgebraicDescent

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry Ramification

variable {K : Type} [Field K] [CharZero K] {X B : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π] (dim : topologicalKrullDim X ≤ 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] [Smooth ρ] [GeometricallyIntegral ρ]
    (w : SmoothN ρ 1) (hbig : Big (canonical ρ))
    (p : X ⟶ B) [IsDominant p] (hp : p ≫ ρ = π) (f : X ⟶ X) (hf : f ≫ π = π)
    (fg : (⊤ : IntermediateField ℚ K).FG)

include dim w hbig hp hf fg

theorem general_type_base_field_dml : FieldDML π f hf := by
  classical
  have := IsProjective.isProper π
  have : IsFP π := ⟨⟩
  apply FieldDML.of_extension
  intro L _ e
  let α := Sp.pre e
  let _ := α.toAlgebra
  have : CharZero L := Algebra.charZero_of_charZero K L
  let I := WithTop (Finset L)
  let S := (RingTower.alg K L).spec
  let E (i : Finset L) := IntermediateField.adjoin K (i : Set L)
  let a : S.obj ⊥ ⟶ Sp K := Sp.map (algebraMap K (E ⊥))
  let b (i : I) := S.map (i := ⊥) (j := i) bot_le ≫ a
  have hb : S.Natural (Tower.const I (Sp K)) b :=
    (Tower.natural_bot S).comp (Tower.cartesian_const a).natural
  have he : b ⊤ = e := by
    change Sp.map ((E ⊥).val.toRingHom) ≫ Sp.map (algebraMap K (E ⊥)) = _
    rw [← Sp.map_comp,← Sp.map_pre e]
    rfl
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp L))
  change SchemeDML (Extension.onBase π f hf (show S.obj ⊤ ⟶ Sp K from e))
  rw [← he]
  apply Extension.tower_dml π f hf hb
  intro i hi
  lift i to Finset L using hi
  have ei : b i = Sp.map (algebraMap K (E i)) := by
    let c := IntermediateField.inclusion (show E ⊥ ≤ E i from IntermediateField.adjoin.mono K _ _ (by simp))
    change Sp.map c.toRingHom ≫ Sp.map (algebraMap K (E ⊥)) = _
    rw [← Sp.map_comp]
    rfl
  have hfg : (⊤ : IntermediateField ℚ (E i)).FG := by
    have := IntermediateField.fg_top_iff.mp fg
    have : Algebra.EssFiniteType K (E i) := IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_finset i)
    have := Algebra.EssFiniteType.comp ℚ K (E i)
    exact IntermediateField.fg_top_iff.mpr inferInstance
  rw [ei]
  exact general_type_base_change_dml π dim ρ w hbig p hp f hf _ hfg

end DML
