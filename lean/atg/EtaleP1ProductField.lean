import P1ProductBaseMapDML
import UnequalDegreeProductField

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem equal_etale_p1_product_field_dml_fg {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π] (w : SmoothN π 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] [Etale u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K)
    (hdeg : coverDegree u = coverDegree v) :
    DML.FieldDML (pullback.fst π (lineBase K) ≫ π)
      (productMap π (lineBase K) u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc, ← Category.assoc (rightMap π (lineBase K) v hv), right_fst,
          ← Category.assoc, left_fst, Category.assoc, hu]) := by
  classical
  let ρ := lineBase K
  let τ := pullback.fst π ρ ≫ π
  let F := productMap π ρ u v hu hv
  have hF : F ≫ τ = τ := by
    dsimp [F,τ,productMap]
    rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
      ← Category.assoc, left_fst, Category.assoc, hu]
  have : IsProjective ρ := inferInstanceAs (IsProjective (lineBase K))
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have : IsProjective (pullback.fst π ρ) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback π ρ).flip inferInstance
  have : IsProjective τ := inferInstanceAs (IsProjective (pullback.fst π ρ ≫ π))
  have : IsFP τ := ⟨⟩
  apply DML.FieldDML.of_extension
  intro L _ e
  let α := Sp.pre e
  let _ := α.toAlgebra
  have : CharZero L := Algebra.charZero_of_charZero K L
  let I := WithTop (Finset L)
  let S := (RingTower.alg K L).spec
  let E (i : Finset L) := IntermediateField.adjoin K (i : Set L)
  let a : S.obj ⊥ ⟶ Sp K := Sp.map (algebraMap K (E ⊥))
  let b (i : I) := S.map (i := ⊥) (j := i) bot_le ≫ a
  have hB : S.Natural (Tower.const I (Sp K)) b :=
    (Tower.natural_bot S).comp (Tower.cartesian_const a).natural
  have he : b ⊤ = e := by
    change Sp.map ((E ⊥).val.toRingHom) ≫ Sp.map (algebraMap K (E ⊥)) = _
    rw [← Sp.map_comp,← Sp.map_pre e]
    rfl
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp L))
  change DML.SchemeDML (DML.Extension.onBase τ F hF (show S.obj ⊤ ⟶ Sp K from e))
  rw [← he]
  apply DML.Extension.tower_dml τ F hF hB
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
  exact equal_etale_p1_product_baseMap hfg π w u v hu hv hdeg _

end DML.Product
