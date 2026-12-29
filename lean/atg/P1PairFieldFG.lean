import P1PairBaseMapDML
import UnequalDegreeProductField
import AbsoluteDML

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem p1_pair_field_dml_fg {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG)
    (u v : source K ⟶ source K) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ lineBase K = lineBase K) (hv : v ≫ lineBase K = lineBase K)
    (hd : coverDegree u = coverDegree v) :
    DML.FieldDML (pullback.fst (lineBase K) (lineBase K) ≫ lineBase K)
      (productMap (lineBase K) (lineBase K) u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc,← Category.assoc (rightMap (lineBase K) (lineBase K) v hv),
          right_fst,← Category.assoc,left_fst,Category.assoc,hu]) := by
  classical
  let ρ := lineBase K
  let τ := pullback.fst ρ ρ ≫ ρ
  let F := productMap ρ ρ u v hu hv
  have hF : F ≫ τ = τ := by
    dsimp [F,τ,productMap]
    rw [Category.assoc,← Category.assoc (rightMap ρ ρ v hv),right_fst,
      ← Category.assoc,left_fst,Category.assoc,hu]
  have : IsProjective ρ := inferInstanceAs (IsProjective (lineBase K))
  have := IsProjective.isProper ρ
  have : IsProjective (pullback.fst ρ ρ) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback ρ ρ).flip inferInstance
  have : IsProjective τ := inferInstanceAs (IsProjective (pullback.fst ρ ρ ≫ ρ))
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
  let c := Sp.map (algebraMap K (E i))
  have hu' := p1BaseMap_finite_dominant c u hu
  have hv' := p1BaseMap_finite_dominant c v hv
  have : IsFinite (p1BaseMap c u) := hu'.1
  have : IsDominant (p1BaseMap c u) := hu'.2
  have : IsFinite (p1BaseMap c v) := hv'.1
  have : IsDominant (p1BaseMap c v) := hv'.2
  have hd' : coverDegree (p1BaseMap c u) = coverDegree (p1BaseMap c v) := by
    rw [p1BaseMap_degree c u hu,p1BaseMap_degree c v hv,hd]
  exact p1_pair_baseMap_scheme c u v hu hv
    (p1_product_scheme_dml_fg hfg (p1BaseMap c u) (p1BaseMap c v)
      (p1BaseMap_over c u) (p1BaseMap_over c v) hd')

end DML.Product
