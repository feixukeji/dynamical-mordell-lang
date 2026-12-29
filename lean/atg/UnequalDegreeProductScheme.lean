import UnequalDegreeProductBaseChange

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem unequal_degree_product_scheme_dml {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG)
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [Smooth π] [Smooth ρ] [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) (hab : coverDegree v < coverDegree u)
    {A : X.Line} {B : Y.Line} (ha : A.IsAmple) (hb : B.IsAmple) :
    DML.SchemeDML (productMap π ρ u v hu hv) := by
  classical
  let P : Scheme := pullback π ρ
  let τ := pullback.fst π ρ ≫ π
  let F := productMap π ρ u v hu hv
  have hpr : Smooth (pullback.fst π ρ) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback π ρ).flip inferInstance
  have := IsProjective.isProper ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have : AlgebraicGeometry.IsIntegral P := inferInstanceAs (AlgebraicGeometry.IsIntegral (pullback π ρ))
  have hp : IsProjective (pullback.fst π ρ) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback π ρ).flip inferInstance
  have ht : IsProjective τ := inferInstanceAs (IsProjective (pullback.fst π ρ ≫ π))
  have hsm : Smooth τ := inferInstanceAs (Smooth (pullback.fst π ρ ≫ π))
  have hτ : SmoothN τ 2 := ⟨inferInstance, fun z => by
    dsimp [τ]
    rw [Scheme.Hom.rdim_comp, w.rdim,
      Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback π ρ).flip, w'.rdim]⟩
  have hd : topologicalKrullDim P ≤ 2 := (dim_surface hτ).le
  have := IsProjective.isProper τ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType τ
  have := LocallyOfFiniteType.jacobsonSpace τ
  have hf : F ≫ τ = τ := by
    dsimp [F,τ,productMap]
    rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
      ← Category.assoc, left_fst, Category.assoc, hu]
  intro x W hW
  by_contra bad
  obtain ⟨n,hc,hbad⟩ := DML.closed_tail hd F hW bad
  let y := (⇑F)^[n] x
  let L := P.residueField y
  let i : Sp L ⟶ P := P.fromSpecResidueField y
  let a : Sp L ⟶ Sp K := i ≫ τ
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hc
  have : IsFinite a := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (locallyOfFiniteType_comp i τ)
  let _ := (Sp.pre a).toAlgebra
  have : IsFinite (Sp.map (Sp.pre a)) := by rw [Sp.map_pre]; infer_instance
  have : Module.Finite K L := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map (Sp.pre a)))
  have := Algebra.charZero_of_charZero K L
  let z : (pullback π ρ : Scheme).pt L := ⟨i⟩
  have hz : z.hom ≫ (pullback.fst π ρ ≫ π) = a := rfl
  have hh := unequal_degree_product_over a (generated_extension K L fg)
    π ρ w w' u v hu hv ha hb hab z hz W hW
  have he : z.support = y := P.fromSpecResidueField_apply y _
  rw [he] at hh
  exact hbad hh

end DML.Product
