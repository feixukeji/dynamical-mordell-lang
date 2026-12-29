module

public import Target
public import OAI.NumberTheory.Vojta.Geometry.Lang.SpreadingMorphisms
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-! Lift an actual dominant self-morphism to the finite normalization in
the residue field of the generic point, then descend DML. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

def NormalSurfaceDML (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    [IsQuasiProjective π], topologicalKrullDim X ≤ 2 →
    (∀ x : X, IsIntegrallyClosed (X.Os x)) →
    ∀ (f : X ⟶ X) [IsDominant f], f ≫ π = π → SchemeDML f

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]

theorem fixes_generic (f : X ⟶ X) [IsDominant f] :
    f (genericPoint X) = genericPoint X := by
  have h := (genericPoint_spec X).image f.continuous
  rw [image_univ,f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec X)

theorem generic_square (f : X ⟶ X) [IsDominant f] :
    let ξ := genericPoint X
    let η := X.fromSpecResidueField ξ
    ∃ σ : Spec (X.residueField ξ) ⟶ Spec (X.residueField ξ), σ ≫ η = η ≫ f := by
  dsimp only
  let ξ := genericPoint X
  refine ⟨Spec.map (f.residueFieldMap ξ) ≫
    Spec.map (X.residueFieldCongr (fixes_generic f).symm).hom, ?_⟩
  rw [Category.assoc,Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

variable {K : Type} [Field K] [CharZero K]

/-- The normal model carries a section over a nonempty open. This is
needed to lift a rational orbit without enlarging its field again. -/
theorem normal_return (π : X ⟶ Sp K) [IsQuasiProjective π]
    (f : X ⟶ X) [IsDominant f] :
    ∃ (Y : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral Y) (j : Y ⟶ X) (_ : IsFinite j)
      (g : Y ⟶ Y) (_ : IsDominant g), g ≫ j = j ≫ f ∧ Function.Surjective j ∧
      IsQuasiProjective (j ≫ π) ∧ (∀ y : Y, IsIntegrallyClosed (Y.Os y)) ∧
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ ∃ b : U.toScheme ⟶ Y, b ≫ j = U.ι := by
  let ξ := genericPoint X
  let L := X.residueField ξ
  let η : Sp L ⟶ X := X.fromSpecResidueField ξ
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have he : (Sp.pre (η ≫ π)).EssFiniteType := (π.fpAt ξ).essFiniteType_res
  let j := η.fromNormalization
  let t := η.toNormalization
  have hfin : IsFinite j := η.finite_fromNormalization π he
  have ht : t ≫ j = η := η.toNormalization_fromNormalization
  obtain ⟨σ,hσ⟩ := generic_square f
  have hsq : (σ ≫ t) ≫ j = t ≫ j ≫ f := by
    rw [Category.assoc,ht,← Category.assoc t,ht]
    exact hσ
  obtain ⟨g,hg,hgj⟩ := (IntegralLLP.toNormalization η).lift hsq
  have hσsur : AlgebraicGeometry.Surjective σ :=
    ⟨fun y => ⟨y,Subsingleton.elim _ _⟩⟩
  have htDom : IsDominant t := inferInstanceAs (IsDominant η.toNormalization)
  have htg : IsDominant (t ≫ g) := by rw [hg]; infer_instance
  have hgDom := IsDominant.of_comp t g
  have hj : Function.Surjective j := by
    apply range_eq_univ.mp
    apply eq_univ_of_univ_subset
    rw [← genericPoint_closure X]
    apply closure_minimal _ j.isClosedMap.isClosed_range
    apply singleton_subset_iff.mpr
    let z : Sp L := Classical.ofNonempty
    exact ⟨t z,by rw [← Scheme.Hom.comp_apply,ht]; exact X.fromSpecResidueField_apply ξ z⟩
  obtain ⟨H,hH⟩ := IsQuasiProjective.exists_isAmple π
  have hqp := (hH.pull_affine j).isQuasiProjective (j ≫ π)
  have hη : IsDominant η := by
    rw [isDominant_iff,denseRange_iff_closure_range]
    exact (congrArg closure (Scheme.range_fromSpecResidueField ξ)).trans (genericPoint_closure X)
  have hi := IsGenericInclusion.of_isDominant η
  have : LocallyOfFinitePresentation j :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have pb : IsPullback η (𝟙 _) (𝟙 _) η := .of_id_snd
  obtain ⟨U,_,hU,_,b,_,_,hb⟩ := Lang.spreadHom hi pb j (𝟙 _) t
    (by rw [ht,Category.comp_id]) (U₀ := ⊤) trivial
  refine ⟨_,inferInstance,j,hfin,g,hgDom,hgj,hj,hqp,
    fun y => (η.normal_normalization y).2,(𝟙 X ⁻¹ᵁ U),?_,b,hb.trans (Category.comp_id _)⟩
  exact ⟨genericPoint X,hU⟩

theorem dominant_of_normal (core : NormalSurfaceDML K)
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) : SchemeDML f := by
  obtain ⟨Z,_,j,_,g,_,hgj,hj,hqp,hnorm,_⟩ := normal_return π f
  have hbase : g ≫ j ≫ π = j ≫ π := by rw [← Category.assoc,hgj,Category.assoc,hf]
  have hD := core (j ≫ π) (j.dim_le_of_locallyQuasiFinite.trans hd)
    hnorm g hbase
  intro x Y hy
  obtain ⟨z,rfl⟩ := hj x
  exact (lift_visits j hgj z Y).mp (hD z _ (hy.preimage j.continuous))

theorem qp_iff_normal (K : Type) [Field K] [CharZero K] :
    QuasiProjectiveDML K ↔ NormalSurfaceDML K := by
  constructor
  · intro h X _ π _ hd _ f _ hf
    exact h π hd f hf
  · intro h X π _ hd f hf
    have := qp_noetherian π
    apply reduce_to_integral hd π f hf
    intro Z _ j _ hz g _ hg z _
    have := IsQuasiProjective.of_isImmersion j
    exact dominant_of_normal h (j ≫ π) hz g hg z

end DML
