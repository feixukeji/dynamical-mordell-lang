import SurfaceBignessHeight
import IterateDynamicalDegree
import CurveHeightRatio
import BoundedFamily
import IntersectionProjectionFormula
import FiniteSurfaceProjection
import CurveNormalization
import NumericFinitePull
import GeometricFinite
import GeneratedEquations
import GeneratedLifts
import InterpolationCut
import ThreeFibres
import LogDifferential
import PointDegree
import CanonicalFloor
import CurveMapCanonical
import GeometricSamples

/-!
# Height expansion, degree/multiplicity growth, and periodic point finiteness (`lem:expand`, §13)

Formalizes Lemma `lem:expand` from `main.tex` §13 (lines 2750–2803) in the `λ < δ` regime:
1. `big_target_sub_theta_source` and `height_expansion_off_closed` (`eq:expand`):
   on a smooth projective geometrically integral surface `X` over a characteristic-zero field
   with a dominant self-morphism `f : X ⟶ X` of topological degree `δ > 1` and first dynamical
   degree `λ < δ`, there exist `s ≥ 1`, rational `θ = p₀ / q₀ > 1`, a proper closed subset
   `Z ⊊ X`, and `C ≥ 0` such that for all `x ∉ Z`,
   `θ · h_H(x) ≤ h_H(f^s x) + C`.
2. `multiplicity_degree_inequality` and `multiplicities_tendsto_atTop`:
   intersecting the effective multiple of `(f^s)^* H^q / H^p` on `geom π` with the geometric
   normalization of `C_{i+s}` yields `q₀ · m_{i, i+s} · D_i ≥ p₀ · D_{i+s}` for all large `i`,
   whence `m_i = coverDegree (c.down 0 i) → ∞` along every `NormalizedChain π f`.
3. `curve_degrees_tendsto_atTop`:
   bounded-height pullbacks avoiding the exceptional set `Z` and the Plücker–Northcott argument
   yield `D_i → ∞`.
4. `finite_nilpotent_periodic_points`:
   for every fixed field degree bound `D`, there are only finitely many smooth periodic points
   of `X` of field degree `≤ D` (of arbitrary period `a ≥ 1`) whose return differential minus
   the identity is invertible on the cotangent space.
-/

noncomputable section

namespace DML.HeightGrowth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Topology
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Vojta.Geometry.Lang
open DML.Ramification DML.Picard DML.Numeric DML.Specialization DML.Specialization.Geometric
open DML.Equations
open scoped TensorProduct

/-! ### Auxiliary geometric helpers -/

section Helpers

private theorem coverDegree_pos_of_finite_dominant {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] : 0 < coverDegree f := by
  unfold coverDegree
  let _ := f.mapFn.toAlgebra
  have hg : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square f) (inferInstance : IsFinite f)
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp hg
  exact Module.finrank_pos

private theorem coverDegree_comp_eq {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g] :
    coverDegree (f ≫ g) = coverDegree f * coverDegree g := by
  have : IsFinite (f ≫ g) := inferInstance
  have : IsDominant (f ≫ g) := inferInstance
  unfold coverDegree
  let _ := f.mapFn.toAlgebra
  let _ := g.mapFn.toAlgebra
  let _ := (f ≫ g).mapFn.toAlgebra
  have : IsScalarTower Z.Fn Y.Fn X.Fn := IsScalarTower.of_algebraMap_eq fun a => by
    change (f ≫ g).mapFn a = f.mapFn (g.mapFn a)
    rw [Scheme.Hom.mapFn_comp]
    rfl
  change Module.finrank Z.Fn X.Fn = Module.finrank Y.Fn X.Fn * Module.finrank Z.Fn Y.Fn
  rw [← Module.finrank_mul_finrank Z.Fn Y.Fn X.Fn, mul_comm]

private theorem morphismIterate_one {X : Scheme.{0}} (f : X ⟶ X) :
    morphismIterate f 1 = f := by
  simp [DML.morphismIterate]

private theorem morphismIterate_succ {X : Scheme.{0}} (f : X ⟶ X) (n : ℕ) :
    morphismIterate f (n + 1) = f ≫ morphismIterate f n := by
  rw [Nat.add_comm, ← DML.iterate_add_hom, morphismIterate_one]

private theorem finite_morphism_iterate {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] (n : ℕ) :
    IsFinite (morphismIterate f n) := by
  induction n with
  | zero =>
    have : morphismIterate f 0 = 𝟙 X := by simp [DML.morphismIterate]
    rw [this]; infer_instance
  | succ n ih =>
    rw [morphismIterate_succ]
    let _ : IsFinite (morphismIterate f n) := ih
    infer_instance

private theorem dominant_morphism_iterate {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ X) [IsDominant f] (n : ℕ) :
    IsDominant (morphismIterate f n) := by
  induction n with
  | zero =>
    have : morphismIterate f 0 = 𝟙 X := by simp [DML.morphismIterate]
    rw [this]; infer_instance
  | succ n ih =>
    rw [morphismIterate_succ]
    let _ : IsDominant (morphismIterate f n) := ih
    infer_instance

private theorem coverDegree_congr {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] {f g : X ⟶ Y} (h : f = g)
    [IsDominant f] [IsDominant g] : coverDegree f = coverDegree g := by
  unfold coverDegree
  let _ := f.mapFn.toAlgebra
  let _ := g.mapFn.toAlgebra
  have hmod : ∀ (a b : X ⟶ Y) [IsDominant a] [IsDominant b], a = b →
      a.mapFn.toAlgebra.toModule = b.mapFn.toAlgebra.toModule := by
    rintro a b _ _ rfl; rfl
  exact congrArg (fun (m : Module Y.Fn X.Fn) => @Module.finrank Y.Fn X.Fn _ _ m) (hmod f g h)

private theorem coverDegree_morphism_iterate {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (n : ℕ) :
    let _ : IsFinite (morphismIterate f n) := finite_morphism_iterate f n
    let _ : IsDominant (morphismIterate f n) := dominant_morphism_iterate f n
    coverDegree (morphismIterate f n) = (coverDegree f) ^ n := by
  induction n with
  | zero =>
    let _ : IsDominant (morphismIterate f 0) := dominant_morphism_iterate f 0
    have h0 : morphismIterate f 0 = 𝟙 X := by simp [DML.morphismIterate]
    dsimp only
    rw [coverDegree_congr h0, pow_zero]
    unfold coverDegree
    have hid : (𝟙 X : X ⟶ X).mapFn = RingHom.id X.Fn := Scheme.Hom.mapFn_id X
    rw [hid]
    exact Module.finrank_self X.Fn
  | succ n ih =>
    let _ : IsFinite (morphismIterate f n) := finite_morphism_iterate f n
    let _ : IsDominant (morphismIterate f n) := dominant_morphism_iterate f n
    let _ : IsDominant (morphismIterate f (n + 1)) := dominant_morphism_iterate f (n + 1)
    let _ : IsDominant (f ≫ morphismIterate f n) :=
      ⟨by
        change Dense (Set.range (⇑(f ≫ morphismIterate f n)))
        rw [dense_iff_inter_open]
        intro U hU ⟨w, hwU⟩
        have hne1 : (U ∩ Set.range (morphismIterate f n)).Nonempty :=
          (dominant_morphism_iterate f n).denseRange.inter_open_nonempty U hU ⟨w, hwU⟩
        obtain ⟨z, hzU, y, hy⟩ := hne1
        have hne2 : (((morphismIterate f n) ⁻¹' U) ∩ Set.range f).Nonempty :=
          (inferInstance : IsDominant f).denseRange.inter_open_nonempty
            ((morphismIterate f n) ⁻¹' U) (hU.preimage (morphismIterate f n).continuous)
            ⟨y, by change (morphismIterate f n) y ∈ U; rw [hy]; exact hzU⟩
        obtain ⟨x, hxU, w₀, hw₀⟩ := hne2
        refine ⟨(morphismIterate f n) x, hxU, w₀, ?_⟩
        rw [Scheme.Hom.comp_apply, hw₀]⟩
    have h := morphismIterate_succ f n
    have hcomp : coverDegree (f ≫ morphismIterate f n) =
        coverDegree f * coverDegree (morphismIterate f n) :=
      coverDegree_comp_eq f (morphismIterate f n)
    calc coverDegree (morphismIterate f (n + 1))
        = coverDegree (f ≫ morphismIterate f n) := coverDegree_congr h
      _ = coverDegree f * coverDegree (morphismIterate f n) := hcomp
      _ = coverDegree f ^ (n + 1) := by rw [ih, pow_succ']

/-- The base-changed self-morphism on `geom π = X ×_K AlgebraicClosure K`. -/
def geomSelfMap {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) (f : X ⟶ X)
    (hf : f ≫ π = π) : geom π ⟶ geom π :=
  DML.Extension.baseMap π f hf (geomBase K)

private theorem geomSelfMap_comp_proj {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) :
    geomSelfMap π f hf ≫ geomProj π = geomProj π ≫ f :=
  (DML.Extension.square π f hf (geomBase K)).w.symm

private theorem geomSelfMap_over {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) :
    geomSelfMap π f hf ≫ geomπ π = geomπ π :=
  DML.Extension.over π f hf (geomBase K)

private theorem geomSelfMap_finite {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π) :
    IsFinite (geomSelfMap π f hf) :=
  MorphismProperty.of_isPullback (DML.Extension.square π f hf (geomBase K)) inferInstance

private theorem geomSelfMap_coverDegree {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    [IsDominant (geomSelfMap π f hf)] :
    coverDegree (geomSelfMap π f hf) = coverDegree f := by
  have := IsProjective.isProper π
  have hw := rank_two π dim
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have sb : IsPullback (geomProj π) (geomSelfMap π f hf) f (geomProj π) :=
    DML.Extension.square π f hf (geomBase K)
  have : AlgebraicGeometry.Surjective f :=
    surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective (geomSelfMap π f hf) :=
    MorphismProperty.of_isPullback sb inferInstance
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hw.rdim, hw.rdim])
  have : Flat (geomSelfMap π f hf) := MorphismProperty.of_isPullback sb inferInstance
  have : IsFinite (geomSelfMap π f hf) := geomSelfMap_finite π f hf
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (geomπ π)
  have : LocallyOfFiniteType f := inferInstance
  have : LocallyOfFiniteType (geomSelfMap π f hf) := inferInstance
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (geomSelfMap π f hf) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hj_gen : (geomProj π) (genericPoint (geom π)) = genericPoint X := by
    have hgp : IsGenericPoint ((geomProj π) (genericPoint (geom π))) Set.univ := by
      simpa only [Set.image_univ, (geomProj π).denseRange.closure_eq] using
        (genericPoint_spec (geom π)).image (geomProj π).continuous
    exact ((genericPoint_spec X).eq hgp).symm
  rw [← rank_eq_degree (geomSelfMap π f hf) (genericPoint (geom π)),
    ← rank_eq_degree f (genericPoint X)]
  rw [← hj_gen]
  exact Scheme.Hom.finrank_of_isPullback (geomProj π) (geomSelfMap π f hf) f (geomProj π) sb
    (genericPoint (geom π))

private theorem geom_dim_eq {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) :
    topologicalKrullDim (geom π) = 2 := by
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have := IsProjective.isProper π
  have : LocallyOfFiniteType π := inferInstance
  exact (DML.Extension.dimension π (geomBase K) (geomProj π) (geomπ π) sq).trans dim

/-- A `K`-linearly independent family in `k` stays `A`-linearly independent in `A ⊗_K k`. -/
private theorem tensorProduct_coeff_eq_zero {K k A : Type} [Field K] [Field k] [Algebra K k]
    [CommRing A] [Algebra K A] {ι : Type} [Fintype ι] {c : ι → k} (hc : LinearIndependent K c)
    {r : ι → A} (hsum : ∑ i, r i ⊗ₜ[K] c i = 0) (j : ι) : r j = 0 := by
  classical
  let S : Submodule K k := Submodule.span K (Set.range c)
  let bS : Module.Basis ι K S := Module.Basis.span hc
  obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
  let e : (S × S') ≃ₗ[K] k := Submodule.prodEquivOfIsCompl S S' hcompl
  let projS : k →ₗ[K] S := (LinearMap.fst K S S').comp e.symm.toLinearMap
  let φ : k →ₗ[K] K := (bS.coord j).comp projS
  have hproj_apply : ∀ (x : k) (hx : x ∈ S), projS x = ⟨x, hx⟩ := fun x hx => by
    change (e.symm x).1 = ⟨x, hx⟩
    have he : e.symm x = (⟨x, hx⟩, 0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      have h2 : e (⟨x, hx⟩, (0 : S')) = x := by
        change ((Submodule.prodEquivOfIsCompl S S' hcompl) (⟨x, hx⟩, (0 : S')) : k) = x
        rw [Submodule.coe_prodEquivOfIsCompl']
        simp
      exact h2.symm
    rw [he]
  have hbS : ∀ i : ι, bS i = ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩ := fun i =>
    Module.Basis.span_apply hc i
  have hφ_cj : φ (c j) = 1 := by
    dsimp only [φ, LinearMap.comp_apply]
    rw [hproj_apply (c j) (Submodule.subset_span ⟨j, rfl⟩), ← hbS j,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hφ_ci : ∀ i, i ≠ j → φ (c i) = 0 := fun i hij => by
    dsimp only [φ, LinearMap.comp_apply]
    rw [hproj_apply (c i) (Submodule.subset_span ⟨i, rfl⟩), ← hbS i,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij.symm]
  have hlt := congrArg (fun z : A ⊗[K] k => (TensorProduct.rid K A) ((LinearMap.lTensor A φ) z)) hsum
  rw [map_sum, map_sum, map_zero, map_zero] at hlt
  have hterm : ∀ i, (TensorProduct.rid K A) ((LinearMap.lTensor A φ) (r i ⊗ₜ[K] c i)) = φ (c i) • r i := fun i => by
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  simp_rw [hterm] at hlt
  rw [Finset.sum_eq_single j] at hlt
  · rw [hφ_cj, one_smul] at hlt; exact hlt
  · intro i _ hij; rw [hφ_ci i hij, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sp_germOs_top_ΓSpecIso_inv (k : Type) [Field k] (x : Sp k) (c : k) :
    (Sp k).germOs ⊤ x trivial ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) = Sp.raw c x := by
  have hfst := Scheme.fromSpecStalk_appTop (X := Sp k) (x := x)
  have hpre : Spec.map (CommRingCat.ofHom (((Sp k).ptOs x).toRingHom)) = (Sp k).fromSpecStalk x := by
    change Spec.map (CommRingCat.ofHom (Sp.pre ((Sp k).fromSpecStalk x))) = _
    exact Spec.map_preimage _
  have hL : ((Sp k).fromSpecStalk x).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
      (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).inv
        ((Sp k).germOs ⊤ x trivial ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
    have h1 := congrArg (fun f : Γ(Sp k, ⊤) ⟶ Γ(Spec ((Sp k).presheaf.stalk x), ⊤) =>
      f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) hfst
    have hid : (Spec ((Sp k).presheaf.stalk x)).presheaf.map (homOfLE (by simp)).op =
        𝟙 Γ(Spec ((Sp k).presheaf.stalk x), ⊤) := by
      simp
    rw [hid, Category.comp_id] at h1
    exact h1
  have hR : ((Sp k).fromSpecStalk x).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
      (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).inv (Sp.raw c x) := by
    rw [← hpre]
    have hnat' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (((Sp k).ptOs x).toRingHom))
    apply (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).hom).1
    have h2' := congrArg (fun f : Γ(Sp k, ⊤) ⟶ CommRingCat.of ((Sp k).Os x) =>
      f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) hnat'
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (((Sp k).ptOs x).toRingHom))).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).hom) c =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫
        CommRingCat.ofHom (((Sp k).ptOs x).toRingHom)) c at h2'
    rw [Iso.inv_hom_id_assoc] at h2'
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).inv (Sp.raw c x)) = Sp.raw c x :=
      congrArg (fun f : CommRingCat.of ((Sp k).Os x) ⟶ CommRingCat.of ((Sp k).Os x) =>
        f.hom (Sp.raw c x))
        (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).inv_hom_id
    exact h2'.trans hinv.symm
  exact (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).Os x))).inv).1 (hL.symm.trans hR)

set_option backward.isDefEq.respectTransparency false in
/-- For any affine open `U` of `W` (`R = Γ(W, U)`), the pullback open `j ⁻¹ᵁ U` in `geom πW`
has coordinate ring `Γ(geom πW, j ⁻¹ᵁ U)` isomorphic to `R ⊗[K] (AlgebraicClosure K)` carrying
`(j.app U).hom r` to `r ⊗ₜ 1` and the restriction of `(geomπ πW).spSections c` to `1 ⊗ₜ c`. -/
private theorem affineOpen_geom_sections_equiv {K : Type} [Field K]
    {W : Scheme.{0}} (πW : W ⟶ Sp K) (U : W.Opens) (hU : IsAffineOpen U) :
    let k := AlgebraicClosure K
    let j := geomProj πW
    let q := geomπ πW
    let R : Type := Γ(W, U)
    let _ : Algebra K R := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ πW.appLE ⊤ U le_top).hom.toAlgebra
    ∃ φ : (R ⊗[K] k) ≃+* Γ(geom πW, j ⁻¹ᵁ U),
      (∀ r : R, φ (r ⊗ₜ[K] 1) = (j.app U).hom r) ∧
      (∀ c : k, φ (1 ⊗ₜ[K] c) =
        ((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U : (geom πW).Opens) ≤ ⊤)).op).hom
          ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) := by
  let k := AlgebraicClosure K
  let j := geomProj πW
  let q := geomπ πW
  let R : Type := Γ(W, U)
  let kToR : K →+* R := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ πW.appLE ⊤ U le_top).hom
  let algR : Algebra K R := kToR.toAlgebra
  have sq : IsPullback j q πW (geomBase K) := .of_hasPullback ..
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K k))
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  let hpre : IsAffineOpen (j ⁻¹ᵁ U) := hU.preimage j
  have hπU : hU.fromSpec ≫ πW =
      Spec.map (πW.appLE ⊤ U le_top) ≫ (isAffineOpen_top (Sp K)).fromSpec :=
    ((isAffineOpen_top (Sp K)).SpecMap_appLE_fromSpec πW hU le_top).symm
  have hfromSpec_eq : (isAffineOpen_top (Sp K)).fromSpec =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hπU_app : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ πW.appLE ⊤ U le_top =
      CommRingCat.ofHom kToR := rfl
  let S₁ : Scheme.{0} := Spec (CommRingCat.of R)
  let T₁ : Scheme.{0} := Spec (CommRingCat.of (R ⊗[K] k))
  let incL : T₁ ⟶ S₁ := Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[K] k)))
  let incR : T₁ ⟶ Sp k :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : k →ₐ[K] R ⊗[K] k).toRingHom)
  have hinc_comp : incL ≫ hU.fromSpec ≫ πW = incR ≫ geomBase K := by
    have hpb_w : incL ≫ Spec.map (CommRingCat.ofHom kToR) = incR ≫ geomBase K := by
      dsimp only [incL, incR, geomBase]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      calc (kToR a) ⊗ₜ[K] (1 : k)
          = (algebraMap K R a) ⊗ₜ[K] (1 : k) := rfl
        _ = (a • (1 : R)) ⊗ₜ[K] (1 : k) := by rw [Algebra.algebraMap_eq_smul_one]
        _ = a • ((1 : R) ⊗ₜ[K] (1 : k)) := TensorProduct.smul_tmul' a (1 : R) (1 : k)
        _ = (1 : R) ⊗ₜ[K] (a • (1 : k)) := (TensorProduct.tmul_smul a (1 : R) (1 : k)).symm
        _ = (1 : R) ⊗ₜ[K] (algebraMap K k a) := by rw [← Algebra.algebraMap_eq_smul_one]
    calc incL ≫ hU.fromSpec ≫ πW
        = incL ≫ (Spec.map (πW.appLE ⊤ U le_top) ≫ (isAffineOpen_top (Sp K)).fromSpec) := by rw [hπU]
      _ = incL ≫ Spec.map (CommRingCat.ofHom kToR) := by
            rw [hfromSpec_eq, ← Spec.map_comp, hπU_app]
      _ = incR ≫ geomBase K := hpb_w
  let f₁ : T₁ ⟶ W := incL ≫ hU.fromSpec
  let g₁ : T₁ ⟶ Sp k := incR
  have hf₁_comp : f₁ ≫ πW = g₁ ≫ geomBase K := by
    dsimp only [f₁, g₁]; rw [Category.assoc]; exact hinc_comp
  have hsurj_base : AlgebraicGeometry.Surjective (geomBase K) := by
    refine ⟨fun x => ?_⟩
    refine ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap (algebraMap K (AlgebraicClosure K)) ⊥ = x.asIdeal
    rw [Ideal.comap_bot_of_injective _ (algebraMap K (AlgebraicClosure K)).injective]
    exact ((Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top).symm
  have hsurj_incL : AlgebraicGeometry.Surjective incL := by
    have hpb0 : IsPullback
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K R)))
          (Spec.map (CommRingCat.ofHom (algebraMap K k))))
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K R)))
          (Spec.map (CommRingCat.ofHom (algebraMap K k))))
        (Spec.map (CommRingCat.ofHom (algebraMap K R)))
        (geomBase K) := .of_hasPullback ..
    have hsurj_fst : AlgebraicGeometry.Surjective
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K R)))
          (Spec.map (CommRingCat.ofHom (algebraMap K k)))) :=
      MorphismProperty.of_isPullback hpb0.flip hsurj_base
    refine ⟨fun y => ?_⟩
    obtain ⟨z, hz⟩ := hsurj_fst.surj y
    refine ⟨(pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).hom z, ?_⟩
    have hfst : incL =
        (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).inv ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K R)))
            (Spec.map (CommRingCat.ofHom (algebraMap K k))) :=
      (pullbackSpecIso_inv_fst (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).symm
    rw [hfst, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    exact hz
  have hrange_f₁ : Set.range f₁ = (U : Set W) := by
    change Set.range (hU.fromSpec ∘ incL) = (U : Set W)
    rw [Set.range_comp, Set.range_eq_univ.mpr hsurj_incL.surj]
    simp [Set.image_univ, hU.range_fromSpec]
  let φ_j : T₁ ⟶ geom πW := sq.lift f₁ g₁ hf₁_comp
  have hφj_j : φ_j ≫ j = f₁ := sq.lift_fst ..
  have hφj_q : φ_j ≫ q = g₁ := sq.lift_snd ..
  have hrange_φ : Set.range φ_j ⊆ (j ⁻¹ᵁ U : Set (geom πW)) := by
    rintro _ ⟨z, rfl⟩
    change j (φ_j z) ∈ U
    rw [← Scheme.Hom.comp_apply, hφj_j]
    have hmem : f₁ z ∈ Set.range f₁ := Set.mem_range_self z
    rw [hrange_f₁] at hmem
    exact hmem
  let e_hom : T₁ ⟶ (j ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (j ⁻¹ᵁ U).ι φ_j ((j ⁻¹ᵁ U).range_ι.symm ▸ hrange_φ)
  have he_hom_ι : e_hom ≫ (j ⁻¹ᵁ U).ι = φ_j := IsOpenImmersion.lift_fac (j ⁻¹ᵁ U).ι φ_j _
  have he_hom_fst : e_hom ≫ (j ⁻¹ᵁ U).ι ≫ j = f₁ := by
    rw [← Category.assoc, he_hom_ι, hφj_j]
  have he_hom_snd : e_hom ≫ (j ⁻¹ᵁ U).ι ≫ q = g₁ := by
    rw [← Category.assoc, he_hom_ι, hφj_q]
  have hres_comp : j.resLE U (j ⁻¹ᵁ U) le_rfl ≫ U.ι = (j ⁻¹ᵁ U).ι ≫ j :=
    j.resLE_comp_ι (U := U) (V := j ⁻¹ᵁ U) le_rfl
  have hspec_algKR : Spec.map (CommRingCat.ofHom (algebraMap K R)) = hU.fromSpec ≫ πW := by
    change Spec.map (CommRingCat.ofHom kToR) = hU.fromSpec ≫ πW
    rw [hπU, hfromSpec_eq, ← Spec.map_comp, hπU_app]
  have hres_pb : (j.resLE U (j ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      ((j ⁻¹ᵁ U).ι ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap K k)) := by
    change (j.resLE U (j ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      ((j ⁻¹ᵁ U).ι ≫ q) ≫ geomBase K
    rw [hspec_algKR, Category.assoc, ← Category.assoc hU.isoSpec.hom,
      hU.isoSpec_hom_fromSpec, ← Category.assoc, hres_comp, Category.assoc, Category.assoc, sq.w]
  let e_pb : (j ⁻¹ᵁ U).toScheme ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K R)))
        (Spec.map (CommRingCat.ofHom (algebraMap K k))) :=
    pullback.lift (j.resLE U (j ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom) ((j ⁻¹ᵁ U).ι ≫ q) hres_pb
  let e_inv : (j ⁻¹ᵁ U).toScheme ⟶ T₁ :=
    e_pb ≫ (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).hom
  have he_inv_fst : e_inv ≫ incL = j.resLE U (j ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom := by
    have hfst : (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).hom ≫ incL =
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K R)))
          (Spec.map (CommRingCat.ofHom (algebraMap K k))) :=
      pullbackSpecIso_hom_fst (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)
    calc e_inv ≫ incL
        = e_pb ≫ (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).hom ≫ incL := by
            dsimp only [e_inv]; rw [Category.assoc]
      _ = e_pb ≫ pullback.fst _ _ := by rw [hfst]
      _ = j.resLE U (j ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom := pullback.lift_fst ..
  have he_inv_snd : e_inv ≫ incR = (j ⁻¹ᵁ U).ι ≫ q := by
    have hsnd : (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).hom ≫ incR =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K R)))
          (Spec.map (CommRingCat.ofHom (algebraMap K k))) :=
      pullbackSpecIso_hom_snd (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)
    calc e_inv ≫ incR
        = e_pb ≫ (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).hom ≫ incR := by
            dsimp only [e_inv]; rw [Category.assoc]
      _ = e_pb ≫ pullback.snd _ _ := by rw [hsnd]
      _ = (j ⁻¹ᵁ U).ι ≫ q := pullback.lift_snd ..
  have he_inv_hom : e_inv ≫ e_hom = 𝟙 (j ⁻¹ᵁ U).toScheme := by
    apply (cancel_mono (j ⁻¹ᵁ U).ι).mp
    rw [Category.id_comp, Category.assoc, he_hom_ι]
    apply sq.hom_ext
    · rw [Category.assoc, hφj_j]
      dsimp only [f₁]
      rw [← Category.assoc, he_inv_fst, Category.assoc, hU.isoSpec_hom_fromSpec, hres_comp]
    · rw [Category.assoc, hφj_q]
      exact he_inv_snd
  have hhom_inv : e_hom ≫ e_inv = 𝟙 T₁ := by
    have hres_eq : e_hom ≫ j.resLE U (j ⁻¹ᵁ U) le_rfl = incL ≫ hU.isoSpec.inv := by
      apply (cancel_mono U.ι).mp
      rw [Category.assoc, hres_comp, he_hom_fst, Category.assoc, hU.isoSpec_inv_ι]
    have h1 : e_hom ≫ e_pb =
        (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).inv := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hres_eq,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (pullbackSpecIso_inv_fst (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).symm
      · rw [Category.assoc, pullback.lift_snd, he_hom_snd]
        exact (pullbackSpecIso_inv_snd (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).symm
    calc e_hom ≫ e_inv
        = (e_hom ≫ e_pb) ≫
            (pullbackSpecIso (CommRingCat.of K) (CommRingCat.of R) (CommRingCat.of k)).hom := by
            dsimp only [e_inv]; rw [Category.assoc]
      _ = 𝟙 T₁ := by rw [h1, Iso.inv_hom_id]
  let eIso : T₁ ≅ (j ⁻¹ᵁ U).toScheme := ⟨e_hom, e_inv, hhom_inv, he_inv_hom⟩
  let φ : (R ⊗[K] k) ≃+* Γ(geom πW, j ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).symm.commRingCatIsoToRingEquiv.trans
      (((Scheme.Γ.mapIso eIso.op).symm ≪≫ (j ⁻¹ᵁ U).topIso).commRingCatIsoToRingEquiv)
  have hφ_inv : ∀ x : Γ(geom πW, j ⁻¹ᵁ U),
      φ.symm x = (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).hom
        ((e_hom.appTop).hom (((j ⁻¹ᵁ U).topIso.inv) x)) := fun _ => rfl
  have hinv_app_hom : (e_hom.appTop ≫ e_inv.appTop) = 𝟙 Γ((j ⁻¹ᵁ U).toScheme, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, he_inv_hom, Scheme.Hom.id_appTop]
  have hinv_app_hom_apply : ∀ x : Γ(geom πW, j ⁻¹ᵁ U),
      (e_inv.appTop).hom ((e_hom.appTop).hom (((j ⁻¹ᵁ U).topIso.inv) x)) =
        ((j ⁻¹ᵁ U).topIso.inv) x := fun x =>
    congrArg (fun f : Γ((j ⁻¹ᵁ U).toScheme, ⊤) ⟶ Γ((j ⁻¹ᵁ U).toScheme, ⊤) =>
      f.hom (((j ⁻¹ᵁ U).topIso.inv) x)) hinv_app_hom
  have hfrom_app_U : hU.fromSpec.appLE U ⊤
      (by intro z _; change hU.fromSpec z ∈ U; rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact Set.mem_range_self z) ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom = 𝟙 Γ(W, U) := by
    have hle_from : (⊤ : S₁.Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
      intro z _; change hU.fromSpec z ∈ U; rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact Set.mem_range_self z
    have hle_ι : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
    have hle_iso : (⊤ : U.toScheme.Opens) ≤ hU.isoSpec.hom ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have h1 : hU.fromSpec.appLE U ⊤ hle_from ≫ hU.isoSpec.hom.appLE ⊤ ⊤ hle_iso =
        U.ι.appLE U ⊤ hle_ι := by
      have h_eq : ∀ {f g : U.toScheme ⟶ W} (_ : f = g)
          (h1 : (⊤ : U.toScheme.Opens) ≤ f ⁻¹ᵁ U) (h2 : (⊤ : U.toScheme.Opens) ≤ g ⁻¹ᵁ U),
          f.appLE U ⊤ h1 = g.appLE U ⊤ h2 := by rintro f _ rfl _ _; rfl
      have hc : hU.fromSpec.app U ≫ hU.isoSpec.hom.appLE (hU.fromSpec ⁻¹ᵁ U) ⊤
          (by rw [← Scheme.Hom.comp_preimage, hU.isoSpec_hom_fromSpec]; exact hle_ι) =
          U.ι.appLE U ⊤ hle_ι := by
        rw [← Scheme.Hom.comp_appLE]
        exact h_eq hU.isoSpec_hom_fromSpec _ _
      have hstep : S₁.presheaf.map (homOfLE hle_from).op ≫
          hU.isoSpec.hom.appLE ⊤ ⊤ hle_iso =
          hU.isoSpec.hom.appLE (hU.fromSpec ⁻¹ᵁ U) ⊤
            (by rw [← Scheme.Hom.comp_preimage, hU.isoSpec_hom_fromSpec]; exact hle_ι) := by
        simp only [Scheme.Hom.appLE]
        rw [← Category.assoc]
        erw [hU.isoSpec.hom.naturality]
        rw [Category.assoc, ← Functor.map_comp]
        exact congrArg (hU.isoSpec.hom.app (hU.fromSpec ⁻¹ᵁ U) ≫ ·)
          (congrArg U.toScheme.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
      rw [Scheme.Hom.appLE, Category.assoc]
      erw [hstep]
      exact hc
    have h3 : hU.isoSpec.hom.appLE ⊤ ⊤ hle_iso =
        hU.isoSpec.hom.appTop := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
      exact Category.comp_id _
    have hι_eq : U.ι.appLE U ⊤ hle_ι = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      exact congrArg W.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
    have h2 : hU.isoSpec.hom.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ U.ι.appLE U ⊤ hle_ι := by
      rw [hU.isoSpec_hom_appTop, hι_eq]
      rfl
    rw [h3, h2] at h1
    have h4 : (hU.fromSpec.appLE U ⊤ hle_from ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
        U.ι.appLE U ⊤ hle_ι = 𝟙 Γ(W, U) ≫ U.ι.appLE U ⊤ hle_ι := by
      rw [Category.assoc, h1, Category.id_comp]
    have hiso : IsIso (U.ι.appLE U ⊤ hle_ι) := by
      rw [hι_eq]; infer_instance
    exact (cancel_mono (U.ι.appLE U ⊤ hle_ι)).mp h4
  have hspec_app : ∀ (A B : CommRingCat) (ψ : A ⟶ B) (a : A),
      (Spec.map ψ).appTop ((Scheme.ΓSpecIso A).inv a) = (Scheme.ΓSpecIso B).inv (ψ a) := by
    intro A B ψ a
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).1
    have h := congrArg (fun f : Γ(Spec A, ⊤) ⟶ B => f ((Scheme.ΓSpecIso A).inv a))
      (Scheme.ΓSpecIso_naturality ψ)
    change ((Scheme.ΓSpecIso A).inv ≫ (Spec.map ψ).appTop ≫ (Scheme.ΓSpecIso B).hom) a =
      ((Scheme.ΓSpecIso A).inv ≫ (Scheme.ΓSpecIso A).hom ≫ ψ) a at h
    rw [Iso.inv_hom_id_assoc] at h
    change (Scheme.ΓSpecIso B).hom ((Spec.map ψ).appTop ((Scheme.ΓSpecIso A).inv a)) = ψ a at h
    rw [h]
    have hinv : (Scheme.ΓSpecIso B).hom ((Scheme.ΓSpecIso B).inv (ψ a)) = ψ a :=
      congrArg (fun f : B ⟶ B => f (ψ a)) (Scheme.ΓSpecIso B).inv_hom_id
    exact hinv.symm
  have he_inv_fst' : e_inv ≫ incL ≫ hU.fromSpec = (j ⁻¹ᵁ U).ι ≫ j := by
    rw [← Category.assoc, he_inv_fst, Category.assoc, hU.isoSpec_hom_fromSpec, hres_comp]
  refine ⟨φ, fun r => ?_, fun c => ?_⟩
  · apply φ.symm.injective
    rw [RingEquiv.symm_apply_apply, hφ_inv]
    have hle_from : (⊤ : S₁.Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
      intro z _; change hU.fromSpec z ∈ U; rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact Set.mem_range_self z
    have h_step1 : (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[K] k)))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
        (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (r ⊗ₜ[K] 1) :=
      hspec_app _ _ (CommRingCat.ofHom (algebraMap R (R ⊗[K] k))) r
    have h_step2 : (Scheme.ΓSpecIso (CommRingCat.of R)).hom
        ((hU.fromSpec.appLE U ⊤ hle_from).hom r) = r :=
      congrArg (fun f : Γ(W, U) ⟶ Γ(W, U) => f.hom r) hfrom_app_U
    have h_step3 : (e_inv.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (r ⊗ₜ[K] 1)) =
        (j ⁻¹ᵁ U).topIso.inv ((j.app U).hom r) := by
      have hle_L : (⊤ : T₁.Opens) ≤ (incL ≫ hU.fromSpec) ⁻¹ᵁ U := by
        intro z _
        change hU.fromSpec (incL z) ∈ U
        rw [← SetLike.mem_coe, ← hU.range_fromSpec]
        exact Set.mem_range_self (incL z)
      have hle_R : (⊤ : (j ⁻¹ᵁ U).toScheme.Opens) ≤ ((j ⁻¹ᵁ U).ι ≫ j) ⁻¹ᵁ U := by
        intro z _
        change j ((j ⁻¹ᵁ U).ι z) ∈ U
        exact z.2
      have heq_app : ((incL ≫ hU.fromSpec).appLE U ⊤ hle_L) ≫ e_inv.appTop =
          ((j ⁻¹ᵁ U).ι ≫ j).appLE U ⊤ hle_R := by
        have h_eq : ∀ {f g : (j ⁻¹ᵁ U).toScheme ⟶ W} (_ : f = g)
            (h1 : (⊤ : (j ⁻¹ᵁ U).toScheme.Opens) ≤ f ⁻¹ᵁ U)
            (h2 : (⊤ : (j ⁻¹ᵁ U).toScheme.Opens) ≤ g ⁻¹ᵁ U),
            f.appLE U ⊤ h1 = g.appLE U ⊤ h2 := by rintro f _ rfl _ _; rfl
        have h_app := Scheme.Hom.appLE_comp_appLE e_inv (incL ≫ hU.fromSpec) U ⊤ ⊤ hle_L le_top
        have htop : e_inv.appLE ⊤ ⊤ le_top = e_inv.appTop := by
          simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
          exact Category.comp_id _
        rw [htop] at h_app
        exact h_app.trans (h_eq he_inv_fst' _ _)
      have hL_eq : ((incL ≫ hU.fromSpec).appLE U ⊤ hle_L).hom r =
          incL.appTop.hom ((hU.fromSpec.appLE U ⊤ hle_from).hom r) := by
        have hcomp := Scheme.Hom.appLE_comp_appLE incL hU.fromSpec U ⊤ ⊤ hle_from le_top
        have htop : incL.appLE ⊤ ⊤ le_top = incL.appTop := by
          simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
        rw [htop] at hcomp
        exact congrArg (fun f : Γ(W, U) ⟶ Γ(T₁, ⊤) => f.hom r) hcomp
      have hR_eq : (((j ⁻¹ᵁ U).ι ≫ j).appLE U ⊤ hle_R).hom r =
          (j ⁻¹ᵁ U).topIso.inv ((j.app U).hom r) := by
        have hle_ι' : (⊤ : (j ⁻¹ᵁ U).toScheme.Opens) ≤ (j ⁻¹ᵁ U).ι ⁻¹ᵁ (j ⁻¹ᵁ U) :=
          fun (z : (j ⁻¹ᵁ U).toScheme) _ => z.2
        have hcomp := Scheme.Hom.appLE_comp_appLE (j ⁻¹ᵁ U).ι j U (j ⁻¹ᵁ U) ⊤ le_rfl hle_ι'
        have hι_top : (j ⁻¹ᵁ U).ι.appLE (j ⁻¹ᵁ U) ⊤ hle_ι' = (j ⁻¹ᵁ U).topIso.inv := by
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
          exact congrArg (geom πW).presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
        rw [hι_top] at hcomp
        have hcomp' := (congrArg (fun f : Γ(W, U) ⟶ Γ((j ⁻¹ᵁ U).toScheme, ⊤) => f.hom r) hcomp).symm
        rw [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, Scheme.Hom.appLE_eq_app] at hcomp'
        exact hcomp'
      have happ_r := congrArg (fun f : Γ(W, U) ⟶ Γ((j ⁻¹ᵁ U).toScheme, ⊤) => f.hom r) heq_app
      rw [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hL_eq, hR_eq] at happ_r
      rw [← happ_r]
      congr 1
      conv_lhs => rw [← h_step2]
      have h_step1' := hspec_app _ _ (CommRingCat.ofHom (algebraMap R (R ⊗[K] k)))
        ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ((hU.fromSpec.appLE U ⊤ hle_from).hom r))
      have hinv_r : (Scheme.ΓSpecIso (CommRingCat.of R)).inv
          ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ((hU.fromSpec.appLE U ⊤ hle_from).hom r)) =
          (hU.fromSpec.appLE U ⊤ hle_from).hom r := by
        simp
      exact h_step1'.symm.trans
        (congrArg (fun x : Γ(S₁, ⊤) =>
          (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[K] k)))).appTop.hom x) hinv_r)
    rw [← h_step3]
    have hcomp_id : (e_hom.appTop).hom ((e_inv.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (r ⊗ₜ[K] 1))) =
        (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (r ⊗ₜ[K] 1) := by
      have h_id : e_inv.appTop ≫ e_hom.appTop = 𝟙 Γ(T₁, ⊤) := by
        rw [← Scheme.Hom.comp_appTop, hhom_inv, Scheme.Hom.id_appTop]
      exact congrArg (fun f : Γ(T₁, ⊤) ⟶ Γ(T₁, ⊤) =>
        f.hom ((Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (r ⊗ₜ[K] 1))) h_id
    rw [hcomp_id]
    change r ⊗ₜ[K] 1 = (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (r ⊗ₜ[K] 1))
    simp
  · apply φ.symm.injective
    rw [RingEquiv.symm_apply_apply, hφ_inv]
    have h_r : (e_inv.appTop).hom (incR.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
        ((j ⁻¹ᵁ U).ι ≫ q).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
      have h_app : incR.appTop ≫ e_inv.appTop = ((j ⁻¹ᵁ U).ι ≫ q).appTop := by
        rw [← Scheme.Hom.comp_appTop, he_inv_snd]
      exact congrArg (fun f : Γ(Sp k, ⊤) ⟶ Γ((j ⁻¹ᵁ U).toScheme, ⊤) =>
        f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) h_app
    have hq_sp : ((j ⁻¹ᵁ U).ι ≫ q).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
        (j ⁻¹ᵁ U).topIso.inv
          (((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U : (geom πW).Opens) ≤ ⊤)).op).hom
            ((q.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) := by
      have hcomp : ((j ⁻¹ᵁ U).ι ≫ q).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
          (j ⁻¹ᵁ U).ι.appTop ((q.appTop) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
        rw [Scheme.Hom.comp_appTop]
        rfl
      rw [hcomp]
      have hle_ι' : (⊤ : (j ⁻¹ᵁ U).toScheme.Opens) ≤ (j ⁻¹ᵁ U).ι ⁻¹ᵁ (j ⁻¹ᵁ U) :=
        fun (z : (j ⁻¹ᵁ U).toScheme) _ => z.2
      have hmap := Scheme.Hom.map_appLE (j ⁻¹ᵁ U).ι (U := j ⁻¹ᵁ U) (V := ⊤)
        hle_ι' (homOfLE (le_top : (j ⁻¹ᵁ U : (geom πW).Opens) ≤ ⊤)).op
      have hι_top : (j ⁻¹ᵁ U).ι.appLE (j ⁻¹ᵁ U) ⊤ hle_ι' = (j ⁻¹ᵁ U).topIso.inv := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        exact congrArg (geom πW).presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
      have htop_ι : (j ⁻¹ᵁ U).ι.appLE ⊤ ⊤ (fun _ _ => trivial) =
          (j ⁻¹ᵁ U).ι.appTop := by
        simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
        exact Category.comp_id _
      rw [hι_top, htop_ι] at hmap
      exact (congrArg (fun f : Γ(geom πW, ⊤) ⟶ Γ((j ⁻¹ᵁ U).toScheme, ⊤) =>
        f.hom ((q.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) hmap).symm
    rw [hq_sp] at h_r
    have hspec_c : (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : k →+* (R ⊗[K] k)))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
        (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (1 ⊗ₜ[K] c) :=
      hspec_app (CommRingCat.of k) (CommRingCat.of (R ⊗[K] k))
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : k →+* (R ⊗[K] k))) c
    change (e_inv.appTop).hom
        ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : k →+* (R ⊗[K] k)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
        (j ⁻¹ᵁ U).topIso.inv
          (((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U : (geom πW).Opens) ≤ ⊤)).op).hom
            ((q.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) at h_r
    rw [hspec_c] at h_r
    have h_eq : (e_inv.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (1 ⊗ₜ[K] c)) =
        (j ⁻¹ᵁ U).topIso.inv
          (((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U : (geom πW).Opens) ≤ ⊤)).op).hom
            ((q.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) := h_r
    have h_hom_eq : (e_hom.appTop).hom ((j ⁻¹ᵁ U).topIso.inv
        (((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U : (geom πW).Opens) ≤ ⊤)).op).hom
          ((q.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)))) =
        (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (1 ⊗ₜ[K] c) := by
      rw [← h_eq]
      have hcomp := congrArg (fun f : Γ(T₁, ⊤) ⟶ Γ(T₁, ⊤) =>
        f.hom ((Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (1 ⊗ₜ[K] c)))
        (by rw [← Scheme.Hom.comp_appTop, hhom_inv, Scheme.Hom.id_appTop] :
          e_inv.appTop ≫ e_hom.appTop = 𝟙 Γ(T₁, ⊤))
      exact hcomp
    have hinv_c : (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv (1 ⊗ₜ[K] c)) = 1 ⊗ₜ[K] c :=
      congrArg (fun f : CommRingCat.of (R ⊗[K] k) ⟶ CommRingCat.of (R ⊗[K] k) =>
        f.hom (1 ⊗ₜ[K] c))
        (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).inv_hom_id
    exact ((congrArg (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[K] k))).hom h_hom_eq).trans hinv_c).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Base change along `geomProj πW` cannot increase `h0`: `h0 (geomπ πW) (j.lineMap L) ≤ h0 πW L`. -/
private theorem h0_geomProj_le {K : Type} [Field K] {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W]
    (πW : W ⟶ Sp K) [IsProjective πW] [GeometricallyIntegral πW] (L : W.Line) :
    Volume.h0 (geomπ πW) ((geomProj πW).lineMap L) ≤ Volume.h0 πW L := by
  classical
  have := IsProjective.isProper πW
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace πW
  let k := AlgebraicClosure K
  let j := geomProj πW
  let q := geomπ πW
  have sq : IsPullback j q πW (geomBase K) := .of_hasPullback ..
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hfinW : Module.Finite K (S πW L.toMod) := finite_S πW L.fp
  let d := Module.finrank K (S πW L.toMod)
  let b : Module.Basis (Fin d) K (S πW L.toMod) := Module.finBasis K (S πW L.toMod)
  let pullGeomSection : S πW L.toMod → S q (j.lineMap L).toMod := fun a =>
    (j.lineMap L).sectionOfReg (j.rawMap (fun x => a.app x ()))
      (fun y => j.map𝒪.regAt_lineMap ((L.reg_sections a) (j y)))
  have hpull_sum : ∀ (ι' : Type) (s' : Finset ι') (a : ι' → S πW L.toMod),
      pullGeomSection (∑ c ∈ s', a c) = ∑ c ∈ s', pullGeomSection (a c) := fun ι' s' a => by
    induction s' using Finset.induction_on with
    | empty =>
      apply Sheets.Hom.ext; funext x u; cases u
      change j.rawMap (fun _ => (0 : W.Os _)) x = (0 : (geom πW).Os _)
      rw [show (fun _ : W => (0 : W.Os _)) = (0 : W.Raw) from rfl, map_zero]; rfl
    | @insert c s' hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc]
      apply Sheets.Hom.ext; funext x u; cases u
      change j.rawMap (fun z => (a c).app z () + (∑ b ∈ s', a b).app z ()) x =
        (pullGeomSection (a c)).app x () + (∑ b ∈ s', pullGeomSection (a b)).app x ()
      have hadd : (fun z => (a c).app z () + (∑ b ∈ s', a b).app z ()) =
          (fun z => (a c).app z ()) + (fun z => (∑ b ∈ s', a b).app z ()) := rfl
      rw [hadd, map_add]
      have h1 : (pullGeomSection (a c)).app x () = j.rawMap (fun z => (a c).app z ()) x :=
        (j.lineMap L).sectionOfReg_apply _ _ x ()
      rw [h1, ← ih]
      rfl
  have hpull_smul : ∀ (c : K) (a : S πW L.toMod),
      pullGeomSection (c • a) = (algebraMap K k c) • pullGeomSection a := fun c a => by
    apply Sheets.Hom.ext
    funext x u
    cases u
    let ca : S πW L.toMod := c • a
    let a_raw : W.Raw := fun z => a.app z ()
    let ca_raw : W.Raw := fun z => ca.app z ()
    have hpt : ca_raw = πW.spCoord c * a_raw := by
      funext z
      change (πW.spSections c).app z () • a.app z () = πW.spCoord c z • a.app z ()
      exact congrArg (fun v : W.Os z => v • a.app z ()) (πW.spSections_apply c z ())
    change j.rawMap ca_raw x =
      q.spCoord (algebraMap K k c) x • (pullGeomSection a).app x ()
    rw [hpt, map_mul]
    change j.rawMap (πW.spCoord c) x * j.rawMap a_raw x = _
    have hsp_eq : j.rawMap (πW.spCoord c) x = q.spCoord (algebraMap K k c) x := by
      have h1 : (q ≫ Sp.map (algebraMap K k)).spCoord c x = q.spCoord (algebraMap K k c) x :=
        congrFun (Scheme.Hom.spCoord_comp_map q (algebraMap K k) c) x
      have h2 : q ≫ Sp.map (algebraMap K k) = j ≫ πW := sq.w.symm
      rw [h2] at h1
      exact (congrFun (Scheme.Hom.comp_spCoord j πW c) x).symm.trans h1
    rw [hsp_eq]
    have h2 : (pullGeomSection a).app x () = j.rawMap a_raw x :=
      (j.lineMap L).sectionOfReg_apply _ _ x ()
    rw [h2]
    rfl
  have hloc : ∀ x : W, ∃ (U : W.Opens) (t tInv : W.Raw), IsAffineOpen U ∧ x ∈ U ∧
      L.RegOn U t ∧ (∀ y ∈ U, t y * tInv y = 1) := fun x => by
    obtain ⟨u, hu⟩ := L.trivialization x
    obtain ⟨U₁, hU₁, hU₁_open, hxU₁⟩ := eventually_nhds_iff.mp hu
    obtain ⟨_, ⟨U, hU_aff, rfl⟩, hxU, hUsub⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open hxU₁ hU₁_open
    let t_val : W.Raw := fun y => u.val y
    let tInv_val : W.Raw := fun y => (u⁻¹ : W.𝒪.Rawˣ).val y
    have huU : ∀ y ∈ U, ∀ s : W.Raw,
        Sheets.RegAt L.sheets y s ↔ W.𝒪.RegAt y (tInv_val * s) :=
      fun y hy => hU₁ y (hUsub hy)
    have hinv_mul : tInv_val * t_val = 1 := by
      funext z
      change (u⁻¹ : W.𝒪.Rawˣ).val z * u.val z = 1
      exact congrArg (fun f : W.𝒪.Raw => f z) (Units.inv_mul u)
    have hmul_inv : t_val * tInv_val = 1 := by
      funext z
      change u.val z * (u⁻¹ : W.𝒪.Rawˣ).val z = 1
      exact congrArg (fun f : W.𝒪.Raw => f z) (Units.mul_inv u)
    have ht_reg : L.RegOn U t_val := fun y hy =>
      (huU y hy t_val).mpr (by
        rw [hinv_mul]; exact W.𝒪.regAt_one y)
    exact ⟨U, t_val, tInv_val, hU_aff, hxU, ht_reg, fun z _ => congrFun hmul_inv z⟩
  choose U₀ t₀ tInv₀ hU₀_aff ht₀_mem ht₀_reg ht₀_mul using hloc
  have hcov : (Set.univ : Set W) ⊆ ⋃ x : W, (U₀ x : Set W) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, ht₀_mem x⟩
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover (fun x => (U₀ x : Set W))
    (fun x => (U₀ x).isOpen) hcov
  have hW_ne' : Nonempty W := ⟨genericPoint W⟩
  let ι := { i : W // i ∈ F }
  let U : ι → W.Opens := fun i => U₀ i.1
  let t : ι → W.Raw := fun i => t₀ i.1
  let tInv : ι → W.Raw := fun i => tInv₀ i.1
  have hU_aff : ∀ i : ι, IsAffineOpen (U i) := fun i => hU₀_aff i.1
  have ht_reg : ∀ (i : ι) ⦃x : W⦄, x ∈ U i → L.RegAt x (t i) := fun i x hx => ht₀_reg i.1 hx
  have ht_mul : ∀ (i : ι) (y : W), y ∈ U i → t i y * tInv i y = 1 := fun i y hy => ht₀_mul i.1 y hy
  have hU_cov : ∀ x : W, ∃ i : ι, x ∈ U i := fun x => by
    obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x))
    exact ⟨⟨i, hiF⟩, hxi⟩
  let _ : ∀ i : ι, Algebra K Γ(W, U i) := fun i =>
    (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ πW.appLE ⊤ (U i) le_top).hom).toAlgebra
  have hφ_ex : ∀ i : ι, ∃ φ : (Γ(W, U i) ⊗[K] k) ≃+* Γ(geom πW, j ⁻¹ᵁ U i),
      (∀ r : Γ(W, U i), φ (r ⊗ₜ[K] 1) = (j.app (U i)).hom r) ∧
      (∀ c : k, φ (1 ⊗ₜ[K] c) =
        ((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U i : (geom πW).Opens) ≤ ⊤)).op).hom
          ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) :=
    fun i => affineOpen_geom_sections_equiv πW (U i) (hU_aff i)
  choose φ hφ_left hφ_right using hφ_ex
  have hgeom_loc : ∀ (s : S q (j.lineMap L).toMod) (i : ι),
      ∃ g : Γ(geom πW, j ⁻¹ᵁ U i), ∀ y (hy : y ∈ j ⁻¹ᵁ U i),
        (geom πW).germOs (j ⁻¹ᵁ U i) y hy g * j.rawMap (t i) y = s.app y () := by
    intro s i
    let s_raw : (geom πW).Raw := fun y => s.app y ()
    have hregW : (geom πW).RegOn (j ⁻¹ᵁ U i) (j.rawMap (tInv i) * s_raw) := fun y hy => by
      obtain ⟨u, hu⟩ := (j.lineMap L).exists_frame' y
      have ht_reg_j : (j.lineMap L).RegAt y (j.rawMap (t i)) :=
        (ht_reg i hy).pull j
      have hg_s : (geom πW).RegAt y ((u⁻¹ : (geom πW).Rawˣ).val * s_raw) :=
        hu.frame_iff'.mp ((j.lineMap L).reg_sections s y)
      have hg_t : (geom πW).RegAt y ((u⁻¹ : (geom πW).Rawˣ).val * j.rawMap (t i)) :=
        hu.frame_iff'.mp ht_reg_j
      let f_t : (geom πW).Raw := fun z => if hz : z ∈ j ⁻¹ᵁ U i then j.rawMap (t i) z else 1
      let f_ti : (geom πW).Raw := fun z => if hz : z ∈ j ⁻¹ᵁ U i then j.rawMap (tInv i) z else 1
      have hf_mul : f_ti * f_t = 1 := funext fun z => by
        by_cases hz : z ∈ j ⁻¹ᵁ U i
        · simp only [f_ti, f_t, hz, ↓reduceDIte, Pi.mul_apply]
          change j.mapOs z (tInv i (j z)) * j.mapOs z (t i (j z)) = 1
          rw [← map_mul, show tInv i (j z) * t i (j z) = 1 by rw [mul_comm]; exact ht_mul i (j z) hz,
            map_one]
        · change (if hz' : z ∈ j ⁻¹ᵁ U i then j.rawMap (tInv i) z else 1) *
            (if hz' : z ∈ j ⁻¹ᵁ U i then j.rawMap (t i) z else 1) = 1
          simp only [hz, ↓reduceDIte, mul_one]
      have hf_mul' : f_t * f_ti = 1 := by rw [mul_comm]; exact hf_mul
      let ut_raw : (geom πW).Rawˣ := ⟨f_t, f_ti, hf_mul', hf_mul⟩
      let a : (geom πW).Rawˣ := u⁻¹ * ut_raw
      have ha_one : (1 : (geom πW).Line).RegAt y a.val := by
        refine (geom πW).regAt_𝒪.mpr (hg_t.congr ?_)
        filter_upwards [(j ⁻¹ᵁ U i).isOpen.mem_nhds hy] with z hz
        change (u⁻¹ : (geom πW).Rawˣ).val z * j.rawMap (t i) z =
          (u⁻¹ : (geom πW).Rawˣ).val z * (if h : z ∈ j ⁻¹ᵁ U i then j.rawMap (t i) z else 1)
        split_ifs with h
        · rfl
        · exact absurd hz h
      have ha_inv_one : (1 : (geom πW).Line).RegAt y (a⁻¹ : (geom πW).Rawˣ).val := by
        have h := LineBundle.RegAt.inv ha_one
        rwa [inv_one] at h
      have hs_one : (1 : (geom πW).Line).RegAt y ((u⁻¹ : (geom πW).Rawˣ).val * s_raw) :=
        (geom πW).regAt_𝒪.mpr hg_s
      have hprod_one : (1 : (geom πW).Line).RegAt y
          ((a⁻¹ : (geom πW).Rawˣ).val * ((u⁻¹ : (geom πW).Rawˣ).val * s_raw)) := by
        have h := ha_inv_one.mul hs_one
        rwa [mul_one] at h
      refine (geom πW).regAt_𝒪.mp (hprod_one.congr ?_)
      filter_upwards [(j ⁻¹ᵁ U i).isOpen.mem_nhds hy] with z hz
      change (ut_raw⁻¹ : (geom πW).Rawˣ).val z * u.val z * (u⁻¹.val z * s_raw z) =
        j.rawMap (tInv i) z * s_raw z
      have hu1 : u.val z * u⁻¹.val z = 1 := congrFun u.mul_inv z
      calc (ut_raw⁻¹ : (geom πW).Rawˣ).val z * u.val z * (u⁻¹.val z * s_raw z)
          = (ut_raw⁻¹ : (geom πW).Rawˣ).val z * (u.val z * u⁻¹.val z) * s_raw z := by ring
        _ = (ut_raw⁻¹ : (geom πW).Rawˣ).val z * s_raw z := by rw [hu1, mul_one]
        _ = j.rawMap (tInv i) z * s_raw z := by
            change (if h : z ∈ j ⁻¹ᵁ U i then j.rawMap (tInv i) z else 1) * s_raw z =
              j.rawMap (tInv i) z * s_raw z
            split_ifs with h
            · rfl
            · exact absurd hz h
    refine ⟨hregW.sectionOf, fun y hy => ?_⟩
    have h1 : (geom πW).germOs (j ⁻¹ᵁ U i) y hy hregW.sectionOf =
        j.rawMap (tInv i) y * s_raw y := hregW.germOs_sectionOf y hy
    rw [h1, mul_assoc]
    have hti_mul : j.rawMap (tInv i) y * j.rawMap (t i) y = 1 := by
      have hmap : j.rawMap (tInv i) y * j.rawMap (t i) y = j.rawMap (tInv i * t i) y :=
        (congrFun (map_mul j.rawMap (tInv i) (t i)) y).symm
      rw [hmap]
      have hm : (tInv i * t i) (j y) = 1 := by
        change tInv i (j y) * t i (j y) = 1
        rw [mul_comm]; exact ht_mul i (j y) hy
      change j.mapOs y ((tInv i * t i) (j y)) = 1
      rw [hm, map_one]
    calc j.rawMap (tInv i) y * (s_raw y * j.rawMap (t i) y)
        = j.rawMap (tInv i) y * j.rawMap (t i) y * s_raw y := by ring
      _ = s_raw y := by rw [hti_mul, one_mul]
  have hspan : Submodule.span k (Set.range (pullGeomSection ∘ b)) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    choose g hg using hgeom_loc s
    let f : ∀ i : ι, Γ(W, U i) ⊗[K] k := fun i => (φ i).symm (g i)
    let ιk := Module.Basis.ofVectorSpaceIndex K k
    let Bk : Module.Basis ιk K k := Module.Basis.ofVectorSpace K k
    have hfin_supp : ∀ i : ι, ∃ F₀ : Finset ιk,
        f i = ∑ c ∈ F₀, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) (f i))) ⊗ₜ[K] Bk c := by
      intro i
      have hgen : ∀ z : Γ(W, U i) ⊗[K] k, ∃ F₀ : Finset ιk,
          z = ∑ c ∈ F₀, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) z)) ⊗ₜ[K] Bk c := by
        intro z
        refine TensorProduct.inductionOn
          (motive := fun v => ∃ F₀ : Finset ιk,
            v = ∑ c ∈ F₀, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) v)) ⊗ₜ[K] Bk c)
          z ?_ ?_
        · intro r c
          let F₀ : Finset ιk := (Bk.repr c).support
          refine ⟨F₀, ?_⟩
          have hc : c = ∑ x ∈ F₀, (Bk.coord x c) • Bk x := by
            conv_lhs => rw [← Bk.linearCombination_repr c]
            rw [Finsupp.linearCombination_apply, Finsupp.sum]
            rfl
          conv_lhs => rw [hc]
          rw [TensorProduct.tmul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', LinearMap.lTensor_tmul,
            TensorProduct.rid_tmul]
        · intro x y ⟨Fx, hFx⟩ ⟨Fy, hFy⟩
          refine ⟨Fx ∪ Fy, ?_⟩
          have hadd : ∀ c : ιk, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) (x + y))) ⊗ₜ[K] Bk c =
              ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) x)) ⊗ₜ[K] Bk c +
              ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) y)) ⊗ₜ[K] Bk c := fun c => by
            rw [map_add, map_add, TensorProduct.add_tmul]
          simp_rw [hadd]
          rw [Finset.sum_add_distrib]
          have hsub_x : ∑ c ∈ Fx, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) x)) ⊗ₜ[K] Bk c =
              ∑ c ∈ Fx ∪ Fy, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) x)) ⊗ₜ[K] Bk c := by
            apply Finset.sum_subset Finset.subset_union_left
            intro c _ hc
            have hzero : (TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) x) = 0 := by
              rw [hFx, map_sum, map_sum, Finset.sum_eq_zero]
              intro a ha
              rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
                Module.Basis.repr_self]
              have hac : c ≠ a := fun e => hc (e.symm ▸ ha)
              simp [hac.symm]
            rw [hzero, TensorProduct.zero_tmul]
          have hsub_y : ∑ c ∈ Fy, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) y)) ⊗ₜ[K] Bk c =
              ∑ c ∈ Fx ∪ Fy, ((TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) y)) ⊗ₜ[K] Bk c := by
            apply Finset.sum_subset Finset.subset_union_right
            intro c _ hc
            have hzero : (TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) y) = 0 := by
              rw [hFy, map_sum, map_sum, Finset.sum_eq_zero]
              intro a ha
              rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
                Module.Basis.repr_self]
              have hac : c ≠ a := fun e => hc (e.symm ▸ ha)
              simp [hac.symm]
            rw [hzero, TensorProduct.zero_tmul]
          rw [← hsub_x, ← hsub_y, ← hFx, ← hFy]
      exact hgen (f i)
    choose F₀ hF₀ using hfin_supp
    let F : Finset ιk := Finset.univ.biUnion F₀
    let r : ∀ i : ι, ιk → Γ(W, U i) := fun i c =>
      (TensorProduct.rid K Γ(W, U i)) ((LinearMap.lTensor (Γ(W, U i)) (Bk.coord c)) (f i))
    have hf_eq : ∀ i : ι, f i = ∑ c ∈ F, r i c ⊗ₜ[K] Bk c := fun i => by
      rw [hF₀ i]
      apply Finset.sum_subset (Finset.subset_biUnion_of_mem F₀ (Finset.mem_univ i))
      intro c _ hc
      have hc0 : r i c = 0 := by
        dsimp only [r]
        rw [hF₀ i, map_sum, map_sum, Finset.sum_eq_zero]
        intro a ha
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
        have hac : c ≠ a := fun e => hc (e.symm ▸ ha)
        simp [hac.symm]
      change r i c ⊗ₜ[K] Bk c = 0
      rw [hc0, TensorProduct.zero_tmul]
    have hcompat : ∀ (c : ιk) (i₁ i₂ : ι) (z : W) (hz₁ : z ∈ U i₁) (hz₂ : z ∈ U i₂),
        W.germOs (U i₁) z hz₁ (r i₁ c) * t i₁ z = W.germOs (U i₂) z hz₂ (r i₂ c) * t i₂ z := by
      intro c i₁ i₂ z hz₁ hz₂
      obtain ⟨y, rfl⟩ := j.surjective z
      let zW : W := j y
      have htm1 : j.rawMap (t i₁) y * j.rawMap (tInv i₁) y = 1 := by
        have hmap : j.rawMap (t i₁) y * j.rawMap (tInv i₁) y = j.rawMap (t i₁ * tInv i₁) y :=
          (congrFun (map_mul j.rawMap (t i₁) (tInv i₁)) y).symm
        rw [hmap]
        have hm : (t i₁ * tInv i₁) zW = 1 := ht_mul i₁ zW hz₁
        change j.mapOs y ((t i₁ * tInv i₁) zW) = 1
        rw [hm, map_one]
      have htm2 : j.rawMap (t i₂) y * j.rawMap (tInv i₂) y = 1 := by
        have hmap : j.rawMap (t i₂) y * j.rawMap (tInv i₂) y = j.rawMap (t i₂ * tInv i₂) y :=
          (congrFun (map_mul j.rawMap (t i₂) (tInv i₂)) y).symm
        rw [hmap]
        have hm : (t i₂ * tInv i₂) zW = 1 := ht_mul i₂ zW hz₂
        change j.mapOs y ((t i₂ * tInv i₂) zW) = 1
        rw [hm, map_one]
      have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip inferInstance
      have h_germ_inj_aff : ∀ (i : ι) (hy : zW ∈ U i),
          Function.Injective ((geom πW).germOs (j ⁻¹ᵁ U i) y hy) := by
        intro i hy
        have hpre : IsAffineOpen (j ⁻¹ᵁ U i) := (hU_aff i).preimage j
        have hgen_mem : genericPoint (geom πW) ∈ j ⁻¹ᵁ U i :=
          (genericPoint_specializes y).mem_open (j ⁻¹ᵁ U i).isOpen hy
        let ev := (geom πW).germOs (j ⁻¹ᵁ U i) (genericPoint (geom πW)) hgen_mem
        have hinj := germ_injective_of_isIntegral (geom πW) (genericPoint (geom πW)) hgen_mem
        have h10 : (1 : Γ(geom πW, j ⁻¹ᵁ U i)) ≠ 0 := fun h10 => by
          have h0 : ev (1 : Γ(geom πW, j ⁻¹ᵁ U i)) = ev 0 := congrArg ev h10
          rw [map_one, map_zero] at h0
          exact one_ne_zero h0
        have : Nontrivial Γ(geom πW, j ⁻¹ᵁ U i) := ⟨⟨0, 1, h10.symm⟩⟩
        have hdom : NoZeroDivisors Γ(geom πW, j ⁻¹ᵁ U i) := by
          refine ⟨fun {a b} hab => ?_⟩
          have h1 := congrArg ev hab
          rw [map_mul, map_zero] at h1
          rcases mul_eq_zero.mp h1 with ha | hb
          · exact Or.inl (hinj (ha.trans (map_zero ev).symm))
          · exact Or.inr (hinj (hb.trans (map_zero ev).symm))
        let M_sub : Submonoid Γ(geom πW, j ⁻¹ᵁ U i) := (hpre.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
        have hle_nzd : M_sub ≤ nonZeroDivisors Γ(geom πW, j ⁻¹ᵁ U i) :=
          fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 => hx (h0 ▸ Submodule.zero_mem _))
        let _ : Algebra Γ(geom πW, j ⁻¹ᵁ U i) ((geom πW).Os y) :=
          ((geom πW).germOs (j ⁻¹ᵁ U i) y hy).toAlgebra
        have _ : IsLocalization M_sub ((geom πW).Os y) := hpre.isLocalization_stalk ⟨y, hy⟩
        exact IsLocalization.injective ((geom πW).Os y) hle_nzd
      let kToOs : K →+* W.Os zW :=
        { toFun := fun a => πW.spCoord a zW
          map_one' := by change πW.spCoord 1 zW = 1; rw [map_one]; rfl
          map_mul' := fun a b => by change πW.spCoord (a * b) zW = πW.spCoord a zW * πW.spCoord b zW; rw [map_mul]; rfl
          map_zero' := by change πW.spCoord 0 zW = 0; rw [map_zero]; rfl
          map_add' := fun a b => by change πW.spCoord (a + b) zW = πW.spCoord a zW + πW.spCoord b zW; rw [map_add]; rfl }
      let k'ToOsY : k →+* (geom πW).Os y :=
        { toFun := fun b => q.spCoord b y
          map_one' := by change q.spCoord 1 y = 1; rw [map_one]; rfl
          map_mul' := fun a b => by change q.spCoord (a * b) y = q.spCoord a y * q.spCoord b y; rw [map_mul]; rfl
          map_zero' := by change q.spCoord 0 y = 0; rw [map_zero]; rfl
          map_add' := fun a b => by change q.spCoord (a + b) y = q.spCoord a y + q.spCoord b y; rw [map_add]; rfl }
      let kToOsY : K →+* (geom πW).Os y := k'ToOsY.comp (algebraMap K k)
      let _ : Algebra K (W.Os zW) := kToOs.toAlgebra
      let _ : Algebra K ((geom πW).Os y) := kToOsY.toAlgebra
      let _ : Algebra k ((geom πW).Os y) := k'ToOsY.toAlgebra
      have hsp_eq_y : ∀ a : K, j.mapOs y (πW.spCoord a zW) = q.spCoord (algebraMap K k a) y := fun a => by
        have h1 : (q ≫ Sp.map (algebraMap K k)).spCoord a y = q.spCoord (algebraMap K k a) y :=
          congrFun (Scheme.Hom.spCoord_comp_map q (algebraMap K k) a) y
        have h2 : q ≫ Sp.map (algebraMap K k) = j ≫ πW := sq.w.symm
        rw [h2] at h1
        have h3 : (j ≫ πW).spCoord a y = j.mapOs y (πW.spCoord a zW) :=
          congrFun (Scheme.Hom.comp_spCoord j πW a) y
        exact h3.symm.trans h1
      have htower : IsScalarTower K k ((geom πW).Os y) :=
        IsScalarTower.of_algebraMap_eq fun a => rfl
      let incR : k →ₐ[K] (geom πW).Os y :=
        { toRingHom := k'ToOsY
          commutes' := fun _ => rfl }
      let jAlg : W.Os zW →ₐ[K] (geom πW).Os y :=
        { toRingHom := j.mapOs y
          commutes' := fun a => hsp_eq_y a }
      let ψ : (W.Os zW ⊗[K] k) →+* (geom πW).Os y :=
        (Algebra.TensorProduct.lift jAlg incR (fun _ _ => Commute.all _ _)).toRingHom
      have hψ1 : ∀ a : W.Os zW, ψ (a ⊗ₜ[K] 1) = j.mapOs y a := fun a => by
        change (Algebra.TensorProduct.lift jAlg incR (fun _ _ => Commute.all _ _)) (a ⊗ₜ[K] 1) = j.mapOs y a
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl
      have hψ2 : ∀ b : k, ψ (1 ⊗ₜ[K] b) = k'ToOsY b := fun b => by
        change (Algebra.TensorProduct.lift jAlg incR (fun _ _ => Commute.all _ _)) (1 ⊗ₜ[K] b) = k'ToOsY b
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rfl
      have hk'ToOsY_eq : ∀ (i : ι) (hy : j y ∈ U i) (b : k),
          k'ToOsY b =
            (geom πW).germOs (j ⁻¹ᵁ U i) y hy
              (((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U i : (geom πW).Opens) ≤ ⊤)).op).hom
                ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv b))) := fun i hy b => by
        change q.spCoord b y = _
        rw [(geom πW).germOs_res (homOfLE le_top) y hy]
        have h3 : (geom πW).germOs ⊤ y trivial
            ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv b)) =
            q.mapOs y ((Sp k).germOs ⊤ (q y) trivial
              ((Scheme.ΓSpecIso (CommRingCat.of k)).inv b)) :=
          (q.mapOs_germOs ⊤ y trivial _).symm
        rw [h3, sp_germOs_top_ΓSpecIso_inv k (q y) b]
        change q.rawMap (Sp.raw b) y = q.spCoord b y
        rfl
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        obtain ⟨i, hzi⟩ := hU_cov zW
        let R := Γ(W, U i)
        let _ : Algebra K R :=
          (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ πW.appLE ⊤ (U i) le_top).hom).toAlgebra
        let _ : Algebra R (W.Os zW) := (W.germOs (U i) zW hzi).toAlgebra
        have hu_decomp : ∃ F' : Finset ιk, u = ∑ a ∈ F', ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) u)) ⊗ₜ[K] Bk a := by
          have hgen : ∀ v : W.Os zW ⊗[K] k, ∃ F' : Finset ιk,
              v = ∑ a ∈ F', ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v)) ⊗ₜ[K] Bk a := by
            intro v
            refine TensorProduct.inductionOn
              (motive := fun w => ∃ F' : Finset ιk,
                w = ∑ a ∈ F', ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) w)) ⊗ₜ[K] Bk a)
              v ?_ ?_
            · intro w c₀
              let F' : Finset ιk := (Bk.repr c₀).support
              refine ⟨F', ?_⟩
              have hc₀ : c₀ = ∑ x ∈ F', (Bk.coord x c₀) • Bk x := by
                conv_lhs => rw [← Bk.linearCombination_repr c₀]
                rw [Finsupp.linearCombination_apply, Finsupp.sum]
                rfl
              conv_lhs => rw [hc₀]
              rw [TensorProduct.tmul_sum]
              apply Finset.sum_congr rfl
              intro x _
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', LinearMap.lTensor_tmul,
                TensorProduct.rid_tmul]
            · intro v₁ v₂ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
              refine ⟨F₁ ∪ F₂, ?_⟩
              have hadd : ∀ a : ιk, ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) (v₁ + v₂))) ⊗ₜ[K] Bk a =
                  ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₁)) ⊗ₜ[K] Bk a +
                  ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₂)) ⊗ₜ[K] Bk a := fun a => by
                rw [map_add, map_add, TensorProduct.add_tmul]
              simp_rw [hadd]
              rw [Finset.sum_add_distrib]
              have hs1 : ∑ a ∈ F₁, ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₁)) ⊗ₜ[K] Bk a =
                  ∑ a ∈ F₁ ∪ F₂, ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₁)) ⊗ₜ[K] Bk a := by
                apply Finset.sum_subset Finset.subset_union_left
                intro a _ ha
                have hz0 : (TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₁) = 0 := by
                  rw [hF₁, map_sum, map_sum, Finset.sum_eq_zero]
                  intro x hx
                  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
                    Module.Basis.repr_self]
                  have hne : a ≠ x := fun e => ha (e.symm ▸ hx)
                  simp [hne.symm]
                rw [hz0, TensorProduct.zero_tmul]
              have hs2 : ∑ a ∈ F₂, ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₂)) ⊗ₜ[K] Bk a =
                  ∑ a ∈ F₁ ∪ F₂, ((TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₂)) ⊗ₜ[K] Bk a := by
                apply Finset.sum_subset Finset.subset_union_right
                intro a _ ha
                have hz0 : (TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) v₂) = 0 := by
                  rw [hF₂, map_sum, map_sum, Finset.sum_eq_zero]
                  intro x hx
                  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
                    Module.Basis.repr_self]
                  have hne : a ≠ x := fun e => ha (e.symm ▸ hx)
                  simp [hne.symm]
                rw [hz0, TensorProduct.zero_tmul]
              rw [← hs1, ← hs2, ← hF₁, ← hF₂]
          exact hgen u
        obtain ⟨F', hF'⟩ := hu_decomp
        let w : ιk → W.Os zW := fun a => (TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord a)) u)
        let P_W := ((hU_aff i).primeIdealOf ⟨zW, hzi⟩).asIdeal
        have hP_prime : P_W.IsPrime := ((hU_aff i).primeIdealOf ⟨zW, hzi⟩).isPrime
        have hlocW : IsLocalization.AtPrime (W.Os zW) P_W := (hU_aff i).isLocalization_stalk ⟨zW, hzi⟩
        have hclear : ∃ (d : Γ(W, U i)) (hd : d ∉ P_W) (s_r : ιk → Γ(W, U i)),
            ∀ a ∈ F', W.germOs (U i) zW hzi d * w a = W.germOs (U i) zW hzi (s_r a) := by
          have hex_a : ∀ a : ιk, ∃ (da sa : Γ(W, U i)), da ∉ P_W ∧
              W.germOs (U i) zW hzi da * w a = W.germOs (U i) zW hzi sa := fun a => by
            obtain ⟨⟨sa, da⟩, heq⟩ := IsLocalization.surj P_W.primeCompl (w a)
            refine ⟨da.1, sa, da.2, ?_⟩
            have heq' : w a * W.germOs (U i) zW hzi da.1 = W.germOs (U i) zW hzi sa := heq
            rw [mul_comm]
            exact heq'
          choose da sa hda_mem hda_eq using hex_a
          let d : Γ(W, U i) := ∏ a ∈ F', da a
          have hd_mem : d ∉ P_W := fun hdP => by
            have hprod : ∀ s : Finset ιk, (∏ b ∈ s, da b) ∈ P_W → ∃ b ∈ s, da b ∈ P_W := fun s => by
              induction s using Finset.induction_on with
              | empty => intro h; rw [Finset.prod_empty] at h; exact absurd h hP_prime.one_notMem
              | @insert b s hb ih =>
                intro h; rw [Finset.prod_insert hb] at h
                rcases hP_prime.mul_mem_iff_mem_or_mem.mp h with h1 | h2
                · exact ⟨b, Finset.mem_insert_self b s, h1⟩
                · obtain ⟨b', hb's, hb'P⟩ := ih h2
                  exact ⟨b', Finset.mem_insert_of_mem hb's, hb'P⟩
            obtain ⟨a, haF, haP⟩ := hprod F' hdP
            exact hda_mem a haP
          refine ⟨d, hd_mem, fun a => (∏ b ∈ F'.erase a, da b) * sa a, fun a ha => ?_⟩
          have hd_split : d = da a * ∏ b ∈ F'.erase a, da b := by
            dsimp only [d]
            rw [← Finset.mul_prod_erase F' da ha]
          calc W.germOs (U i) zW hzi d * w a
              = W.germOs (U i) zW hzi (da a * ∏ b ∈ F'.erase a, da b) * w a := by rw [hd_split]
            _ = W.germOs (U i) zW hzi (da a) * W.germOs (U i) zW hzi (∏ b ∈ F'.erase a, da b) * w a := by
                  rw [map_mul]
            _ = W.germOs (U i) zW hzi (∏ b ∈ F'.erase a, da b) *
                  (W.germOs (U i) zW hzi (da a) * w a) := by ring
            _ = W.germOs (U i) zW hzi (∏ b ∈ F'.erase a, da b) *
                  W.germOs (U i) zW hzi (sa a) := by rw [hda_eq a]
            _ = W.germOs (U i) zW hzi ((∏ b ∈ F'.erase a, da b) * sa a) := by rw [map_mul]
        obtain ⟨d, hd_mem, s_r, hds⟩ := hclear
        let germAlg : R →ₐ[K] W.Os zW :=
          { toRingHom := W.germOs (U i) zW hzi
            commutes' := fun a => by
              change W.germOs (U i) zW hzi (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                πW.appLE ⊤ (U i) le_top).hom a) = πW.spCoord a zW
              have h1 : πW.spCoord a zW = W.germOs (U i) zW hzi
                  ((πW.appLE ⊤ (U i) le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)) := by
                change πW.rawMap (Sp.raw a) zW = _
                rw [Scheme.Hom.rawMap_apply, ← sp_germOs_top_ΓSpecIso_inv K (πW zW) a]
                have h2 := πW.mapOs_germOs ⊤ zW trivial ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)
                change πW.mapOs zW ((Sp K).germOs ⊤ (πW zW) trivial
                    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)) =
                  W.germOs (U i) zW hzi ((πW.app ⊤ ≫ W.presheaf.map (homOfLE _).op).hom
                    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a))
                rw [h2]
                simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
                exact (W.germOs_res (homOfLE (le_top : U i ≤ πW ⁻¹ᵁ ⊤)) zW hzi _).symm
              exact h1.symm }
        let germTP : (R ⊗[K] k) →+* (W.Os zW ⊗[K] k) :=
          (Algebra.TensorProduct.map germAlg (AlgHom.id K k)).toRingHom
        have hgermTP_tmul : ∀ (r : R) (b : k),
            germTP (r ⊗ₜ[K] b) = W.germOs (U i) zW hzi r ⊗ₜ[K] b := fun r b => by
          change (Algebra.TensorProduct.map germAlg (AlgHom.id K k)) (r ⊗ₜ[K] b) = _
          rw [Algebra.TensorProduct.map_tmul]
          rfl
        have hψ_germTP : ∀ z : R ⊗[K] k,
            ψ (germTP z) = (geom πW).germOs (j ⁻¹ᵁ U i) y hzi (φ i z) := fun z => by
          refine TensorProduct.inductionOn
            (motive := fun z => ψ (germTP z) = (geom πW).germOs (j ⁻¹ᵁ U i) y hzi (φ i z))
            z ?_ ?_
          · intro r b
            rw [hgermTP_tmul]
            have htm : W.germOs (U i) zW hzi r ⊗ₜ[K] b =
                (W.germOs (U i) zW hzi r ⊗ₜ[K] (1 : k)) * ((1 : W.Os zW) ⊗ₜ[K] b) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
            have htm' : r ⊗ₜ[K] b = (r ⊗ₜ[K] (1 : k)) * ((1 : R) ⊗ₜ[K] b) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
            rw [htm, htm', map_mul ψ, hψ1, hψ2, map_mul (φ i), hφ_left, hφ_right, map_mul]
            have h1 : j.mapOs y (W.germOs (U i) zW hzi r) =
                (geom πW).germOs (j ⁻¹ᵁ U i) y hzi ((j.app (U i)).hom r) :=
              j.mapOs_germOs (U i) y hzi r
            rw [h1, hk'ToOsY_eq i hzi b]
          · intro x₁ x₂ ih₁ ih₂
            rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
        have hsmul_u : germTP (∑ a ∈ F', s_r a ⊗ₜ[K] Bk a) = W.germOs (U i) zW hzi d • u := by
          rw [map_sum, hF', Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          rw [hgermTP_tmul, ← hds a ha, TensorProduct.smul_tmul', Algebra.smul_def,
            Algebra.algebraMap_self, RingHom.id_apply]
        have hsum0 : ∑ a ∈ F', s_r a ⊗ₜ[K] Bk a = 0 := by
          apply (φ i).injective
          apply h_germ_inj_aff i hzi
          rw [map_zero, ← hψ_germTP, hsmul_u]
          have hψ_smul : ψ (W.germOs (U i) zW hzi d • u) = j.mapOs y (W.germOs (U i) zW hzi d) * ψ u := by
            have hmul : W.germOs (U i) zW hzi d • u = (W.germOs (U i) zW hzi d ⊗ₜ[K] (1 : k)) * u := by
              rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
                RingHom.id_apply]
            rw [hmul, map_mul, hψ1]
          rw [hψ_smul, hu, mul_zero, map_zero]
        have hlin : LinearIndependent K (fun a : F' => Bk a.1) :=
          Bk.linearIndependent.comp Subtype.val Subtype.val_injective
        have hds0 : ∀ a ∈ F', s_r a = 0 := fun a ha => by
          have h0 := tensorProduct_coeff_eq_zero hlin (r := fun x : F' => s_r x.1)
            (by rw [Finset.univ_eq_attach, Finset.sum_attach F' (fun a => s_r a ⊗ₜ[K] Bk a)]; exact hsum0)
            ⟨a, ha⟩
          exact germ_injective_of_isIntegral W zW hzi (congrArg (W.germOs (U i) zW hzi) h0)
        rw [hF']
        apply Finset.sum_eq_zero
        intro a ha
        have hwa0 : w a = 0 := by
          have h1 : W.germOs (U i) zW hzi d * w a = 0 := by
            rw [hds a ha, hds0 a ha, map_zero]
          have hdu : IsUnit (W.germOs (U i) zW hzi d) :=
            IsLocalization.map_units (W.Os zW) (⟨d, hd_mem⟩ : P_W.primeCompl)
          exact hdu.mul_right_eq_zero.mp h1
        change w a ⊗ₜ[K] Bk a = 0
        rw [hwa0, TensorProduct.zero_tmul]
      let sy : (geom πW).Os y := s.app y ()
      have h_eval_f : ∀ (i : ι) (hz : zW ∈ U i),
          sy * j.rawMap (tInv i) y =
            ψ (∑ a ∈ F, W.germOs (U i) zW hz (r i a) ⊗ₜ[K] Bk a) := by
        intro i hz
        have hyz : y ∈ j ⁻¹ᵁ U i := hz
        have h2 : (geom πW).germOs (j ⁻¹ᵁ U i) y hyz (φ i (f i)) =
            ψ (∑ a ∈ F, W.germOs (U i) zW hz (r i a) ⊗ₜ[K] Bk a) := by
          rw [hf_eq i, map_sum, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro a _
          have htmul : r i a ⊗ₜ[K] Bk a = (r i a ⊗ₜ[K] (1 : k)) * ((1 : Γ(W, U i)) ⊗ₜ[K] Bk a) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have htmul2 : W.germOs (U i) zW hz (r i a) ⊗ₜ[K] Bk a =
              (W.germOs (U i) zW hz (r i a) ⊗ₜ[K] (1 : k)) * ((1 : W.Os zW) ⊗ₜ[K] Bk a) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [htmul, map_mul (φ i), hφ_left, hφ_right, htmul2, map_mul ψ, hψ1, hψ2, map_mul]
          have h3 : j.mapOs y (W.germOs (U i) zW hz (r i a)) =
              (geom πW).germOs (j ⁻¹ᵁ U i) y hyz ((j.app (U i)).hom (r i a)) :=
            j.mapOs_germOs (U i) y hyz (r i a)
          rw [h3]
          have h4 : k'ToOsY (Bk a) =
              (geom πW).germOs (j ⁻¹ᵁ U i) y hyz
                (((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U i : (geom πW).Opens) ≤ ⊤)).op).hom
                  ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (Bk a)))) :=
            hk'ToOsY_eq i hz (Bk a)
          rw [h4]
        rw [show φ i (f i) = g i from (φ i).apply_symm_apply (g i)] at h2
        have htm : j.rawMap (tInv i) y * j.rawMap (t i) y = 1 := by
          have hmap : j.rawMap (tInv i) y * j.rawMap (t i) y = j.rawMap (tInv i * t i) y :=
            (congrFun (map_mul j.rawMap (tInv i) (t i)) y).symm
          rw [hmap]
          have hm : (tInv i * t i) zW = 1 := by
            change tInv i zW * t i zW = 1; rw [mul_comm]; exact ht_mul i zW hz
          change j.mapOs y ((tInv i * t i) zW) = 1
          rw [hm, map_one]
        calc sy * j.rawMap (tInv i) y
            = ((geom πW).germOs (j ⁻¹ᵁ U i) y hyz (g i) * j.rawMap (t i) y) * j.rawMap (tInv i) y := by
                rw [hg i y hyz]
          _ = (geom πW).germOs (j ⁻¹ᵁ U i) y hyz (g i) * (j.rawMap (t i) y * j.rawMap (tInv i) y) := by
                ring
          _ = (geom πW).germOs (j ⁻¹ᵁ U i) y hyz (g i) := by rw [mul_comm (j.rawMap (t i) y), htm, mul_one]
          _ = ψ (∑ a ∈ F, W.germOs (U i) zW hz (r i a) ⊗ₜ[K] Bk a) := h2
      let x₁ : W.Os zW ⊗[K] k := ∑ a ∈ F, W.germOs (U i₁) zW hz₁ (r i₁ a) ⊗ₜ[K] Bk a
      let x₂ : W.Os zW ⊗[K] k := ∑ a ∈ F, W.germOs (U i₂) zW hz₂ (r i₂ a) ⊗ₜ[K] Bk a
      have hψ_eq : ψ (x₁ * (tInv i₂ zW ⊗ₜ[K] (1 : k))) = ψ (x₂ * (tInv i₁ zW ⊗ₜ[K] (1 : k))) := by
        dsimp only [x₁, x₂]
        rw [map_mul, map_mul, hψ1, hψ1, ← h_eval_f i₁ hz₁, ← h_eval_f i₂ hz₂]
        calc (sy * j.rawMap (tInv i₁) y) * j.mapOs y (tInv i₂ zW)
            = sy * (j.rawMap (tInv i₁) y * j.mapOs y (tInv i₂ zW)) := mul_assoc _ _ _
          _ = sy * (j.mapOs y (tInv i₂ zW) * j.rawMap (tInv i₁) y) :=
                congrArg (sy * ·) (mul_comm _ _)
          _ = (sy * j.mapOs y (tInv i₂ zW)) * j.rawMap (tInv i₁) y := (mul_assoc _ _ _).symm
          _ = (sy * j.rawMap (tInv i₂) y) * j.mapOs y (tInv i₁ zW) := rfl
      have hprod_eq : x₁ * (tInv i₂ zW ⊗ₜ[K] (1 : k)) = x₂ * (tInv i₁ zW ⊗ₜ[K] (1 : k)) :=
        hψ_inj hψ_eq
      have hcoord := congrArg (fun z => (TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord c)) z)) hprod_eq
      have hcalc : ∀ (i : ι) (hz : zW ∈ U i) (w : W.Os zW),
          (TensorProduct.rid K (W.Os zW)) ((LinearMap.lTensor (W.Os zW) (Bk.coord c))
            ((∑ a ∈ F, W.germOs (U i) zW hz (r i a) ⊗ₜ[K] Bk a) * (w ⊗ₜ[K] (1 : k)))) =
            W.germOs (U i) zW hz (r i c) * w := by
        intro i hz w
        have hmul_sum : (∑ a ∈ F, W.germOs (U i) zW hz (r i a) ⊗ₜ[K] Bk a) * (w ⊗ₜ[K] (1 : k)) =
            ∑ a ∈ F, (W.germOs (U i) zW hz (r i a) * w) ⊗ₜ[K] Bk a := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hmul_sum, map_sum, map_sum, Finset.sum_eq_single c]
        · rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
        · intro a _ hac
          rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne hac.symm, zero_smul]
        · intro hcF
          have hrc0 : r i c = 0 := by
            dsimp only [r]
            rw [hF₀ i, map_sum, map_sum, Finset.sum_eq_zero]
            intro a ha
            rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
              Module.Basis.repr_self]
            have hac : c ≠ a := fun e => hcF (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, e.symm ▸ ha⟩)
            simp [hac.symm]
          rw [hrc0, map_zero, zero_mul, TensorProduct.zero_tmul, map_zero, map_zero]
      have h1 := hcalc i₁ hz₁ (tInv i₂ zW)
      have h2 := hcalc i₂ hz₂ (tInv i₁ zW)
      dsimp only [x₁, x₂] at hcoord
      rw [h1, h2] at hcoord
      have hmul_eq := congrArg (· * (t i₁ zW * t i₂ zW)) hcoord
      have hL : W.germOs (U i₁) zW hz₁ (r i₁ c) * tInv i₂ zW * (t i₁ zW * t i₂ zW) =
          W.germOs (U i₁) zW hz₁ (r i₁ c) * t i₁ zW := by
        calc _ = W.germOs (U i₁) zW hz₁ (r i₁ c) * t i₁ zW * (t i₂ zW * tInv i₂ zW) := by ring
          _ = W.germOs (U i₁) zW hz₁ (r i₁ c) * t i₁ zW := by rw [ht_mul i₂ zW hz₂, mul_one]
      have hR : W.germOs (U i₂) zW hz₂ (r i₂ c) * tInv i₁ zW * (t i₁ zW * t i₂ zW) =
          W.germOs (U i₂) zW hz₂ (r i₂ c) * t i₂ zW := by
        calc _ = W.germOs (U i₂) zW hz₂ (r i₂ c) * t i₂ zW * (t i₁ zW * tInv i₁ zW) := by ring
          _ = W.germOs (U i₂) zW hz₂ (r i₂ c) * t i₂ zW := by rw [ht_mul i₁ zW hz₁, mul_one]
      rw [hL, hR] at hmul_eq
      exact hmul_eq
    let raw_c : ιk → W.Raw := fun c x =>
      if hx : ∃ i : ι, x ∈ U i then
        let i := Classical.choose hx
        W.germOs (U i) x (Classical.choose_spec hx) (r i c) * t i x
      else 0
    have hraw_eq : ∀ (c : ιk) (i : ι) {x : W} (hx : x ∈ U i),
        raw_c c x = W.germOs (U i) x hx (r i c) * t i x := by
      intro c i x hx
      dsimp only [raw_c]
      simp only [hU_cov x, ↓reduceDIte]
      exact hcompat c (Classical.choose (hU_cov x)) i x (Classical.choose_spec (hU_cov x)) hx
    have hraw_reg : ∀ c : ιk, L.Reg (raw_c c) := by
      intro c x
      obtain ⟨i, hxi⟩ := hU_cov x
      have hframe : L.RegAt x (t i) := ht_reg i hxi
      have hWreg : W.𝒪.RegAt x (W.rawOf (U i) (r i c)) := W.regAt_𝒪.mpr (W.regOn_rawOf (U i) (r i c) x hxi)
      have hreg_mul : L.RegAt x (W.rawOf (U i) (r i c) * t i) := hframe.left_mul hWreg
      refine hreg_mul.congr ?_
      filter_upwards [(U i).isOpen.mem_nhds hxi] with y hy
      rw [show (W.rawOf (U i) (r i c) * t i) y = W.rawOf (U i) (r i c) y * t i y from rfl,
        W.rawOf_apply, hraw_eq c i hy]
    let a_sec : ιk → S πW L.toMod := fun c => L.sectionOfReg (raw_c c) (hraw_reg c)
    let sumS : S q (j.lineMap L).toMod := ∑ c ∈ F, Bk c • pullGeomSection (a_sec c)
    have hs_eq : s = sumS := by
      apply Sheets.Hom.ext
      funext y u
      cases u
      obtain ⟨i, hyi⟩ := hU_cov (j y)
      have hRHS : sumS.app y () =
          (geom πW).germOs (j ⁻¹ᵁ U i) y hyi (φ i (f i)) * j.rawMap (t i) y := by
        have hsum_eval : sumS.app y () =
            ∑ c ∈ F, q.spCoord (Bk c) y * j.rawMap (raw_c c) y := by
          have h1 : ∀ (a : S πW L.toMod),
              (pullGeomSection a).app y () = j.rawMap (fun z => a.app z ()) y := fun a =>
            (j.lineMap L).sectionOfReg_apply _ _ y ()
          have hsum_app : ∀ (s' : Finset ιk) (h : ιk → S q (j.lineMap L).toMod),
              (∑ c ∈ s', h c).app y () = ∑ c ∈ s', (h c).app y () := fun s' h => by
            induction s' using Finset.induction_on with
            | empty => rfl
            | @insert c s' hc ih =>
              rw [Finset.sum_insert hc, Finset.sum_insert hc]
              change (h c).app y () + (∑ b ∈ s', h b).app y () = _
              rw [ih]
          rw [show sumS.app y () = (∑ c ∈ F, Bk c • pullGeomSection (a_sec c)).app y () from rfl]
          rw [hsum_app]
          apply Finset.sum_congr rfl
          intro c _
          have hsmul : (Bk c • pullGeomSection (a_sec c)).app y () =
              q.spCoord (Bk c) y • (pullGeomSection (a_sec c)).app y () := rfl
          rw [hsmul, h1]
          rfl
        rw [hsum_eval]
        have hgerm_eq : (geom πW).germOs (j ⁻¹ᵁ U i) y hyi (φ i (f i)) =
            ∑ c ∈ F, q.spCoord (Bk c) y * j.mapOs y (W.germOs (U i) (j y) hyi (r i c)) := by
          have hyi' : y ∈ j ⁻¹ᵁ U i := hyi
          rw [hf_eq i, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro c _
          have htmul : r i c ⊗ₜ[K] Bk c = (r i c ⊗ₜ[K] (1 : k)) * (1 ⊗ₜ[K] Bk c) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [htmul, map_mul, hφ_left, hφ_right, map_mul]
          have h1 : j.mapOs y (W.germOs (U i) (j y) hyi (r i c)) =
              (geom πW).germOs (j ⁻¹ᵁ U i) y hyi' ((j.app (U i)).hom (r i c)) :=
            j.mapOs_germOs (U i) y hyi' (r i c)
          have hy_eq : (geom πW).germOs (j ⁻¹ᵁ U i) y hyi ((j.app (U i)).hom (r i c)) =
              (geom πW).germOs (j ⁻¹ᵁ U i) y hyi' ((j.app (U i)).hom (r i c)) := rfl
          rw [h1, ← hy_eq, mul_comm]
          have h2 : (geom πW).germOs (j ⁻¹ᵁ U i) y hyi'
              (((geom πW).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ U i : (geom πW).Opens) ≤ ⊤)).op).hom
                ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (Bk c)))) =
              q.spCoord (Bk c) y := by
            rw [(geom πW).germOs_res (homOfLE le_top) y hyi']
            have h3 : (geom πW).germOs ⊤ y trivial
                ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (Bk c))) =
                q.mapOs y ((Sp k).germOs ⊤ (q y) trivial
                  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (Bk c))) :=
              (q.mapOs_germOs ⊤ y trivial _).symm
            rw [h3, sp_germOs_top_ΓSpecIso_inv k (q y) (Bk c)]
            change q.rawMap (Sp.raw (Bk c)) y = q.spCoord (Bk c) y
            rfl
          rw [h2]
        rw [hgerm_eq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, hraw_eq c i hyi, map_mul, mul_assoc]
      rw [hRHS, show φ i (f i) = g i from (φ i).apply_symm_apply (g i)]
      exact (hg i y hyi).symm
    rw [hs_eq]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    have ha_exp : a_sec c = ∑ m : Fin d, (b.repr (a_sec c) m) • b m := (b.sum_repr (a_sec c)).symm
    rw [ha_exp, hpull_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [show pullGeomSection ((b.repr (a_sec c) m) • b m) =
      (algebraMap K k (b.repr (a_sec c) m)) • pullGeomSection (b m) from hpull_smul _ _]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hle : Module.finrank k (S q (j.lineMap L).toMod) ≤ Fintype.card (Fin d) := by
    have h1 := finrank_span_le_card (R := k) (Set.range (pullGeomSection ∘ b))
    rw [hspan, finrank_top] at h1
    refine le_trans h1 ?_
    have h2 : (Set.range (pullGeomSection ∘ b)).toFinset.card ≤ (Finset.univ : Finset (Fin d)).card := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    simpa using h2
  have heqv : ∀ {F : Type} [Field F] (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (ρ : Y ⟶ Sp F)
      [IsProper ρ] (M : Y.Line),
      OAI.NumberTheory.Vojta.Geometry.Numerical.S ρ M.toMod ≃ₗ[F]
        OAI.NumberTheory.Vojta.Geometry.Volume.sections ρ M := fun {F} _ Y _ ρ _ M => by
    let _ := ρ.spFn.toAlgebra
    refine
      { toFun := fun s =>
          let s1 : M.toMod.Sections := s
          let s_raw : Y.Raw := fun x => s1.app x ()
          ⟨Y.atGen s_raw, s_raw, M.reg_sections s1, rfl⟩
        map_add' := fun s t => Subtype.ext (map_add Y.atGen _ _)
        map_smul' := fun c s => Subtype.ext (by
          let s1 : M.toMod.Sections := s
          let s_raw : Y.Raw := fun x => s1.app x ()
          let cs_raw : Y.Raw := fun x => (ρ.spSections c • s1).app x ()
          change Y.atGen cs_raw = c • Y.atGen s_raw
          have hpt : cs_raw = ρ.spCoord c * s_raw := by
            funext x
            change (ρ.spSections c).app x () • s1.app x () = ρ.spCoord c x • s1.app x ()
            exact congrArg (fun u : Y.Os x => u • s1.app x ()) (ρ.spSections_apply c x ())
          rw [hpt, map_mul, ← Scheme.Hom.spFn_apply]
          rfl)
        invFun := fun a =>
          let hex : ∃ s : Y.Raw, M.Reg s ∧ Y.atGen s = a.1 := a.2
          M.sectionOfReg (Classical.choose hex) (Classical.choose_spec hex).1
        left_inv := fun s => by
          let s1 : M.toMod.Sections := s
          let s_raw : Y.Raw := fun x => s1.app x ()
          have hex : ∃ t : Y.Raw, M.Reg t ∧ Y.atGen t = Y.atGen s_raw :=
            ⟨s_raw, M.reg_sections s1, rfl⟩
          have hspec := Classical.choose_spec hex
          change M.sectionOfReg (Classical.choose hex) hspec.1 = s1
          have hraw : Classical.choose hex = s_raw := funext fun x => by
            obtain ⟨u, hu⟩ := M.trivialization x
            let v : Y.Raw := fun y => (u⁻¹ : Y.𝒪.Rawˣ).val y
            have hrt : Scheme.RegAt Y x (v * Classical.choose hex) :=
              Y.regAt_𝒪.mp ((hu.self_of_nhds _).mp (hspec.1 x))
            have hrs : Scheme.RegAt Y x (v * s_raw) :=
              Y.regAt_𝒪.mp ((hu.self_of_nhds _).mp (M.reg_sections s1 x))
            have hfn : Y.toFn x (Classical.choose hex x) = Y.toFn x (s_raw x) := by
              have hu_unit : IsUnit (Y.toFn x (v x)) :=
                (LineBundle.isUnit_apply (u⁻¹ : Y.𝒪.Rawˣ) x).map (Y.toFn x)
              have hmul : Y.toFn x (v x) * Y.toFn x (Classical.choose hex x) =
                  Y.toFn x (v x) * Y.toFn x (s_raw x) := by
                rw [← map_mul, ← map_mul]
                have heq : Y.toFn x ((v * Classical.choose hex) x) =
                    Y.toFn x ((v * s_raw) x) := by
                  rw [Scheme.RegAt.toFn hrt, Scheme.RegAt.toFn hrs,
                    map_mul (Scheme.atGen Y), map_mul (Scheme.atGen Y)]
                  exact congrArg (Scheme.atGen Y v * ·) hspec.2
                exact heq
              exact hu_unit.mul_left_cancel hmul
            exact Y.toFn_injective x hfn
          ext x u
          cases u
          change (Classical.choose hex) x = s_raw x
          exact congrFun hraw x
        right_inv := fun a => Subtype.ext (Classical.choose_spec a.2).2 }
  have hle1 : Volume.h0 q (j.lineMap L) ≤ Volume.h0 πW L := by
    let _ := πW.spFn.toAlgebra
    let _ := q.spFn.toAlgebra
    change Module.finrank k (Volume.sections q (j.lineMap L)) ≤
      Module.finrank K (Volume.sections πW L)
    rw [← (heqv (geom πW) q (j.lineMap L)).finrank_eq, ← (heqv W πW L).finrank_eq]
    rw [Fintype.card_fin] at hle
    exact hle
  exact hle1

/-- Descent of bigness from `geom πW` to `W` over `K` via `Volume.big_iff_volume` and `h0_geomProj_le`. -/
theorem big_of_geom_big {K : Type} [Field K] [CharZero K] {W : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral W]
    (πW : W ⟶ Sp K) [IsProjective πW] [GeometricallyIntegral πW] (L : W.Line)
    (hbig_k : Big ((geomProj πW).lineMap L)) : Big L := by
  have := IsProjective.isProper πW
  have : LocallyOfFiniteType πW := inferInstance
  have sq : IsPullback (geomProj πW) (geomπ πW) πW (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ πW) := IsProjective.of_isPullback sq inferInstance
  have : GeometricallyIntegral (geomπ πW) := MorphismProperty.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ πW)
  have hdim_eq : Volume.dim (geom πW) = Volume.dim W := by
    have h1 := Volume.coe_dim πW
    have h2 := Volume.coe_dim (geomπ πW)
    have h3 := DML.Extension.dimension πW (geomBase K) (geomProj πW) (geomπ πW) sq
    have h4 : topologicalKrullDim (geom πW) = topologicalKrullDim W := h3
    rw [h4] at h2
    exact_mod_cast h2.trans h1.symm
  obtain ⟨C, hC⟩ := (Volume.big_iff_volume (geomπ πW) ((geomProj πW).lineMap L)).mp hbig_k
  rw [Volume.big_iff_volume πW L]
  refine ⟨C, ?_⟩
  rw [hdim_eq] at hC
  exact hC.mono fun n hn => by
    have hn' : n ^ Volume.dim W ≤ C * Volume.h0 (geomπ πW) ((geomProj πW).lineMap (L ^ n)) := by
      rwa [← map_pow] at hn
    exact le_trans hn' (Nat.mul_le_mul_left C (h0_geomProj_le πW (L ^ n)))

end Helpers

/-! ### Part 1: Surface bigness and exponential height expansion (`eq:expand`) -/

section Part1Expand

set_option maxHeartbeats 1200000 in
/-- On a smooth projective integral surface `S` over an algebraically closed field `k` of
characteristic zero, if `fs : S ⟶ S` is a finite dominant endomorphism over `k`, `H` is ample,
`0 < q₀`, and `2 * p₀ * q₀ * (fs^* H · H) < q₀^2 * (fs^* H)^2`, then `(fs^* H)^q₀ / H^p₀` is big. -/
theorem big_target_sub_theta_source {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (fs : S ⟶ S) [IsFinite fs] [IsDominant fs] (_hfs : fs ≫ πS = πS)
    {H : S.Line} (hH : H.IsAmple)
    {p₀ q₀ : ℕ} (hq₀ : 0 < q₀)
    (hgap : 2 * (p₀ : ℤ) * q₀ * intersection πS dimS (fs.lineMap H) H <
      (q₀ : ℤ) ^ 2 * intersection πS dimS (fs.lineMap H) (fs.lineMap H)) :
    Big ((fs.lineMap H) ^ q₀ / H ^ p₀) := by
  have := IsProjective.isProper πS
  obtain ⟨m, hm, hmv⟩ := hH.exists_isVeryAmple πS
  have hm_z : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hm_sq_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by nlinarith
  have hgap_m : 2 * (p₀ : ℤ) * q₀ * intersection πS dimS (fs.lineMap (H ^ m)) (H ^ m) <
      (q₀ : ℤ) ^ 2 * intersection πS dimS (fs.lineMap (H ^ m)) (fs.lineMap (H ^ m)) := by
    have hpow1 : ∀ L : S.Line, intersection πS dimS (L ^ (m : ℤ)) (H ^ (m : ℤ)) =
        (m : ℤ) ^ 2 * intersection πS dimS L H := fun L => by
      rw [intersection_comm πS dimS (L ^ (m : ℤ)) (H ^ (m : ℤ)), intersection_zpow,
        intersection_comm πS dimS (H ^ (m : ℤ)) L, intersection_zpow]
      ring
    have hpow2 : intersection πS dimS ((fs.lineMap H) ^ (m : ℤ)) ((fs.lineMap H) ^ (m : ℤ)) =
        (m : ℤ) ^ 2 * intersection πS dimS (fs.lineMap H) (fs.lineMap H) := by
      rw [intersection_comm πS dimS ((fs.lineMap H) ^ (m : ℤ)) ((fs.lineMap H) ^ (m : ℤ)),
        intersection_zpow,
        intersection_comm πS dimS ((fs.lineMap H) ^ (m : ℤ)) (fs.lineMap H),
        intersection_zpow]
      ring
    have hAB_m : intersection πS dimS (fs.lineMap (H ^ m)) (H ^ m) =
        (m : ℤ) ^ 2 * intersection πS dimS (fs.lineMap H) H := by
      rw [map_pow, ← zpow_natCast (fs.lineMap H) m, ← zpow_natCast H m]
      exact hpow1 (fs.lineMap H)
    have hAA_m : intersection πS dimS (fs.lineMap (H ^ m)) (fs.lineMap (H ^ m)) =
        (m : ℤ) ^ 2 * intersection πS dimS (fs.lineMap H) (fs.lineMap H) := by
      rw [map_pow, ← zpow_natCast (fs.lineMap H) m]
      exact hpow2
    rw [hAB_m, hAA_m]
    have hmul := mul_lt_mul_of_pos_right hgap hm_sq_pos
    nlinarith
  have hbig_m : Big (((fs.lineMap H) ^ q₀ / H ^ p₀) ^ m) := by
    have heq : ((fs.lineMap H) ^ q₀ / H ^ p₀) ^ m =
        (fs.lineMap (H ^ m)) ^ q₀ / (H ^ m) ^ p₀ := by
      have h1 : (fs.lineMap H) ^ (m * q₀) = (fs.lineMap (H ^ m)) ^ q₀ := by
        rw [pow_mul, map_pow]
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm q₀ m, mul_comm p₀ m, h1, pow_mul]
    rw [heq]
    exact big_of_intersection_gap πS dimS (A := fs.lineMap (H ^ m)) (B := H ^ m)
      ((hH.pow hm).pull_affine fs) hmv.globallyGenerated hq₀ hgap_m
  exact hbig_m.of_pow hm

set_option maxHeartbeats 1200000 in
/-- **Part 1 of `lem:expand` (`eq:expand`)**:
If the first dynamical degree `λ` of `(f, H)` on the geometric surface `geom π` satisfies
`λ < δ = coverDegree f` with `1 < δ`, then there exist `s ≥ 1`, rational `θ = p₀ / q₀ > 1`,
a proper closed subset `Z ⊊ X`, and `C ≥ 0` such that for all geometric points `x : X.pt k`
over `k = AlgebraicClosure K` with `x.support ∉ Z`,
`θ · g.cost u x i ≤ g.cost u ((morphismIterate f s).pt x) i + C * g.w i` eventually in `g.large`. -/
theorem height_expansion_off_closed
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (_hδ : 1 < coverDegree f)
    {H : X.Line} (hH : H.IsAmple)
    {nH : ℕ} {u : Fin nH → X.Raw} (hu : H.Generates u)
    {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) (geom_dim_eq π dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ))
    (g : Geometric K (AlgebraicClosure K) (AlgebraicClosure ℚ)) :
    ∃ (s p₀ q₀ : ℕ), 0 < s ∧ 0 < q₀ ∧ q₀ < p₀ ∧
      ∃ (Z : Set X), IsClosed Z ∧ Z ≠ Set.univ ∧
        ∃ (C : ℝ), 0 ≤ C ∧
          ∀ x : X.pt (AlgebraicClosure K),
            x.hom ≫ π = geomBase K →
            x.support ∉ Z →
            ∀ᶠ i in g.large,
              ((p₀ : ℝ) / q₀) * g.cost u x i ≤
                g.cost u ((morphismIterate f s).pt x) i + C * g.w i := by
  classical
  have := IsProjective.isProper π
  have : IsFinite f := DML.projective_finite π dim.le f hf
  let k := AlgebraicClosure K
  let j : geom π ⟶ X := geomProj π
  let πS : geom π ⟶ Sp k := geomπ π
  let F : geom π ⟶ geom π := geomSelfMap π f hf
  let H_S : (geom π).Line := j.lineMap H
  have sq : IsPullback j πS π (geomBase K) := .of_hasPullback ..
  have : IsProjective πS := IsProjective.of_isPullback sq inferInstance
  have : Smooth πS := MorphismProperty.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K k))
  have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton πS
  have : IsFinite F := geomSelfMap_finite π f hf
  have : AlgebraicGeometry.Surjective f :=
    surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective F :=
    MorphismProperty.of_isPullback (DML.Extension.square π f hf (geomBase K)) inferInstance
  have : IsDominant F := ⟨(inferInstance : AlgebraicGeometry.Surjective F).surj.denseRange⟩
  have hF_j : F ≫ j = j ≫ f := geomSelfMap_comp_proj π f hf
  have hF_π : F ≫ πS = πS := geomSelfMap_over π f hf
  have hF_cd : coverDegree F = coverDegree f := by
    have hdom : IsDominant (geomSelfMap π f hf) := ‹IsDominant F›
    exact @geomSelfMap_coverDegree K _ X _ π _ _ _ dim f _ _ hf hdom
  have dimS : topologicalKrullDim (geom π) = 2 := geom_dim_eq π dim
  have hH_S : H_S.IsAmple := hH.pull_affine j
  have hHS_pos : 0 < intersection πS dimS H_S H_S := ample_intersection_pos πS dimS hH_S
  have hHS_nn : (0 : ℝ) ≤ (intersection πS dimS H_S H_S : ℝ) := by exact_mod_cast hHS_pos.le
  have hd_pos : ∀ n : ℕ, 0 < (iterateDegree πS dimS F H_S n : ℝ) := fun n => by
    have := iterate_dominant F n
    have := finite_morphism_iterate F n
    have h1 := one_le_iterateDegree πS dimS F hF_π hH_S n
    exact_mod_cast (show 0 < iterateDegree πS dimS F H_S n by omega)
  -- Choose `s ≥ 1` with `2 * d_s < δ^s * H_S^2`.
  have htarget_tendsto :
      Tendsto (fun s : ℕ => (((coverDegree f : ℝ) ^ s *
        (intersection πS dimS H_S H_S : ℝ)) / 2) ^ ((1 : ℝ) / (s : ℝ)))
        atTop (𝓝 (coverDegree f : ℝ)) := by
    have hδ_nn : (0 : ℝ) ≤ (coverDegree f : ℝ) := Nat.cast_nonneg _
    have hpow_inv : Tendsto (fun s : ℕ => (s : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun s : ℕ => (intersection πS dimS H_S H_S : ℝ) ^ (s : ℝ)⁻¹) atTop (𝓝 1) := by
      have hc := (Real.continuousAt_const_rpow (a := (intersection πS dimS H_S H_S : ℝ)) (b := 0)
        (Int.cast_ne_zero.mpr hHS_pos.ne')).tendsto.comp hpow_inv
      simpa only [Real.rpow_zero, Function.comp_def] using hc
    have h2 : Tendsto (fun s : ℕ => (2 : ℝ) ^ (s : ℝ)⁻¹) atTop (𝓝 1) := by
      have hc := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := 0)
        (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hpow_inv
      simpa only [Real.rpow_zero, Function.comp_def] using hc
    have h3 : Tendsto (fun s : ℕ => ((coverDegree f : ℝ) ^ s) ^ (s : ℝ)⁻¹)
        atTop (𝓝 (coverDegree f : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_nn, mul_inv_cancel₀ hs_ne, Real.rpow_one]
    have hprod := (h3.mul h1).div h2 (by norm_num)
    rw [mul_one, div_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    rw [one_div, Pi.div_apply, Real.div_rpow (mul_nonneg (pow_nonneg hδ_nn s) hHS_nn)
      (by norm_num : (0 : ℝ) ≤ 2), Real.mul_rpow (pow_nonneg hδ_nn s) hHS_nn]
  have hlt_ev : ∀ᶠ s : ℕ in atTop,
      (iterateDegree πS dimS F H_S s : ℝ) ^ ((1 : ℝ) / (s : ℝ)) <
        (((coverDegree f : ℝ) ^ s * (intersection πS dimS H_S H_S : ℝ)) / 2) ^ ((1 : ℝ) / (s : ℝ)) :=
    hlam.eventually_lt htarget_tendsto hlt
  obtain ⟨s, hs_ge, hs_lt⟩ := ((eventually_ge_atTop 1).and hlt_ev).exists
  have hs_pos : 0 < s := by omega
  have hs_rpow : 2 * (iterateDegree πS dimS F H_S s : ℝ) <
      (coverDegree f : ℝ) ^ s * (intersection πS dimS H_S H_S : ℝ) := by
    have h1 : (iterateDegree πS dimS F H_S s : ℝ) <
        ((coverDegree f : ℝ) ^ s * (intersection πS dimS H_S H_S : ℝ)) / 2 := by
      have hexp : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hd_nn : (0 : ℝ) ≤ (iterateDegree πS dimS F H_S s : ℝ) := le_of_lt (hd_pos s)
      have ht_nn : (0 : ℝ) ≤ ((coverDegree f : ℝ) ^ s *
          (intersection πS dimS H_S H_S : ℝ)) / 2 :=
        div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) s) hHS_nn) (by norm_num)
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hd_nn _) hs_lt hexp
      rw [← Real.rpow_mul hd_nn, one_div_mul_cancel hexp.ne', Real.rpow_one,
        ← Real.rpow_mul ht_nn, one_div_mul_cancel hexp.ne', Real.rpow_one] at hpow
      exact hpow
    linarith
  have hgap_s : 2 * iterateDegree πS dimS F H_S s <
      (coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S := by
    exact_mod_cast hs_rpow
  -- Choose `q₀ := (2 * d_s).toNat + 1`, `p₀ := q₀ + 1`, so `2 * p₀ * q₀ * d_s < q₀^2 * δ^s * H_S^2`.
  let ds : ℤ := iterateDegree πS dimS F H_S s
  let q₀ : ℕ := (2 * ds).toNat + 1
  let p₀ : ℕ := q₀ + 1
  have hds_nn : 0 ≤ ds := by
    have := hd_pos s
    exact_mod_cast (le_of_lt this)
  have hq₀_pos : 0 < q₀ := Nat.succ_pos _
  have hq₀_gt : 2 * ds < (q₀ : ℤ) := by
    dsimp only [q₀]
    omega
  have hqp_lt : q₀ < p₀ := Nat.lt_succ_self q₀
  have hdiff_pos : 0 < (coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S - 2 * ds := by
    linarith [hgap_s]
  have hq₀_gap : 2 * (p₀ : ℤ) * q₀ * ds <
      (q₀ : ℤ) ^ 2 * ((coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S) := by
    have hq_ge1 : (1 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀_pos
    have hstep : (q₀ : ℤ) * ((coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S - 2 * ds) >
        2 * ds := by
      have h1 : (q₀ : ℤ) * ((coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S - 2 * ds) ≥
          (q₀ : ℤ) * 1 :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    have hident : (q₀ : ℤ) ^ 2 * ((coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S) -
        2 * (p₀ : ℤ) * q₀ * ds =
        (q₀ : ℤ) * ((q₀ : ℤ) * ((coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S - 2 * ds) -
          2 * ds) := by
      dsimp only [p₀]; push_cast; ring
    nlinarith
  -- Work directly on `S = geom π` with `fs = morphismIterate F s`.
  let fsX : X ⟶ X := morphismIterate f s
  let fs : geom π ⟶ geom π := morphismIterate F s
  have : IsFinite fs := finite_morphism_iterate F s
  have : IsDominant fs := dominant_morphism_iterate F s
  have hfs_π : fs ≫ πS = πS := iterate_over F πS hF_π s
  have hfs_cd : coverDegree fs = (coverDegree f) ^ s := by
    rw [coverDegree_morphism_iterate F s, hF_cd]
  have hfs_j : fs ≫ j = j ≫ fsX := by
    clear hfs_cd hfs_π
    dsimp only [fs, fsX]
    have hiter : ∀ t : ℕ, morphismIterate F t ≫ j = j ≫ morphismIterate f t := fun t => by
      induction t with
      | zero => simp [DML.morphismIterate]
      | succ t iht =>
        let _ : IsFinite (morphismIterate F t) := finite_morphism_iterate F t
        rw [morphismIterate_succ, morphismIterate_succ, Category.assoc, iht, ← Category.assoc,
          hF_j, Category.assoc]
    exact hiter s
  have hAB : intersection πS dimS (fs.lineMap H_S) H_S = ds := rfl
  have hAA : intersection πS dimS (fs.lineMap H_S) (fs.lineMap H_S) =
      (coverDegree f : ℤ) ^ s * intersection πS dimS H_S H_S := by
    rw [intersection_pull_self πS dimS fs hfs_π H_S, hfs_cd]
    push_cast; ring
  have hgap_S : 2 * (p₀ : ℤ) * q₀ * intersection πS dimS (fs.lineMap H_S) H_S <
      (q₀ : ℤ) ^ 2 * intersection πS dimS (fs.lineMap H_S) (fs.lineMap H_S) := by
    rw [hAB, hAA]; exact hq₀_gap
  have hbig_S : Big ((fs.lineMap H_S) ^ q₀ / H_S ^ p₀) :=
    big_target_sub_theta_source πS dimS fs hfs_π hH_S (p₀ := p₀) (q₀ := q₀) hq₀_pos hgap_S
  have hline_eq : fs.lineMap H_S = j.lineMap (fsX.lineMap H) := by
    change (fs.lineMap.comp j.lineMap) H = (j.lineMap.comp fsX.lineMap) H
    rw [← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, hfs_j]
  have hbig_S' : Big (j.lineMap ((fsX.lineMap H) ^ q₀ / H ^ p₀)) := by
    rwa [map_div, map_pow, map_pow, ← hline_eq]
  have hbig_X : Big ((fsX.lineMap H) ^ q₀ / H ^ p₀) :=
    big_of_geom_big π ((fsX.lineMap H) ^ q₀ / H ^ p₀) hbig_S'
  have : IsDominant fsX := dominant_morphism_iterate f s
  have hfsX_π : fsX ≫ π = π := iterate_over f π hf s
  obtain ⟨Z, hZ_cl, hZ_ne, C, hC_nn, hX_cost⟩ :=
    @cost_le_of_big_off_closed K (AlgebraicClosure K) (AlgebraicClosure ℚ) _ _ _ _ _ _
      g X _ π _ (fsX.lineMap H) H nH nH (fsX.rawMap ∘ u) u
      (hu.pull fsX) hu p₀ q₀ hbig_X
  refine ⟨s, p₀, q₀, hs_pos, hq₀_pos, hqp_lt, Z, hZ_cl, hZ_ne, C / (q₀ : ℝ),
    div_nonneg hC_nn (Nat.cast_nonneg q₀), fun x hx_π hxZ => ?_⟩
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
  filter_upwards [hX_cost x hx_π hxZ] with i hi
  have hcost_fs : g.cost (fsX.rawMap ∘ u) x i = g.cost u (fsX.pt x) i := by
    unfold cost
    congr 1
    funext a
    change g.e i (x.eval (fsX.rawMap (u a))) = g.e i ((fsX.pt x).eval (u a))
    rw [← Scheme.pt.eval_pt fsX x (u a)]
  rw [hcost_fs] at hi
  have hC_eq : C * g.w i = (C / (q₀ : ℝ) * g.w i) * (q₀ : ℝ) := by
    field_simp [hq₀_rpos.ne']
  rw [div_mul_eq_mul_div, div_le_iff₀ hq₀_rpos, add_mul, ← hC_eq,
    mul_comm (g.cost u ((morphismIterate f s).pt x) i) (q₀ : ℝ)]
  exact hi

end Part1Expand

end DML.HeightGrowth
