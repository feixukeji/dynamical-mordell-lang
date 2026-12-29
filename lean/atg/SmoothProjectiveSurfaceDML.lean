import MinimalSurfaceReduction

/-!
# Theorem 1.4 (`SmoothProjectiveSurfaceDML`) and Corollary `cor:pcfall`

Assembles **Theorem 1.4** (`th:surface` in `main.tex`) and **Corollary `cor:pcfall`**
for smooth projective geometrically integral surfaces over an arbitrary field `K` of
characteristic zero:

1. **Automatic integrality and base-change properties** (`smooth_projective_surface_geom_props`):
   from `[GeometricallyIntegral π]`, `[IsProjective π]`, `[Smooth π]` over any characteristic-zero
   field `K`, both `X` and `geom π` are integral, projective, smooth, geometrically integral, and
   of Krull dimension `2`.
2. **Unconditional subcases** (no `CastelnuovoContractibility`, no `EnriquesManinClassification`,
   no `MinimalSurfaceExpandingDML`):
   - isomorphism invariance (`fieldDML_of_iso`, `isPCF_of_iso`),
   - polarized endomorphism properties (`polarized_surface_properties`),
   - non-surjective endomorphisms (`smooth_projective_surface_nonsurjective_fieldDML`),
   - automorphisms and degree-`≤ 1` finite dominant endomorphisms
     (`smooth_projective_surface_degree_le_one_fieldDML`, `smooth_projective_surface_isIso_fieldDML`,
     `smooth_projective_surface_polarized_degree_le_one_fieldDML`),
   - pseudo-effective canonical class (`smooth_projective_surface_qEff_canonical_fieldDML`),
   - PCF polarized endomorphisms (Theorem 1.6, `smooth_projective_surface_polarized_pcf_fieldDML`),
   - PCF endomorphisms of `ℙ²` (`plane_pcf_fieldDML`, `minimal_plane_pcf_fieldDML`),
   - single-step Castelnuovo contraction descent preserving PCF (`castelnuovo_descent_pcf`).
3. **Minimal-surface reduction and Theorem 1.4 (`th:surface`)**:
   - `minimal_surface_geom_fieldDML`, `minimal_surface_geom_schemeDML`,
   - `smooth_projective_surface_surjective_fieldDML`, `smooth_projective_surface_surjective_schemeDML`,
   - `smooth_projective_surface_polarized_fieldDML`, `smooth_projective_surface_polarized_schemeDML`,
   - `smooth_projective_surface_fieldDML`, `smooth_projective_surface_schemeDML`,
     `smooth_projective_surface_dml` (general form without surjectivity).
4. **Corollary `cor:pcfall`** (all smooth projective surfaces, PCF, no polarization required):
   - `pcf_all_surfaces_cor`, `pcf_all_surfaces_surjective_cor`,
     `pcf_all_surfaces_minimal_plane_cor`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace DML.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Extension DML.Numeric DML.HodgeIndex DML.PCF DML.ProjectivePlane

/-! ## Part 1: Castelnuovo contractibility and geometric base-change properties -/

/-- Castelnuovo contractibility: every `(-1)`-curve on a smooth projective surface over an
algebraically closed field of characteristic zero admits a Castelnuovo contraction to a smooth
projective surface. -/
def CastelnuovoContractibility : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (x : X), IsMinusOneCurve π dim x → Nonempty (CastelnuovoContraction π dim x)

section SurfaceGeomProps

/-- From `[GeometricallyIntegral π]` over a field `Sp K`, `X` is integral and irreducible. -/
theorem smooth_projective_surface_isIntegral {K : Type} [Field K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [GeometricallyIntegral π] :
    AlgebraicGeometry.IsIntegral X :=
  GeometricallyIntegral.isIntegral_of_subsingleton π

/-- Geometric base change of any smooth projective geometrically integral surface over a
characteristic-zero field `K` to `AlgebraicClosure K` is integral, projective, smooth,
geometrically integral, and of Krull dimension `2`. -/
theorem smooth_projective_surface_geom_props {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) :
    AlgebraicGeometry.IsIntegral (geom π) ∧
    IsProjective (geomπ π) ∧ Smooth (geomπ π) ∧ GeometricallyIntegral (geomπ π) ∧
      topologicalKrullDim (geom π) = 2 := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact ⟨GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π),
    surface_geom_properties π dim⟩

end SurfaceGeomProps

/-! ## Part 2: Isomorphism invariance and unconditional subcases -/

section UnconditionalSubcases

/-- `FieldDML` transfers across scheme isomorphisms conjugating endomorphisms. -/
theorem fieldDML_of_iso {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (e : X ≅ Y) (he : e.hom ≫ ρ = π)
    (f : X ⟶ X) (g : Y ⟶ Y) (hf : f ≫ π = π) (hg : g ≫ ρ = ρ)
    (hconj : f ≫ e.hom = e.hom ≫ g) (hDML : FieldDML ρ g hg) :
    FieldDML π f hf := by
  have he_inv : e.inv ≫ π = ρ := by rw [← he, Iso.inv_hom_id_assoc]
  have hconj_inv : e.inv ≫ f = g ≫ e.inv := by
    rw [← cancel_mono e.hom]
    calc (e.inv ≫ f) ≫ e.hom = e.inv ≫ (f ≫ e.hom) := Category.assoc _ _ _
      _ = e.inv ≫ (e.hom ≫ g) := by rw [hconj]
      _ = (e.inv ≫ e.hom) ≫ g := (Category.assoc _ _ _).symm
      _ = g := by rw [Iso.inv_hom_id, Category.id_comp]
      _ = g ≫ (e.inv ≫ e.hom) := by rw [Iso.inv_hom_id, Category.comp_id]
      _ = (g ≫ e.inv) ≫ e.hom := (Category.assoc _ _ _).symm
  intro L _ P z Yset hYset
  let P' : Sp L ⟶ Y := P ≫ e.hom
  have hP' : P' ≫ ρ = P ≫ π := by
    change (P ≫ e.hom) ≫ ρ = P ≫ π
    rw [Category.assoc, he]
  let q : pullback ρ (P' ≫ ρ) ⟶ pullback π (P ≫ π) :=
    pullback.lift (pullback.fst ρ (P' ≫ ρ) ≫ e.inv) (pullback.snd _ _) (by
      rw [Category.assoc (pullback.fst _ _), he_inv, ← Category.assoc, pullback.condition,
        hP', Category.assoc])
  have hiter_inv (m : ℕ) :
      morphismIterate g m ≫ e.inv = e.inv ≫ morphismIterate f m := by
    induction m with
    | zero => change (𝟙 _) ≫ e.inv = e.inv ≫ (𝟙 _); simp only [Category.id_comp, Category.comp_id]
    | succ m ihm =>
      change (morphismIterate g m ≫ g) ≫ e.inv = e.inv ≫ (morphismIterate f m ≫ f)
      calc morphismIterate g m ≫ g ≫ e.inv
          = morphismIterate g m ≫ e.inv ≫ f := by rw [hconj_inv]
        _ = (morphismIterate g m ≫ e.inv) ≫ f := (Category.assoc _ _ _).symm
        _ = e.inv ≫ morphismIterate f m ≫ f := by rw [ihm, Category.assoc]
  have hq_p (n : ℕ) :
      q (Extension.iteratePoint ρ g hg P' n z) = Extension.iteratePoint π f hf P n z := by
    have hq_eq : Extension.iteratePoint ρ g hg P' n ≫ q = Extension.iteratePoint π f hf P n := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        unfold Extension.iteratePoint
        rw [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, hiter_inv n, ← Category.assoc]
        change (P ≫ e.hom) ≫ e.inv ≫ morphismIterate f n = P ≫ morphismIterate f n
        rw [Category.assoc P e.hom (e.inv ≫ morphismIterate f n), ← Category.assoc e.hom e.inv,
          Iso.hom_inv_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd]
        unfold Extension.iteratePoint
        rw [pullback.lift_snd, pullback.lift_snd]
    exact congrArg (fun φ : Sp L ⟶ pullback π (P ≫ π) => φ z) hq_eq
  obtain ⟨p_per, hp_pos, hper⟩ := hDML L P' z ((⇑q) ⁻¹' Yset) (hYset.preimage q.continuous)
  refine ⟨p_per, hp_pos, ?_⟩
  filter_upwards [hper] with n hn
  rwa [Set.mem_preimage, Set.mem_preimage, hq_p (n + p_per), hq_p n] at hn

/-- `IsPCF` transfers across scheme isomorphisms conjugating endomorphisms. -/
theorem isPCF_of_iso {X Y : Scheme.{0}} (e : X ≅ Y)
    (f : X ⟶ X) (g : Y ⟶ Y) (hconj : f ≫ e.hom = e.hom ≫ g) (hpcf : IsPCF f) :
    IsPCF g := by
  have hiter : ∀ (k : ℕ) (y : Y), (⇑g)^[k] y = e.hom ((⇑f)^[k] (e.inv y)) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ihk =>
      intro y
      have h1 : g (e.hom ((⇑f)^[k] (e.inv y))) = e.hom (f ((⇑f)^[k] (e.inv y))) := by
        have h : (f ≫ e.hom) ((⇑f)^[k] (e.inv y)) = (e.hom ≫ g) ((⇑f)^[k] (e.inv y)) := by
          rw [hconj]
        exact h.symm
      rw [Function.iterate_succ_apply', ihk, h1, ← Function.iterate_succ_apply' f]
  intro y hy
  have _ : IsClosedImmersion e.inv := inferInstance
  have hinv_ht : Order.height (e.inv y) = 1 :=
    (Scheme.Hom.height_of_isClosedImmersion e.inv y).trans hy.1
  have hinv_not_et : ¬ f.EtaleAt (e.inv y) := by
    intro het
    have hf_eq : f = e.hom ≫ g ≫ e.inv := by
      calc f = f ≫ 𝟙 X := (Category.comp_id f).symm
        _ = f ≫ (e.hom ≫ e.inv) := by rw [Iso.hom_inv_id]
        _ = (f ≫ e.hom) ≫ e.inv := (Category.assoc _ _ _).symm
        _ = (e.hom ≫ g) ≫ e.inv := by rw [hconj]
        _ = e.hom ≫ g ≫ e.inv := Category.assoc _ _ _
    have hg_et : (g ≫ e.inv).EtaleAt (e.hom (e.inv y)) :=
      Scheme.Hom.EtaleAt.of_open (hf_eq ▸ het)
    have hg_et' : (g ≫ e.inv).EtaleAt y := by
      have heq : e.hom (e.inv y) = y := by
        have h : (e.inv ≫ e.hom) y = (𝟙 Y) y := by rw [e.inv_hom_id]
        exact h
      rwa [heq] at hg_et
    exact hy.2 (Scheme.Hom.EtaleAt.of_comp hg_et' (e.inv.etaleAt (g y)))
  obtain ⟨a, b, hab, hfab⟩ := hpcf (e.inv y) ⟨hinv_ht, hinv_not_et⟩
  exact ⟨a, b, hab, by rw [hiter a y, hiter b y, hfab]⟩

/-- A polarized endomorphism of weight `d ≥ 1` of a smooth projective geometrically integral
surface over any characteristic-zero field `K` is finite, dominant, surjective, and has
`coverDegree f = d ^ 2`. -/
theorem polarized_surface_properties {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    ∃ (hdom : IsDominant f), IsFinite f ∧ AlgebraicGeometry.Surjective f ∧
      (@coverDegree X X _ _ f hdom : ℤ) = (d : ℤ) ^ 2 := by
  have hdom : IsDominant f := DML.PCF.polarized_dominant π dim f hf hH hd hpol
  have hfin : IsFinite f := DML.PCF.polarized_finite π dim f hf hH hd hpol
  have := IsProjective.isProper π
  have : IsFinite f := hfin
  have : IsDominant f := hdom
  have hsurj : AlgebraicGeometry.Surjective f :=
    surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  obtain ⟨_, _, _, _, hdimY⟩ := smooth_projective_surface_geom_props π dim
  let g := Extension.baseMap π f hf (geomBase K)
  have hg : g ≫ geomπ π = geomπ π := Extension.over π f hf (geomBase K)
  have hsq : IsPullback (geomProj π) g f (geomProj π) := Extension.square π f hf (geomBase K)
  have hgfin : IsFinite g := MorphismProperty.of_isPullback hsq hfin
  have hsurj_g : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback hsq hsurj
  have hgdom : IsDominant g := ⟨hsurj_g.surj.denseRange⟩
  have : IsAffineHom (geomProj π) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback π (geomBase K)).flip inferInstance
  let H' : (geom π).Line := (geomProj π).lineMap H
  have hH' : H'.IsAmple := hH.pull_affine (geomProj π)
  have hgpol : (g.lineMap H').Isomorphic (H' ^ (d : ℤ)) :=
    pull_polarization (geomProj π) hsq.w.symm hpol
  have hproj_g := finite_surface_projection_formula (geomπ π) hdimY (geomπ π) hdimY g hg H' H'
  have hstep1 : intersection (geomπ π) hdimY (g.lineMap H') (g.lineMap H') =
      intersection (geomπ π) hdimY (H' ^ (d : ℤ)) (H' ^ (d : ℤ)) := by
    rw [intersection_iso_left (geomπ π) hdimY hgpol (g.lineMap H'), intersection_comm,
      intersection_iso_left (geomπ π) hdimY hgpol (H' ^ (d : ℤ)), intersection_comm]
  have hstep2 : intersection (geomπ π) hdimY (H' ^ (d : ℤ)) (H' ^ (d : ℤ)) =
      (d : ℤ) * (d : ℤ) * intersection (geomπ π) hdimY H' H' := by
    rw [intersection_zpow (geomπ π) hdimY (H' ^ (d : ℤ)) H' (d : ℤ), intersection_comm,
      intersection_zpow (geomπ π) hdimY H' H' (d : ℤ), ← mul_assoc]
  rw [hstep1, hstep2] at hproj_g
  have hpos : (0 : ℤ) < intersection (geomπ π) hdimY H' H' :=
    ample_intersection_pos (geomπ π) hdimY hH'
  have hdeg_g : (@coverDegree (geom π) (geom π) _ _ g hgdom : ℤ) = (d : ℤ) ^ 2 :=
    (mul_right_cancel₀ hpos.ne' hproj_g).symm.trans (sq (d : ℤ)).symm
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have hgflat : Flat g := g.flat_of_smooth_lqf (geomπ π) (geomπ π) (fun _ => by
    rw [(rank_two (geomπ π) hdimY).rdim, (rank_two (geomπ π) hdimY).rdim])
  have hfflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  have hdeg_eq : @coverDegree (geom π) (geom π) _ _ g hgdom = @coverDegree X X _ _ f hdom := by
    rw [← rank_eq_degree g (genericPoint (geom π)),
      Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq, rank_eq_degree]
  exact ⟨hdom, hfin, hsurj, by rw [← hdeg_eq]; exact hdeg_g⟩

/-- **Unconditional subcase (non-surjective)**: every non-surjective endomorphism of a smooth
projective geometrically integral surface over a characteristic-zero field `K` satisfies
`FieldDML`. -/
theorem smooth_projective_surface_nonsurjective_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hns : ¬ Function.Surjective (⇑f)) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact surface_fieldDML_of_not_surjective π dim f hf hns

/-- **Unconditional subcase (degree `≤ 1`)**: every finite dominant endomorphism of a smooth
projective geometrically integral surface over a characteristic-zero field `K` with
`coverDegree f ≤ 1` satisfies `FieldDML`. -/
theorem smooth_projective_surface_degree_le_one_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hdeg : coverDegree f ≤ 1) :
    FieldDML π f hf :=
  surface_fieldDML_of_coverDegree_le_one π f hf hdeg

/-- **Unconditional subcase (isomorphism)**: every automorphism of a smooth projective
geometrically integral surface over a characteristic-zero field `K` satisfies `FieldDML`. -/
theorem smooth_projective_surface_isIso_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (f : X ⟶ X) [IsIso f] (hf : f ≫ π = π) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact surface_fieldDML_of_isIso π f hf

/-- **Unconditional subcase (polarized of weight `d ≤ 1`)**: a polarized endomorphism of
weight `0 < d ≤ 1` of a smooth projective surface satisfies `FieldDML`. -/
theorem smooth_projective_surface_polarized_degree_le_one_fieldDML {K : Type} [Field K]
    [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨hdom, hfin, _, hdeg⟩ := polarized_surface_properties π dim f hf hH hd0 hpol
  have : IsFinite f := hfin
  have : IsDominant f := hdom
  have hle : (@coverDegree X X _ _ f hdom : ℤ) ≤ 1 := by
    rw [hdeg]
    have hd1' : (d : ℤ) ≤ 1 := by exact_mod_cast hd1
    nlinarith
  exact smooth_projective_surface_degree_le_one_fieldDML π f hf (by exact_mod_cast hle)

/-- **Unconditional subcase (pseudo-effective canonical class)**: if `QEff (canonical (geomπ π))`
holds over `AlgebraicClosure K`, every endomorphism `f` of the smooth projective surface `π`
satisfies `FieldDML`. -/
theorem smooth_projective_surface_qEff_canonical_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hqeff : QEff (canonical (geomπ π))) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨_, _, _, _, hdimY⟩ := smooth_projective_surface_geom_props π dim
  exact surface_fieldDML_of_geom π f hf
    (surface_fieldDML_of_qEff_canonical (geomπ π) hdimY hqeff
      (Extension.baseMap π f hf (geomBase K)) (Extension.over π f hf (geomBase K)))

/-- **Unconditional subcase (PCF polarized, Theorem 1.6)**: every PCF polarized endomorphism
of a smooth projective surface over any characteristic-zero field `K` satisfies `FieldDML`. -/
theorem smooth_projective_surface_polarized_pcf_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) (hpcf : IsPCF f) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact DML.PCF.pcf_polarized_surface_fieldDML π dim f hf hH hd hpol hpcf

end UnconditionalSubcases

/-! ## Part 3: Unconditional PCF on `ℙ²` and Castelnuovo PCF descent -/

section PCFPlaneAndDescent

/-- A smooth scheme `X` isomorphic over `Sp K` to `ℙ²_K` has Krull dimension `2`. -/
private theorem plane_iso_dim_two {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (e : X ≅ space K) : topologicalKrullDim X = 2 := by
  have hgen_eq : e.hom (genericPoint X) = genericPoint (space K) := by
    have hcl : closure ({e.hom (genericPoint X)} : Set (space K)) = Set.univ := by
      have himg := (genericPoint_spec X).image e.hom.continuous
      rw [Set.image_univ, Set.range_eq_univ.mpr e.hom.surjective, closure_univ] at himg
      exact himg
    exact ((show IsGenericPoint (e.hom (genericPoint X)) Set.univ from hcl).eq
      (genericPoint_spec (space K)))
  have hgen_inv : e.inv (genericPoint (space K)) = genericPoint X := by
    rw [← hgen_eq]
    have h : (e.hom ≫ e.inv) (genericPoint X) = (𝟙 X) (genericPoint X) := by rw [e.hom_inv_id]
    exact h
  have hdim_sp : Order.height (genericPoint (space K)) = 2 :=
    WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint (space K))
      (fun u => genericPoint_specializes u)).symm.trans (surface K))
  have hdim_X : Order.height (genericPoint X) = 2 := by
    rw [← hgen_inv, Scheme.Hom.height_of_isClosedImmersion e.inv (genericPoint (space K)), hdim_sp]
  exact (Scheme.dim_eq_height (x := genericPoint X)
    (fun u => genericPoint_specializes u)).trans (WithBot.coe_eq_coe.mpr hdim_X)

/-- **Unconditional PCF on `ℙ²`**: every finite dominant PCF endomorphism of `ℙ²_K` over an
algebraically closed field `K` of characteristic zero satisfies `FieldDML`. -/
theorem plane_pcf_fieldDML {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hpcf : IsPCF f) :
    FieldDML (base K) f hf := by
  have : AlgebraicGeometry.IsIntegral (space K) := integral K
  have : GeometricallyIntegral (base K) := geometric K
  by_cases hdeg : 1 < coverDegree f
  · obtain ⟨d, hd, hpol⟩ := plane_polarized_of_coverDegree_gt_one f hf hdeg
    exact DML.PCF.pcf_polarized_surface_fieldDML (base K) (surface K) f hf (ample K) hd hpol hpcf
  · exact surface_fieldDML_of_coverDegree_le_one (base K) f hf (Nat.le_of_not_lt hdeg)

/-- **Unconditional PCF on a surface isomorphic to `ℙ²` over an arbitrary char-0 field `K`**:
if `e : X ≅ space K` over `Sp K` and `f : X ⟶ X` is a finite dominant PCF endomorphism, then
`FieldDML π f hf` holds. -/
theorem minimal_plane_pcf_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (e : X ≅ space K) (he : e.hom ≫ base K = π)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hpcf : IsPCF f) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : AlgebraicGeometry.IsIntegral (space K) := integral K
  have : GeometricallyIntegral (base K) := geometric K
  let f0 : space K ⟶ space K := e.inv ≫ f ≫ e.hom
  have hf0 : f0 ≫ base K = base K := by
    have he_inv : e.inv ≫ π = base K := by rw [← he, Iso.inv_hom_id_assoc]
    dsimp only [f0]
    rw [Category.assoc, Category.assoc, he, hf, he_inv]
  have hconj : f ≫ e.hom = e.hom ≫ f0 := by
    dsimp only [f0]
    rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hpcf0 : IsPCF f0 :=
    isPCF_of_iso e f f0 hconj hpcf
  have hdml0 : FieldDML (base K) f0 hf0 :=
    DML.PCF.geom_pcf_surface_fieldDML (base K) (surface K) f0 hf0
      (DML.PCF.isGeomPCF_of_isPCF (base K) (surface K) f0 hf0 hpcf0)
  exact fieldDML_of_iso π (base K) e he f f0 hf hf0 hconj hdml0

/-- **Unconditional single-step Castelnuovo PCF descent**: given a Castelnuovo contraction `C`
of a `(-1)`-curve `x` on a smooth projective surface `X` over an algebraically closed field `K`
of characteristic zero, any finite dominant PCF endomorphism `f` with `1 < coverDegree f`
descends along `C.s` to a finite dominant PCF endomorphism `g` of `C.Y` with `1 < coverDegree g`,
strictly smaller `NOne` rank, and `FieldDML C.ρ g hg → FieldDML π f hf`. -/
theorem castelnuovo_descent_pcf {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f) (hpcf : IsPCF f)
    {x : X} (hx : IsMinusOneCurve π dim x)
    (C : CastelnuovoContraction π dim x) :
    ∃ (n : ℕ) (g : C.Y ⟶ C.Y) (hg : g ≫ C.ρ = C.ρ) (hgdom : IsDominant g),
      0 < n ∧ IsFinite g ∧ 1 < @coverDegree C.Y C.Y _ _ g hgdom ∧
      IsPCF g ∧ Module.finrank ℝ (NOne C.Y) < Module.finrank ℝ (NOne X) ∧
      (FieldDML C.ρ g hg → FieldDML π f hf) := by
  have := IsProjective.isProper π
  have := IsProjective.isProper C.ρ
  have := C.proj_s.isProper
  have := C.birat.isDominant
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have hflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  obtain ⟨n, hn, hret, g, hg, hcomm, hgfin, hgdom, hgp, hDML⟩ :=
    negative_contraction π dim f hf hdeg C.ρ C.dimY C.s C.s_over C.birat
      hx.mem_negativePrime C.closed_p C.fibre_p C.iso_outside
  have := (finite_flat_iterate f n).1
  have := hgfin; have := hgdom; have := iterate_dominant f n
  have hbij_gen : Function.Bijective (C.s.mapOs (genericPoint X)) := by
    have hgen_not : genericPoint X ∉ closure ({x} : Set X) := fun hmem => by
      have hxe : x = genericPoint X :=
        ((show x ⤳ genericPoint X from specializes_iff_mem_closure.mpr hmem).antisymm
          (genericPoint_specializes x)).eq
      have hgen2 : Order.height (genericPoint X) = 2 :=
        WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
          (fun u => genericPoint_specializes u)).symm.trans dim)
      exact (by decide : (2 : ℕ∞) ≠ 1) (hgen2.symm.trans (hxe ▸ hx.1))
    exact (isoLocus_bijective_and_height π C.ρ C.s C.s_over (C.iso_outside _ hgen_not)).1
  have hdeg_eq : @coverDegree C.Y C.Y _ _ g hgdom =
      @coverDegree X X _ _ (morphismIterate f n) (iterate_dominant f n) :=
    (coverDegree_eq_of_birat_semiconj C.s hbij_gen (morphismIterate f n) g hcomm).symm
  have hgdeg_gt1 : 1 < @coverDegree C.Y C.Y _ _ g hgdom := by
    rw [hdeg_eq, degree_iterate f n]
    exact one_lt_pow₀ hdeg (Nat.ne_of_gt hn)
  exact ⟨n, g, hg, hgdom, hn, hgfin, hgdeg_gt1,
    isPCF_of_castelnuovo_contraction π dim f hf hpcf hx C hn hret g hg hcomm hgp,
    C.nOne_finrank_lt hx, hDML hg⟩

end PCFPlaneAndDescent

/-! ## Part 4: Minimal-surface reduction and Theorem 1.4 over arbitrary char-0 fields -/

section Theorem14

/-- **Minimal-surface reduction over an arbitrary char-0 field `K` (`FieldDML`)**:
assuming `EnriquesManinClassification` and `MinimalSurfaceExpandingDML` (no Castelnuovo
contractibility needed), every surjective endomorphism of a minimal smooth projective surface
(with no `-1`-curves over `AlgebraicClosure K`) satisfies `FieldDML`. -/
theorem minimal_surface_geom_fieldDML
    (hEM : EnriquesManinClassification) (hmin : MinimalSurfaceExpandingDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (hminX : letI := (smooth_projective_surface_geom_props π dim).1;
      NoMinusOneCurves (geomπ π) (smooth_projective_surface_geom_props π dim).2.2.2.2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hsurj : AlgebraicGeometry.Surjective f) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨_, _, _, _, hdimY⟩ := smooth_projective_surface_geom_props π dim
  have hgsurj : AlgebraicGeometry.Surjective (Extension.baseMap π f hf (geomBase K)) :=
    MorphismProperty.of_isPullback (Extension.square π f hf (geomBase K)) hsurj
  exact surface_fieldDML_of_geom π f hf
    (minimal_surface_no_minus_one_fieldDML hEM hmin (geomπ π) hdimY hminX
      (Extension.baseMap π f hf (geomBase K)) (Extension.over π f hf (geomBase K)) hgsurj)

/-- **Minimal-surface reduction over an arbitrary char-0 field `K` (`SchemeDML`)**. -/
theorem minimal_surface_geom_schemeDML
    (hEM : EnriquesManinClassification) (hmin : MinimalSurfaceExpandingDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (hminX : letI := (smooth_projective_surface_geom_props π dim).1;
      NoMinusOneCurves (geomπ π) (smooth_projective_surface_geom_props π dim).2.2.2.2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hsurj : AlgebraicGeometry.Surjective f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (minimal_surface_geom_fieldDML hEM hmin π dim hminX f hf hsurj)

/-- **Theorem 1.4 (surjective form, `FieldDML`)**: given `CastelnuovoContractibility`,
`EnriquesManinClassification`, and `MinimalSurfaceExpandingDML`, every surjective endomorphism
of a smooth projective geometrically integral surface over any field of characteristic zero
satisfies `FieldDML`. -/
theorem smooth_projective_surface_surjective_fieldDML
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨_, _, _, _, hdimY⟩ := smooth_projective_surface_geom_props π dim
  have hgsurj : AlgebraicGeometry.Surjective (Extension.baseMap π f hf (geomBase K)) :=
    MorphismProperty.of_isPullback (Extension.square π f hf (geomBase K)) hsurj
  exact surface_fieldDML_of_geom π f hf
    (minimal_surface_reduction_fieldDML hcast hEM hmin (geomπ π) hdimY
      (Extension.baseMap π f hf (geomBase K)) (Extension.over π f hf (geomBase K)) hgsurj)

/-- **Theorem 1.4 (surjective form, `SchemeDML`)**. -/
theorem smooth_projective_surface_surjective_schemeDML
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf
    (smooth_projective_surface_surjective_fieldDML hcast hEM hmin π dim f hf hsurj)

/-- **Theorem 1.4 (polarized form, `FieldDML`)**: every polarized endomorphism of a smooth
projective geometrically integral surface over any field of characteristic zero satisfies
`FieldDML`. -/
theorem smooth_projective_surface_polarized_fieldDML
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨_, _, hsurj, _⟩ := polarized_surface_properties π dim f hf hH hd hpol
  exact smooth_projective_surface_surjective_fieldDML hcast hEM hmin π dim f hf hsurj

/-- **Theorem 1.4 (polarized form, `SchemeDML`)**. -/
theorem smooth_projective_surface_polarized_schemeDML
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf
    (smooth_projective_surface_polarized_fieldDML hcast hEM hmin π dim f hf hH hd hpol)

/-- **Theorem 1.4 (`th:surface`, `FieldDML`, without surjectivity)**:
given `CastelnuovoContractibility`, `EnriquesManinClassification`, and
`MinimalSurfaceExpandingDML`, every endomorphism of any smooth projective geometrically integral
surface over any field of characteristic zero satisfies `FieldDML` (no surjectivity assumed). -/
theorem smooth_projective_surface_fieldDML
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨_, _, _, _, hdimY⟩ := smooth_projective_surface_geom_props π dim
  let g := Extension.baseMap π f hf (geomBase K)
  have hg : g ≫ geomπ π = geomπ π := Extension.over π f hf (geomBase K)
  have hgeomDML : FieldDML (geomπ π) g hg := by
    by_cases hsurj : Function.Surjective (⇑g)
    · exact minimal_surface_reduction_fieldDML hcast hEM hmin (geomπ π) hdimY g hg ⟨hsurj⟩
    · exact surface_fieldDML_of_not_surjective (geomπ π) hdimY.le g hg hsurj
  exact surface_fieldDML_of_geom π f hf hgeomDML

/-- **Theorem 1.4 (`th:surface`, `SchemeDML`, without surjectivity)**. -/
theorem smooth_projective_surface_schemeDML
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (smooth_projective_surface_fieldDML hcast hEM hmin π dim f hf)

/-- **Theorem 1.4 (`th:surface`, combined `FieldDML ∧ SchemeDML`, without surjectivity)**. -/
theorem smooth_projective_surface_dml
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf ∧ SchemeDML f :=
  ⟨smooth_projective_surface_fieldDML hcast hEM hmin π dim f hf,
   smooth_projective_surface_schemeDML hcast hEM hmin π dim f hf⟩

end Theorem14

/-! ## Part 5: Corollary `cor:pcfall` (all smooth projective PCF surfaces, unconditionally) -/

section PCFAllSurfaces

/-- **Corollary `cor:pcfall` (unconditional, no polarization or surjectivity required)**:
for any smooth projective geometrically integral surface over an arbitrary field `K` of
characteristic zero, every PCF (or geometrically PCF) endomorphism `f : X ⟶ X` satisfies both
`FieldDML` and `SchemeDML`, without assuming a polarization, surjectivity,
`EnriquesManinClassification`, `MinimalSurfaceExpandingDML`, or `CastelnuovoContractibility`. -/
theorem pcf_all_surfaces_cor {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ SchemeDML f := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  rintro (hpcf | hgpcf)
  · have hdml := DML.PCF.pcf_surface_fieldDML π dim f hf hpcf
    exact ⟨hdml, FieldDML.to_scheme π f hf hdml⟩
  · have hdml := DML.PCF.geom_pcf_surface_fieldDML π dim f hf hgpcf
    exact ⟨hdml, FieldDML.to_scheme π f hf hdml⟩

/-- **Corollary `cor:pcfall` (finite surjective form)**: for any finite surjective endomorphism
`f` of a smooth projective geometrically integral surface over any characteristic-zero field `K`,
`IsPCF f ↔ IsGeomPCF π f hf`, and PCF implies both `FieldDML` and `SchemeDML` unconditionally. -/
theorem pcf_all_surfaces_surjective_cor {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧
    (IsPCF f → FieldDML π f hf ∧ SchemeDML f) ∧
    (IsGeomPCF π f hf → FieldDML π f hf ∧ SchemeDML f) := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have _ : IsDominant f := ⟨hsurj.surj.denseRange⟩
  exact ⟨DML.PCF.isPCF_iff_geomPCF π dim f hf,
    fun hpcf => pcf_all_surfaces_cor π dim f hf (Or.inl hpcf),
    fun hgpcf => pcf_all_surfaces_cor π dim f hf (Or.inr hgpcf)⟩

/-- **Unconditional `ℙ²` PCF corollary**: for any smooth projective geometrically integral surface
`π : X ⟶ Sp K` isomorphic over `Sp K` to `ℙ²_K`, every PCF endomorphism satisfies `FieldDML`
and `SchemeDML`. -/
theorem pcf_all_surfaces_minimal_plane_cor {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (e : X ≅ space K) (he : e.hom ≫ base K = π)
    (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsPCF f) :
    FieldDML π f hf ∧ SchemeDML f := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have hdimX : topologicalKrullDim X = 2 := plane_iso_dim_two e
  have := IsProjective.isProper π
  have hdml : FieldDML π f hf := by
    by_cases hsurj : Function.Surjective (⇑f)
    · have : IsProper (f ≫ π) := by rw [hf]; exact IsProjective.isProper π
      have : IsProper f := IsProper.of_comp f π
      have : IsDominant f := ⟨hsurj.denseRange⟩
      have : IsFinite f := surface_dominant_finite π hdimX.le f hf
      exact minimal_plane_pcf_fieldDML π e he f hf hpcf
    · exact smooth_projective_surface_nonsurjective_fieldDML π hdimX.le f hf hsurj
  exact ⟨hdml, FieldDML.to_scheme π f hf hdml⟩

end PCFAllSurfaces

end DML.Surface
