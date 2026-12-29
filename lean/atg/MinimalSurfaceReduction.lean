import PCFSurfaceDML
import CanonicalDML
import CanonicalOpen
import SmoothAll
import NegativeContraction
import PolarizedContraction
import ContractionPicard
import ContractionMargin
import HodgeIndex
import EffectivePrimePresentation
import FiniteSurfaceProjection
import PlanePicard
import ProjectiveLineDegree
import RelativePicard
import GeomIntegralSquare
import Mathlib.Data.Fintype.Pigeonhole

/-!
# §9 Reduction to Minimal Surfaces (`MinimalSurfaceReduction`)

Assembles the §9 reduction (`main.tex` lines 1686–1773) together with general
smooth projective surface endomorphism reductions, Picard-rank descent under
Castelnuovo contractions, and PCF preservation under iteration and Castelnuovo
contraction (`main.tex` lines 2180–2187):

1. **General smooth projective surface reductions (unconditional)**:
   - `surface_geom_properties`, `surface_fieldDML_of_geom`, `surface_fieldDML_nondominant`,
     `surface_fieldDML_of_not_surjective`, `surface_dominant_finite`,
     `surface_fieldDML_of_coverDegree_le_one`, `surface_fieldDML_of_isIso`,
     `bijective_mapFn_of_bijective_generic_mapOs`, `coverDegree_eq_of_birat_semiconj`.

2. **Nonnegative Kodaira dimension `QEff (canonical π)` (unconditional, arbitrary char-0 `K`)**:
   - `degree_test_eq_weight`, `test_generic_height_and_range`,
     `weight_primeLine_self`, `weight_primeLine_ne`,
     `qEff_canonical_finite_etale`, `surface_fieldDML_of_qEff_canonical`.

3. **`(-1)`-curves, Castelnuovo contractions, Picard-rank descent, and PCF preservation**:
   - `IsMinusOneCurve`, `IsMinusOneCurve.mem_negativePrime`, `isoLocus_bijective_and_height`,
     `height_one_eq_of_mem_closure`, `contraction_pull_other_prime_eq`,
     `contraction_nOne_finrank_lt`, `CastelnuovoContraction`,
     `castelnuovo_descent_finite`, `castelnuovo_descent_polarized`,
     `isPCF_iterate`, `isPCF_of_castelnuovo_contraction`.

4. **`ℙ²` polarization & minimal-model reduction (`EnriquesManinClassification`)**:
   - `plane_hyperplane_weight_eq_one`, `plane_polarized_of_coverDegree_gt_one`,
     `NoMinusOneCurves`, `EnriquesManinClassification`, `MinimalSurfaceExpandingDML`,
     `minimal_surface_reduction_fieldDML`, `minimal_surface_reduction_schemeDML`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace DML.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.Arith
open DML.Ramification DML.Extension DML.Numeric DML.Picard DML.HodgeIndex DML.PCF DML.ProjectivePlane
open scoped nonZeroDivisors

/-! ## Part 1: General smooth projective surface reductions -/

section GeneralSurface

/-- Geometric base change of a smooth projective integral surface to `AlgebraicClosure K`
is projective, smooth, geometrically integral, and of Krull dimension `2`. -/
theorem surface_geom_properties {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) :
    IsProjective (geomπ π) ∧ Smooth (geomπ π) ∧ GeometricallyIntegral (geomπ π) ∧
      topologicalKrullDim (geom π) = 2 := by
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have hproj : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have hsm : Smooth (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
  have hgi : GeometricallyIntegral (geomπ π) := by
    have hgi_irr : GeometricallyIrreducible (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
    have hgi_red : GeometricallyReduced (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
    exact @GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _ _ (geomπ π) hgi_red hgi_irr
  have : AlgebraicGeometry.IsIntegral (geom π) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have hdim : topologicalKrullDim (geom π) = 2 :=
    (Extension.dimension π (geomBase K) (geomProj π) (geomπ π) sq).trans dim
  exact ⟨hproj, hsm, hgi, hdim⟩

/-- `FieldDML` for an endomorphism of a smooth projective integral surface descends from
`AlgebraicClosure K` to `K`. -/
theorem surface_fieldDML_of_geom {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (f : X ⟶ X) (hf : f ≫ π = π)
    (h : FieldDML (geomπ π) (Extension.baseMap π f hf (geomBase K))
      (Extension.over π f hf (geomBase K))) :
    FieldDML π f hf :=
  FieldDML.descend hf (.of_hasPullback ..) (Extension.over π f hf (geomBase K))
    (Extension.square π f hf (geomBase K)).w.symm h

/-- Non-dominant endomorphisms of a smooth projective surface satisfy `FieldDML`. -/
theorem surface_fieldDML_nondominant {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hnd : ¬ IsDominant f) :
    FieldDML π f hf := by
  have := IsProjective.isProper π
  exact nondominant_field_dml π dim f hf hnd

/-- For a proper integral scheme over `Sp K`, a non-surjective endomorphism is non-dominant
and therefore satisfies `FieldDML`. -/
theorem surface_fieldDML_of_not_surjective {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hns : ¬ Function.Surjective (⇑f)) :
    FieldDML π f hf := by
  have := IsProjective.isProper π
  have : IsProper (f ≫ π) := by rw [hf]; exact IsProjective.isProper π
  have : IsProper f := IsProper.of_comp f π
  apply surface_fieldDML_nondominant π dim f hf
  intro hdom
  apply hns
  have hcl : closure (Set.range (⇑f)) = Set.univ := hdom.denseRange.closure_range
  rw [f.isClosedMap.isClosed_range.closure_eq] at hcl
  exact Set.range_eq_univ.mp hcl

/-- Every dominant endomorphism of a smooth projective integral surface is finite. -/
theorem surface_dominant_finite {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) [IsDominant f] :
    IsFinite f :=
  projective_finite π dim f hf

/-- Every finite dominant endomorphism of a smooth projective surface with `coverDegree f ≤ 1`
is an isomorphism and satisfies `FieldDML`. -/
theorem surface_fieldDML_of_coverDegree_le_one {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : coverDegree f ≤ 1) :
    FieldDML π f hf := by
  have := IsProjective.isProper π
  have : IsIso f := degree_one_iso (normal_of_smooth π) f hdeg
  have : Etale f := inferInstance
  exact DML.etale_dml π f hf

/-- Every automorphism of a smooth projective surface satisfies `FieldDML`. -/
theorem surface_fieldDML_of_isIso {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (f : X ⟶ X) [IsIso f] (hf : f ≫ π = π) :
    FieldDML π f hf := by
  have := IsProjective.isProper π
  exact DML.etale_dml π f hf

/-- If `s : X ⟶ Y` is a dominant morphism of integral schemes with
`Function.Bijective (s.mapOs (genericPoint X))`, then `s.mapFn : Y.Fn →+* X.Fn` is bijective. -/
theorem bijective_mapFn_of_bijective_generic_mapOs {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (s : X ⟶ Y) [IsDominant s]
    (hbij : Function.Bijective (s.mapOs (genericPoint X))) :
    Function.Bijective s.mapFn := by
  have hgen : s (genericPoint X) = genericPoint Y := by
    have hcl : closure ({s (genericPoint X)} : Set Y) = Set.univ := by
      have hsub : Set.range s ⊆ closure ({s (genericPoint X)} : Set Y) := fun y ⟨x, hx⟩ =>
        hx ▸ specializes_iff_mem_closure.mp ((genericPoint_specializes x).map s.continuous)
      have h1 : closure (Set.range s) = Set.univ := (inferInstance : IsDominant s).denseRange.closure_range
      exact Subset.antisymm (Set.subset_univ _) (h1 ▸ closure_minimal hsub isClosed_closure)
    exact IsGenericPoint.eq hcl (genericPoint_spec Y)
  have hbij' : Function.Bijective (s.mapOs' (genericPoint X) (genericPoint Y) hgen) := by
    have htr : ∀ (z : Y) (hz : s (genericPoint X) = z),
        Function.Bijective (s.mapOs (genericPoint X)) →
        Function.Bijective (s.mapOs' (genericPoint X) z hz) := by
      rintro _ rfl; intro h; exact h
    exact htr (genericPoint Y) hgen hbij
  have hsurj_fn : Function.Surjective s.mapFn := by
    intro a
    obtain ⟨x₁, x₂, hx₂, hx⟩ := IsFractionRing.div_surjective (A := X.Os (genericPoint X)) a
    rw [X.algebraMap_fn] at hx
    obtain ⟨y₁, hy₁⟩ := hbij'.2 x₁
    obtain ⟨y₂, hy₂⟩ := hbij'.2 x₂
    have hzero : s.mapOs' (genericPoint X) (genericPoint Y) hgen 0 = (0 : X.Os (genericPoint X)) :=
      map_zero (s.mapOs' (genericPoint X) (genericPoint Y) hgen)
    have hy2 : y₂ ≠ 0 := fun h0 => by
      have hy2_eq : y₂ = 0 := hbij'.1 (by rw [h0, hzero])
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hx₂) (by rw [← hy₂, hy2_eq, hzero])
    have hto : ∀ (y : Y.Os (genericPoint Y)),
        s.mapFn (Y.toFn (genericPoint Y) y) =
          X.toFn (genericPoint X) (s.mapOs' (genericPoint X) (genericPoint Y) hgen y) := by
      have htr : ∀ (z : Y) (hz : s (genericPoint X) = z),
          ∀ y : Y.Os z, s.mapFn (Y.toFn z y) = X.toFn (genericPoint X) (s.mapOs' (genericPoint X) z hz y) := by
        rintro _ rfl; exact s.mapFn_toFn (genericPoint X)
      exact htr (genericPoint Y) hgen
    refine ⟨Y.toFn (genericPoint Y) y₁ / Y.toFn (genericPoint Y) y₂, ?_⟩
    rw [map_div₀, hto y₁, hto y₂, hy₁, hy₂]
    exact hx
  exact ⟨s.mapFn.injective, hsurj_fn⟩

private theorem finrank_eq_of_ringEquiv {A B : Type} [Field A] [Field B]
    (e : B ≃+* A) (aA : Algebra A A) (aB : Algebra B B)
    (hcomm : ∀ r : B, aA.algebraMap (e r) = e (aB.algebraMap r))
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (bA : @Module.Basis ι A A _ _ aA.toModule) :
    @Module.finrank A A _ _ aA.toModule =
      @Module.finrank B B _ _ aB.toModule := by
  have hsmul : ∀ (r : B) (x : B),
      e (@HSMul.hSMul B B B (@instHSMul B B aB.toSMul) r x) =
        @HSMul.hSMul A A A (@instHSMul A A aA.toSMul) (e r) (e x) := fun r x => by
    rw [@Algebra.smul_def B B _ _ aB, @Algebra.smul_def A A _ _ aA, map_mul, hcomm r]
  let _ : Module A A := aA.toModule
  let _ : Module B B := aB.toModule
  let _ : Module B (ι →₀ B) := Finsupp.module ι B
  let bB : ι → B := fun i => e.symm (bA i)
  have hcomb : ∀ h : ι →₀ B, e (Finsupp.linearCombination B bB h) =
      Finsupp.linearCombination A bA (h.mapRange e e.map_zero) := by
    intro h
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    change e (h.sum fun i r => @HSMul.hSMul B B B (@instHSMul B B aB.toSMul) r (e.symm (bA i))) = _
    rw [Finsupp.sum_mapRange_index (by simp)]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun i r => ?_
    change e (@HSMul.hSMul B B B (@instHSMul B B aB.toSMul) (h i) (e.symm (bA i))) =
      @HSMul.hSMul A A A (@instHSMul A A aA.toSMul) (e (h i)) (bA i)
    rw [hsmul, e.apply_symm_apply]
  have hbij : Function.Bijective (Finsupp.linearCombination B bB) := by
    refine ⟨?_, ?_⟩
    · intro f g hfg
      have h1 := congrArg e hfg
      rw [hcomb f, hcomb g] at h1
      have h2 : f.mapRange e e.map_zero = g.mapRange e e.map_zero := by
        have h3 := congrArg bA.repr h1
        rw [bA.repr_linearCombination, bA.repr_linearCombination] at h3
        exact h3
      ext i
      have hi := congrArg (fun x => x i) h2
      simpa only [Finsupp.mapRange_apply, e.injective.eq_iff] using hi
    · intro x
      refine ⟨(bA.repr (e x)).mapRange e.symm e.symm.map_zero, ?_⟩
      apply e.injective
      rw [hcomb]
      have hmap : ((bA.repr (e x)).mapRange e.symm e.symm.map_zero).mapRange e e.map_zero =
          bA.repr (e x) := by
        ext i; simp only [Finsupp.mapRange_apply, e.apply_symm_apply]
      rw [hmap]
      exact bA.linearCombination_repr (e x)
  let eqvB :=
    (LinearEquiv.ofBijective (Finsupp.linearCombination B bB) hbij).symm
  let bB_basis :=
    @Module.Basis.ofRepr ι B B _ _ aB.toModule eqvB
  exact (@Module.finrank_eq_card_basis A A _ _ aA.toModule _ ι _ bA).trans
    (@Module.finrank_eq_card_basis B B _ _ aB.toModule _ ι _ bB_basis).symm

private theorem generic_square_of_finite {A B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (f : A ⟶ B) [IsFinite f] [IsDominant f] :
    IsPullback A.ptFn.hom (Sp.map f.mapFn) f B.ptFn.hom := by
  have : Mono A.ptFn.hom := inferInstanceAs (Mono (A.fromSpecStalk (genericPoint A)))
  have : Mono B.ptFn.hom := inferInstanceAs (Mono (B.fromSpecStalk (genericPoint B)))
  have : Flat A.ptFn.hom := inferInstanceAs (Flat (A.fromSpecStalk (genericPoint A)))
  refine .mk' f.ptFn_comp (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T a b e
  have sub : Set.range a ⊆ Set.range A.ptFn.hom := by
    rw [(IsGenericInclusion.of_isDominant A.ptFn.hom).range_eq]
    rintro _ ⟨z, rfl⟩
    have h : f (a z) ∈ Set.range B.ptFn.hom := by
      rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    rw [(IsGenericInclusion.of_isDominant B.ptFn.hom).range_eq] at h
    exact (IntegralFibers.incomparable f (genericPoint_specializes _)
      (f.genericPoint_map.trans (show f (a z) = genericPoint B from h).symm)).symm
  obtain ⟨l, hl⟩ := exists_lift_flat_mono A.ptFn.hom a sub
  exact ⟨l, hl, (cancel_mono B.ptFn.hom).mp (by
    rw [Category.assoc, ← f.ptFn_comp, ← Category.assoc, hl, e])⟩

/-- If `F ≫ s = s ≫ g` with `F, g` finite dominant, `s` dominant, and
`Function.Bijective (s.mapOs (genericPoint X))`, then `coverDegree F = coverDegree g`. -/
theorem coverDegree_eq_of_birat_semiconj {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (s : X ⟶ Y) [IsDominant s]
    (hbij : Function.Bijective (s.mapOs (genericPoint X)))
    (F : X ⟶ X) [IsFinite F] [IsDominant F]
    (g : Y ⟶ Y) [IsFinite g] [IsDominant g]
    (hcomm : F ≫ s = s ≫ g) :
    coverDegree F = coverDegree g := by
  have hbij_fn : Function.Bijective s.mapFn :=
    bijective_mapFn_of_bijective_generic_mapOs s hbij
  let e : Y.Fn ≃+* X.Fn := RingEquiv.ofBijective s.mapFn hbij_fn
  have hcomm_fn : ∀ r : Y.Fn, F.mapFn (e r) = e (g.mapFn r) := fun r => by
    change F.mapFn (s.mapFn r) = s.mapFn (g.mapFn r)
    have h1 : ∀ (φ ψ : X ⟶ Y) [IsDominant φ] [IsDominant ψ], φ = ψ → φ.mapFn = ψ.mapFn := by
      rintro φ ψ _ _ rfl; rfl
    have h2 : F.mapFn.comp s.mapFn = s.mapFn.comp g.mapFn := by
      rw [← Scheme.Hom.mapFn_comp F s, ← Scheme.Hom.mapFn_comp s g]
      exact h1 (F ≫ s) (s ≫ g) hcomm
    exact congrArg (fun φ : Y.Fn →+* X.Fn => φ r) h2
  classical
  let _ := F.mapFn.toAlgebra
  let _ := g.mapFn.toAlgebra
  have hF_fin : IsFinite (Sp.map F.mapFn) :=
    MorphismProperty.of_isPullback (generic_square_of_finite F) (inferInstance : IsFinite F)
  have hg_fin : IsFinite (Sp.map g.mapFn) :=
    MorphismProperty.of_isPullback (generic_square_of_finite g) (inferInstance : IsFinite g)
  have : @Module.Finite X.Fn X.Fn _ _ F.mapFn.toAlgebra.toModule :=
    (IsFinite.SpecMap_iff _).mp hF_fin
  have : @Module.Finite Y.Fn Y.Fn _ _ g.mapFn.toAlgebra.toModule :=
    (IsFinite.SpecMap_iff _).mp hg_fin
  have hfree_X : @Module.Free X.Fn X.Fn _ _ F.mapFn.toAlgebra.toModule :=
    @Module.Free.of_divisionRing X.Fn X.Fn _ _ F.mapFn.toAlgebra.toModule
  let ι := @Module.Free.ChooseBasisIndex X.Fn X.Fn _ _ F.mapFn.toAlgebra.toModule hfree_X
  have : Fintype ι :=
    @Module.Free.ChooseBasisIndex.fintype X.Fn X.Fn _ _ F.mapFn.toAlgebra.toModule hfree_X ‹_›
  let bX : @Module.Basis ι X.Fn X.Fn _ _ F.mapFn.toAlgebra.toModule :=
    @Module.Free.chooseBasis X.Fn X.Fn _ _ F.mapFn.toAlgebra.toModule hfree_X
  exact finrank_eq_of_ringEquiv e F.mapFn.toAlgebra g.mapFn.toAlgebra hcomm_fn ι bX

end GeneralSurface

/-! ## Part 2: `QEff (canonical π)` forces finite dominant maps to be étale (`main.tex` lines 1700–1708) -/

section NonnegativeKodaira

/-- The degree of a line bundle on an integral test curve `t : Test X` equals the weight
at `y = t.i (genericPoint t.C)`. -/
theorem degree_test_eq_weight {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (t : Test X) {y : X} (hy : Order.height y = 1) (hrange : Set.range t.i = closure {y})
    (L : X.Line) :
    degree (t.i.lineMap L) = weight L y := by
  have := t.integral
  have := t.closed
  have := IsProjective.isProper π
  have := IsProjective.of_isClosedImmersion t.i
  have := IsProjective.comp t.i π
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl y) π
  have hrange' : Set.range t.i = Set.range (incl y) := hrange.trans (locus_range y).symm
  obtain ⟨u, hu_iso, hu⟩ := presentation_iso hrange'
  have hzeros : ∀ {P Q : Scheme.{0}} (e : P ⟶ Q) [IsIso e] (s : Q.Raw),
      zeros (e.rawMap s) = zeros s := by
    intro P Q e _ s
    refine finsum_eq_of_bijective _ ⟨e.isOpenEmbedding.injective, e.surjective⟩ fun x => ?_
    rw [Module.length_quotient, Module.length_quotient]
    have h1 : Ideal.span {e.rawMap s x} = (Ideal.span {s (e x)}).map (e.mapOs x) := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [h1, ← Ideal.coheight_comap_of_surjective _ (e.bijective_mapOs x).surjective,
      Ideal.comap_map_of_bijective _ (e.bijective_mapOs x)]
  have hisDeg : ∀ {P Q : Scheme.{0}} (e : P ⟶ Q) [IsIso e] {M : Q.Line} {d : ℤ},
      IsDegree M d → IsDegree (e.lineMap M) d := by
    intro P Q e _ M d ⟨N, s, t, hs, ns, ht, nt, hd⟩
    have ne (v : Q.Raw) (nv : ∀ x, v x ≠ 0) (x : P) : e.rawMap v x ≠ 0 :=
      (map_ne_zero_iff _ (e.bijective_mapOs x).injective).mpr (nv _)
    exact ⟨e.lineMap N, _, _, by simpa only [map_mul] using hs.pull e,
      ne s ns, ht.pull e, ne t nt, by rw [hzeros, hzeros]; exact hd⟩
  have hk_deg : IsDegree ((incl y).lineMap L) (degree ((incl y).lineMap L)) :=
    (isDegree_iff (incl y ≫ π) (locus_dim y hy)).mpr rfl
  have hu_deg : IsDegree (u.lineMap ((incl y).lineMap L)) (degree ((incl y).lineMap L)) :=
    hisDeg u hk_deg
  have hcomp : u.lineMap ((incl y).lineMap L) = (u ≫ incl y).lineMap L :=
    congrArg (fun m => m L) (Scheme.Hom.comp_lineMap u (incl y)).symm
  rw [hcomp, hu] at hu_deg
  exact (isDegree_iff (t.i ≫ π) t.dim).mp hu_deg

/-- For any `t : Test X`, `y = t.i (genericPoint t.C)` has height `1` and
`Set.range t.i = closure {y}`. -/
theorem test_generic_height_and_range {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (t : Test X) [IrreducibleSpace t.C] :
    Order.height (t.i (genericPoint t.C)) = 1 ∧
      Set.range t.i = closure {t.i (genericPoint t.C)} := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  refine ⟨?_, ?_⟩
  · rw [t.i.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp
      ((Scheme.dim_eq_height (x := genericPoint t.C) (fun z => genericPoint_specializes z)).symm.trans t.dim)
  · apply Subset.antisymm
    · rintro _ ⟨w, rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes w).map t.i.continuous)
    · have hcl : IsClosed (Set.range t.i) := t.i.isClosedMap.isClosed_range
      exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self (genericPoint t.C))) hcl

/-- Helper: extract `IrreducibleSpace t.C` from `t.integral`. -/
theorem test_irreducibleSpace {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (t : Test X) : IrreducibleSpace t.C := by
  have := t.integral
  exact inferInstance


/-- Over an algebraically closed field of characteristic zero, every finite dominant
endomorphism of a smooth projective surface with `QEff (canonical π)` is étale
(`main.tex` lines 1700–1708). -/
theorem qEff_canonical_finite_etale {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    [Smooth π] (dim : topologicalKrullDim X = 2)
    (he : QEff (canonical π)) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) :
    Etale f := by
  classical
  have h2 := rank_two π dim
  have := IsProjective.isProper π
  have hflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by rw [h2.rdim, h2.rdim])
  obtain ⟨m, hm, eff_m⟩ := he
  let L : X.Line := canonical π ^ m
  let J₁ : X.Raw := h2.jacobian h2 hf
  have hJ₁_reg : (canonical π / f.lineMap (canonical π)).Reg J₁ := h2.reg_jacobian h2 hf
  have hJ₁_ne : ∀ x : X, J₁ x ≠ 0 := fun x => jacobian_ne_zero h2 h2 f hf x
  let a : X.Raw := J₁ ^ m
  have ha_reg : (L / f.lineMap L).Reg a := by
    rw [map_pow, ← div_pow]
    exact hJ₁_reg.pow m
  have ha_ne : ∀ x : X, a x ≠ 0 := fun x => pow_ne_zero m (hJ₁_ne x)
  have ha_gen_ne : X.atGen a ≠ 0 := by
    have hu : IsUnit (X.atGen J₁) :=
      h2.isUnit_jacobian h2 hf (etale_generic π h2 f hf)
    exact (hu.pow m).ne_zero
  obtain ⟨s₀, hs₀_reg, x₀, hx₀_unit⟩ := eff_m
  have hs₀_ne : s₀ ≠ 0 := fun h0 => hx₀_unit.ne_zero (by rw [h0]; exact Pi.zero_apply _)
  have hsections : ∀ n : ℕ, ∃ s_n : X.Raw, L.Reg s_n ∧ s_n ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨s₀, hs₀_reg, hs₀_ne⟩
    | succ n ih =>
      obtain ⟨s_n, hs_n_reg, hs_n_ne⟩ := ih
      obtain ⟨s_n1, hs_n1_reg, hs_n1_eq⟩ :=
        section_preimage π f hf L a ha_reg ha_gen_ne s_n hs_n_reg
      refine ⟨s_n1, hs_n1_reg, fun h0 => hs_n_ne ?_⟩
      have h0' : f.rawMap s_n1 = 0 := by rw [h0]; ext x; simp [Scheme.Hom.rawMap_apply]
      rw [h0', mul_zero] at hs_n1_eq
      exact hs_n1_eq.symm
  by_contra hnet
  have hex_x : ∃ x : X, Order.height x = 1 ∧ ¬ f.EtaleAt x := by
    have hex_pt : ∃ x : X, ¬ f.EtaleAt x := by
      by_contra hall
      push Not at hall
      exact hnet (Scheme.Hom.etale_iff_forall_etaleAt.mpr hall)
    obtain ⟨x, hx⟩ := hex_pt
    have hns : ¬ f.SmoothAt x := fun hs => by
      apply hx
      apply hs.etaleAt
      have he := hs.rdim_comp (π.smoothAt _)
      rw [hf, h2.rdim, h2.rdim] at he
      omega
    obtain ⟨w, _, hw_ht, hw_net⟩ := critical_prime π dim f hf x hns
    exact ⟨w, hw_ht, hw_net⟩
  obtain ⟨x, hx, hnet_x⟩ := hex_x
  have hna_x : ¬ IsUnit (a x) := by
    intro hu
    have hu1 : IsUnit (J₁ x) := (isUnit_pow_iff hm.ne').mp hu
    exact hnet_x (etale_of_jacobian π h2 f hf x hu1)
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
  have hnonneg_pull : ∀ n : ℕ,
      0 ≤ intersection π dim ((morphismIterate f n).lineMap L) H := by
    intro n
    have hfn_fin : IsFinite (morphismIterate f n) := (finite_flat_iterate f n).1
    have hfn_dom : IsDominant (morphismIterate f n) := iterate_dominant f n
    obtain ⟨s_n, hs_n_reg, hs_n_ne⟩ := hsections n
    have hsn_pull_reg : ((morphismIterate f n).lineMap L).Reg ((morphismIterate f n).rawMap s_n) :=
      hs_n_reg.pull (morphismIterate f n)
    have hsn_pull_ne : (morphismIterate f n).rawMap s_n ≠ 0 := fun h0 => by
      have h1 : X.atGen ((morphismIterate f n).rawMap s_n) = 0 := by
        rw [h0]; exact map_zero X.atGen
      rw [(morphismIterate f n).atGen_rawMap] at h1
      have h2' : X.atGen s_n = 0 := (map_eq_zero_iff _ (morphismIterate f n).mapFn.injective).mp h1
      exact hs_n_ne (hs_n_reg.eq_of_atGen_eq (LineBundle.reg_zero L) (h2'.trans (map_zero X.atGen).symm))
    obtain ⟨Pn', hPn'⟩ := effective_prime_presentation π dim hsn_pull_reg hsn_pull_ne
    rw [intersection_eq_of_presentation π dim Pn' H]
    refine Finset.sum_nonneg fun w hw => ?_
    exact mul_nonneg ((hPn' w (Pn'.prime w hw)).2 hw).le (weight_pos w π (Pn'.prime w hw) hH).le
  have hstep : ∀ k : ℕ,
      intersection π dim ((morphismIterate f k).lineMap L) H -
        intersection π dim ((morphismIterate f (k + 1)).lineMap L) H ≥ 1 := by
    intro k
    let fk := morphismIterate f k
    have hfk_over : fk ≫ π = π := iterate_over f π hf k
    have hfk_fin : IsFinite fk := (finite_flat_iterate f k).1
    have hfk_flat : Flat fk := (finite_flat_iterate f k).2
    have hfk_dom : IsDominant fk := iterate_dominant f k
    let Dk : X.Line := fk.lineMap L / fk.lineMap (f.lineMap L)
    have hDk_eq : Dk = fk.lineMap (L / f.lineMap L) := by rw [map_div]
    have hDk_reg : Dk.Reg (fk.rawMap a) := hDk_eq ▸ ha_reg.pull fk
    have hDk_ne : fk.rawMap a ≠ 0 := fun h0 => by
      have h1 : X.atGen (fk.rawMap a) = 0 := by rw [h0]; exact map_zero X.atGen
      rw [fk.atGen_rawMap] at h1
      exact ha_gen_ne ((map_eq_zero_iff _ fk.mapFn.injective).mp h1)
    obtain ⟨P, hP⟩ := effective_prime_presentation π dim hDk_reg hDk_ne
    have hsurj_fk : AlgebraicGeometry.Surjective fk :=
      surjective_of_isDominant_of_isClosed_range fk fk.isClosedMap.isClosed_range
    obtain ⟨z, hfzx⟩ := hsurj_fk.surj x
    have hz : Order.height z = 1 := by
      have hne_gen : z ≠ genericPoint X := fun heq => by
        have hgen2 : Order.height (genericPoint X) = 2 :=
          WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
            (fun u => genericPoint_specializes u)).symm.trans dim)
        have hx2 : Order.height x = 2 := by
          rw [← hfzx, heq]
          have hfg : fk (genericPoint X) = genericPoint X := fixes_generic fk
          exact (congrArg Order.height hfg).trans hgen2
        exact (by decide : (2 : ℕ∞) ≠ 1) (hx2.symm.trans hx)
      have hle1 : Order.height z ≤ 1 := by
        have hlt_gen : z < genericPoint X :=
          lt_iff_le_not_ge.mpr ⟨genericPoint_specializes z, fun hrev =>
            hne_gen ((show z ⤳ genericPoint X from hrev).antisymm (genericPoint_specializes z)).eq⟩
        have hgen2 : Order.height (genericPoint X) = 2 :=
          WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
            (fun u => genericPoint_specializes u)).symm.trans dim)
        have hadd : Order.height z + 1 ≤ 2 := by
          have := Order.height_add_one_le hlt_gen
          rwa [hgen2] at this
        by_contra hgt1
        push Not at hgt1
        have h2 : (2 : ℕ∞) ≤ Order.height z :=
          (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr hgt1
        exact (by decide : ¬ (2 : ℕ∞) + 1 ≤ 2) ((add_le_add h2 le_rfl).trans hadd)
      have hne0 : Order.height z ≠ 0 := by
        intro hz0
        have hcl_z : IsClosed ({z} : Set X) :=
          isClosed_of_closure_subset fun u hu => by
            have h1 : z ⤳ u := specializes_iff_mem_closure.mpr hu
            have h2 : u ⤳ z := Order.height_eq_zero.mp hz0 h1
            exact Set.mem_singleton_iff.mpr (h2.antisymm h1).eq
        have hcl_x : IsClosed ({x} : Set X) := by
          have himg := fk.isClosedMap ({z} : Set X) hcl_z
          simpa only [Set.image_singleton, hfzx] using himg
        have hx0 : Order.height x = 0 :=
          Order.height_eq_zero.mpr fun u (hu : x ⤳ u) => by
            have hux : u = x := Set.mem_singleton_iff.mp
              (hcl_x.closure_eq ▸ (specializes_iff_mem_closure.mp hu : u ∈ closure ({x} : Set X)))
            rw [hux]
        exact (by decide : (1 : ℕ∞) ≠ 0) (hx.symm.trans hx0)
      have h1 : (1 : ℕ∞) ≤ Order.height z := by
        cases h : Order.height z with
        | top => exact le_top
        | coe m =>
          have hm : m ≠ 0 := fun h0 => hne0 (by rw [h, h0]; rfl)
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      exact le_antisymm hle1 h1
    have hnot_unit : ¬ IsUnit (fk.rawMap a z) := by
      rw [Scheme.Hom.rawMap_apply, isUnit_map_iff (fk.mapOs z), hfzx]
      exact hna_x
    have hz_mem : z ∈ P.F := (hP z hz).1.mpr hnot_unit
    have hz_pos : 0 < P.a z := (hP z hz).2 hz_mem
    have hiso_fk : (fk.lineMap (f.lineMap L) * Dk).Isomorphic (fk.lineMap L) := by
      refine ⟨1, ?_⟩
      rw [mul_div_cancel, map_one, one_mul]
    have hint_step : intersection π dim ((morphismIterate f k).lineMap L) H =
        intersection π dim ((morphismIterate f (k + 1)).lineMap L) H + intersection π dim Dk H := by
      have hcomm : (morphismIterate f (k + 1)).lineMap L = fk.lineMap (f.lineMap L) := by
        change (fk ≫ f).lineMap L = _
        rw [Scheme.Hom.comp_lineMap]; rfl
      rw [hcomm, ← intersection_iso_left π dim hiso_fk,
        intersection_comm π dim (fk.lineMap (f.lineMap L) * Dk) H,
        intersection_comm π dim (fk.lineMap (f.lineMap L)) H,
        intersection_comm π dim Dk H, intersection_mul]
    rw [hint_step, intersection_eq_of_presentation π dim P H]
    have hsum_ge : P.a z * weight H z ≤ ∑ w ∈ P.F, P.a w * weight H w :=
      Finset.single_le_sum (fun w hw => (mul_pos ((hP w (P.prime w hw)).2 hw)
        (weight_pos w π (P.prime w hw) hH)).le) hz_mem
    have hz_ge1 : 1 ≤ P.a z * weight H z := by
      have hpos : 0 < P.a z * weight H z := mul_pos hz_pos (weight_pos z π hz hH)
      omega
    omega
  have hgrow : ∀ n : ℕ,
      (n : ℤ) ≤ intersection π dim L H -
        intersection π dim ((morphismIterate f n).lineMap L) H := by
    intro n
    induction n with
    | zero =>
      have h0 : (morphismIterate f 0).lineMap L = L := by
        change (𝟙 X : X ⟶ X).lineMap L = L
        rw [Scheme.Hom.id_lineMap]
        rfl
      rw [h0]
      simp
    | succ k ih =>
      have hs := hstep k
      push_cast
      linarith
  let N : ℕ := (intersection π dim L H).natAbs + 1
  have hcontr := hgrow N
  have hnonneg_N : 0 ≤ intersection π dim ((morphismIterate f N).lineMap L) H := hnonneg_pull N
  have hle0 : intersection π dim L H -
      intersection π dim ((morphismIterate f N).lineMap L) H ≤ intersection π dim L H := by
    omega
  have habs : ((N : ℤ)) ≤ (intersection π dim L H).natAbs := by omega
  have h2 : ((N : ℤ)) ≤ intersection π dim L H := by
    have := Int.le_natAbs (a := intersection π dim L H)
    omega
  omega

/-- Over ANY field of characteristic zero (not necessarily algebraically closed or finitely
generated over `ℚ`), any endomorphism of a smooth projective geometrically integral surface
with `QEff (canonical π)` satisfies `FieldDML` (`main.tex` lines 1700–1708). -/
theorem surface_fieldDML_of_qEff_canonical {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (he : QEff (canonical π)) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf := by
  have := IsProjective.isProper π
  by_cases hdom : IsDominant f
  · have hfin : IsFinite f := surface_dominant_finite π dim.le f hf
    obtain ⟨hqproj, hqsm, hqgi, hqdim⟩ := surface_geom_properties π dim
    let q := geomπ π
    let j := geomProj π
    let g := Extension.baseMap π f hf (geomBase K)
    have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
    have hgq : g ≫ q = q := Extension.over π f hf (geomBase K)
    have hgj : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
    have hqint : AlgebraicGeometry.IsIntegral (geom π) :=
      GeometricallyIntegral.isIntegral_of_subsingleton q
    have : IsProjective q := hqproj
    have : Smooth q := hqsm
    have := hqproj.isProper
    have hq : QEff (canonical q) :=
      (canonical_baseChange sq ⟨2, (rank_two π dim).rdim⟩).qEff_iff.mpr (he.pull j)
    have hgfin : IsFinite g := MorphismProperty.of_isPullback
      (dynamic_square π q j (geomBase K) sq f hf g hgq hgj) hfin
    have : AlgebraicGeometry.Surjective f :=
      surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
    have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback
      (dynamic_square π q j (geomBase K) sq f hf g hgq hgj) inferInstance
    have hgdom : IsDominant g := ⟨g.surjective.denseRange⟩
    have hget : Etale g := qEff_canonical_finite_etale q hqdim hq g hgq
    have hdml_q : FieldDML q g hgq := DML.etale_dml q g hgq
    exact surface_fieldDML_of_geom π f hf hdml_q
  · exact surface_fieldDML_nondominant π dim.le f hf hdom

end NonnegativeKodaira

/-! ## Part 3: `(-1)`-curves, Castelnuovo contractions, Picard-rank descent, and PCF preservation -/

section CastelnuovoReduction

/-- A smooth rational `(-1)`-curve on a smooth projective surface `π : X ⟶ Sp K`
over an algebraically closed field `K`. -/
def IsMinusOneCurve {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (_dim : topologicalKrullDim X = 2) (x : X) : Prop :=
  Order.height x = 1 ∧
    intersection π _dim (primeLine x) (primeLine x) = -1 ∧
    ∃ e : locus x ≅ source K, e.hom ≫ lineBase K = incl x ≫ π

/-- Every `(-1)`-curve is a negative prime (`x ∈ NegativePrime X`). -/
theorem IsMinusOneCurve.mem_negativePrime {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {dim : topologicalKrullDim X = 2} {x : X} (hx : IsMinusOneCurve π dim x) :
    x ∈ NegativePrime X := by
  refine ⟨hx.1, ?_⟩
  rw [← intersection_prime π dim hx.1 (primeLine x), hx.2.1]
  decide

/-- At any point `z` in the isomorphism locus of a morphism `s : X ⟶ Y` over `Sp K`,
`s.mapOs z` is bijective and `Order.height (s z) = Order.height z`. -/
theorem isoLocus_bijective_and_height {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [LocallyOfFiniteType π] [LocallyOfFiniteType ρ]
    (s : X ⟶ Y) (hs : s ≫ ρ = π) {z : X} (hz : s z ∈ isoLocus s) :
    Function.Bijective (s.mapOs z) ∧ Order.height (s z) = Order.height z := by
  have : LocallyOfFiniteType (s ≫ ρ) := by rw [hs]; infer_instance
  obtain ⟨U, hU, hzU⟩ := mem_isoLocus.mp hz
  have : IsIso (s ∣_ U) := hU
  have : IsOpenImmersion (s ∣_ U) := inferInstance
  let V := s ⁻¹ᵁ U
  let z' : V.toScheme := ⟨z, hzU⟩
  have hb : Function.Bijective ((V.ι ≫ s).mapOs z') := by
    have he : V.ι ≫ s = (s ∣_ U) ≫ U.ι := (morphismRestrict_ι s U).symm
    rw [he, Scheme.Hom.comp_mapOs]
    exact ((s ∣_ U).bijective_mapOs z').comp (U.ι.bijective_mapOs _)
  have hb' : Function.Bijective (s.mapOs z) := by
    rw [Scheme.Hom.comp_mapOs] at hb
    constructor
    · intro a b hab
      apply hb.injective
      change V.ι.mapOs z' (s.mapOs z a) = V.ι.mapOs z' (s.mapOs z b)
      rw [hab]
    · intro b
      obtain ⟨a, ha⟩ := hb.surjective (V.ι.mapOs z' b)
      exact ⟨a, (V.ι.bijective_mapOs z').injective ha⟩
  refine ⟨hb', ?_⟩
  have : LocallyOfFiniteType U.ι := inferInstance
  have : LocallyOfFiniteType (U.ι ≫ ρ) := inferInstance
  have h1 := (U.ι ≫ ρ).height_eq_of_isOpenImmersion (s ∣_ U) z'
  have h2 := ρ.height_eq_of_isOpenImmersion U.ι ((s ∣_ U) z')
  have h3 := (s ≫ ρ).height_eq_of_isOpenImmersion V.ι z'
  have he : U.ι ((s ∣_ U) z') = s z := morphismRestrict_base_coe s U z'
  rw [he] at h2
  change Order.height (s z) = Order.height ((s ∣_ U) z') at h2
  change Order.height z = Order.height z' at h3
  exact h2.trans (h1.trans h3.symm)

/-- On a 2-dimensional integral scheme locally of finite type over `Sp K`, any height-1 point
lying in the closure of another height-1 point equals that point. -/
theorem height_one_eq_of_mem_closure {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [LocallyOfFiniteType π]
    {x y : X} (hx : Order.height x = 1) (hy : Order.height y = 1)
    (hmem : y ∈ closure ({x} : Set X)) : y = x :=
  prime_eq_of_mem hx hy hmem

private theorem exists_height_one_lift_of_contraction {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    (_dy : topologicalKrullDim Y = 2) (s : X ⟶ Y) [IsProper s] (hs : s ≫ ρ = π)
    (hb : Birat s) {x : X} {p : Y} (hp_cl : IsClosed {p}) (hD : (⇑s) ⁻¹' {p} = closure {x})
    (hiso : ∀ z, z ∉ closure {x} → s z ∈ isoLocus s)
    {y : Y} (hy : Order.height y = 1) :
    y ≠ p ∧ ∃ z : X, Order.height z = 1 ∧ z ∉ closure ({x} : Set X) ∧ s z = y := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hsurj : AlgebraicGeometry.Surjective s := hb.surjective
  have hyp : y ≠ p := fun heq => by
    have h0 : Order.height p = 0 := Order.height_eq_zero.mpr fun w hw =>
      le_of_eq (Set.mem_singleton_iff.mp (hp_cl.closure_eq ▸
        (specializes_iff_mem_closure.mp hw : w ∈ closure {p}))).symm
    exact (by decide : (1 : ℕ∞) ≠ 0) (hy.symm.trans (heq ▸ h0))
  obtain ⟨w₀, hw₀⟩ := hsurj.surj y
  have hw₀_not : w₀ ∉ closure ({x} : Set X) := fun hw => by
    have : s w₀ = p := hD.ge hw
    rw [hw₀] at this; exact hyp this
  let F : Set X := (⇑s) ⁻¹' closure ({y} : Set Y)
  have hF_cl : IsClosed F := isClosed_closure.preimage s.continuous
  obtain ⟨T, hTfin, hTcl, hTirr, hTeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (s := F) hF_cl
  have hw₀F : w₀ ∈ F := by
    change s w₀ ∈ closure ({y} : Set Y)
    rw [hw₀]
    exact subset_closure rfl
  rw [hTeq, Set.mem_sUnion] at hw₀F
  obtain ⟨C, hCT, hw₀C⟩ := hw₀F
  have hCF : C ⊆ F := hTeq ▸ Set.subset_sUnion_of_mem hCT
  let z : X := (hTirr C hCT).genericPoint
  have hC_eq : closure ({z} : Set X) = C := (hTirr C hCT).closure_genericPoint (hTcl C hCT)
  have hzC : z ∈ C := ((hTirr C hCT).isGenericPoint_genericPoint (hTcl C hCT)).mem
  have hzF : z ∈ F := hCF hzC
  have hz_not : z ∉ closure ({x} : Set X) := fun hz_cl => by
    have hsub : C ⊆ closure ({x} : Set X) := by
      rw [← hC_eq]
      exact isClosed_closure.closure_subset_iff.mpr (singleton_subset_iff.mpr hz_cl)
    exact hw₀_not (hsub hw₀C)
  have hsC_sub : s '' C ⊆ closure ({y} : Set Y) := by
    rintro _ ⟨u, hu, rfl⟩; exact hCF hu
  have hsC_cl : IsClosed (s '' C) := s.isClosedMap C (hTcl C hCT)
  have hsz_cl : s z ∈ closure ({y} : Set Y) := hsC_sub ⟨z, hzC, rfl⟩
  have hcl_sz : closure ({s z} : Set Y) = closure ({y} : Set Y) := by
    have h1 : closure ({s z} : Set Y) = s '' C := by
      have he : closure ({s z} : Set Y) = closure (s '' C) :=
        ((hTirr C hCT).isGenericPoint_genericPoint (hTcl C hCT)).image s.continuous
      rw [hsC_cl.closure_eq] at he
      exact he
    rw [h1]
    apply Subset.antisymm hsC_sub
    exact hsC_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (hw₀ ▸ Set.mem_image_of_mem s hw₀C))
  have hy_cl : y ∈ closure ({s z} : Set Y) := hcl_sz.symm ▸ subset_closure rfl
  have hsz_eq : s z = y :=
    ((specializes_iff_mem_closure.mpr hy_cl).antisymm (specializes_iff_mem_closure.mpr hsz_cl)).eq
  have hsz_ht : Order.height (s z) = 1 := hsz_eq.symm ▸ hy
  have hz_ht : Order.height z = 1 :=
    (isoLocus_bijective_and_height π ρ s hs (hiso z hz_not)).2.symm.trans hsz_ht
  exact ⟨hyp, z, hz_ht, hz_not, hsz_eq⟩

/-- For a Castelnuovo contraction `s : X ⟶ Y`, if `y ∈ Y` is a height-1 point whose curve
`locus y` is smooth (`Smooth (incl y ≫ ρ)`), then `weight (s.lineMap M) z = weight M y`
at the strict transform `z ∈ X` of `y`. -/
private theorem contraction_smooth_weight_eq {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [Smooth π]
    [IsProjective ρ] [Smooth ρ] (dy : topologicalKrullDim Y = 2)
    (s : X ⟶ Y) [IsProper s] (hs : s ≫ ρ = π) (hb : Birat s)
    {x : X} {p : Y} (hp_cl : IsClosed {p}) (hD : (⇑s) ⁻¹' {p} = closure {x})
    (hiso : ∀ z, z ∉ closure {x} → s z ∈ isoLocus s)
    {M : Y.Line} {y : Y} (hy : Order.height y = 1) (hsm_y : Smooth (incl y ≫ ρ)) :
    ∃ z : X, Order.height z = 1 ∧ z ∉ closure ({x} : Set X) ∧
      weight (s.lineMap M) z = weight M y := by
  open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence.MixedTate in
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  obtain ⟨_, z, hz_ht, hz_not, hsz_eq⟩ :=
    exists_height_one_lift_of_contraction π ρ dy s hs hb hp_cl hD hiso hy
  have := IsProjective.of_isClosedImmersion (incl z)
  have : IsProper (incl z ≫ s) := by
    have : IsProper (incl z) := IsProjective.isProper (incl z); infer_instance
  have hrange_zy : Set.range (incl z ≫ s) = Set.range (incl y) := by
    have he := (genericPoint_spec (locus z)).image (incl z ≫ s).continuous
    rw [Set.image_univ, (incl z ≫ s).isClosedMap.isClosed_range.closure_eq,
      Scheme.Hom.comp_apply, locus_generic, hsz_eq] at he
    exact (locus_range y).trans he |>.symm
  have hk_ker : (incl y).ker ≤ (incl z ≫ s).ker := by
    open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence.MixedTate in
    have hg_rad : (incl z ≫ s).ker.radical = (incl z ≫ s).ker := by
      ext U : 2
      rw [radical_ideal, Scheme.Hom.ker_apply]
      apply le_antisymm
      · intro r hr
        obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hr
        have hm' : (((incl z ≫ s).app U).hom r) ^ m = 0 := by rw [← map_pow]; exact RingHom.mem_ker.mp hm
        exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨m, hm'⟩)
      · exact Ideal.le_radical
    calc (incl y).ker ≤ (incl y).ker.radical := le_radical _
      _ = vanishingIdeal (incl y).ker.support := vanishingIdeal_support.symm
      _ ≤ vanishingIdeal (incl z ≫ s).ker.support := by
          apply vanishingIdeal_antimono
          change (↑((incl z ≫ s).ker.support) : Set Y) ⊆ ↑((incl y).ker.support)
          rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
            (incl y).isClosedMap.isClosed_range.closure_eq]
          exact (incl y).isClosedMap.isClosed_range.closure_subset_iff.mpr hrange_zy.le
      _ = (incl z ≫ s).ker := vanishingIdeal_support.trans hg_rad
  let j : locus z ⟶ locus y := IsClosedImmersion.lift (incl y) (incl z ≫ s) hk_ker
  have hj_comp : j ≫ incl y = incl z ≫ s := IsClosedImmersion.lift_fac (incl y) (incl z ≫ s) hk_ker
  have hj_gen : j (genericPoint (locus z)) = genericPoint (locus y) := by
    apply (incl y).isEmbedding.injective
    have h1 : incl y (j (genericPoint (locus z))) = (incl z ≫ s) (genericPoint (locus z)) := by
      rw [← hj_comp]; rfl
    rw [h1, Scheme.Hom.comp_apply, locus_generic, hsz_eq, locus_generic]
  have hj_dom : IsDominant j := by
    have hj_surj : Set.range j = Set.univ := by
      ext w
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      have hw : incl y w ∈ Set.range (incl z ≫ s) := by
        rw [hrange_zy]; exact Set.mem_range_self w
      obtain ⟨u, hu⟩ := hw
      refine ⟨u, (incl y).isEmbedding.injective ?_⟩
      change (j ≫ incl y) u = incl y w
      rw [hj_comp]; exact hu
    exact ⟨by rw [DenseRange, hj_surj]; exact dense_univ⟩
  have : IsProjective (incl y ≫ ρ) := by
    have := IsProjective.of_isClosedImmersion (incl y)
    exact IsProjective.comp _ _
  have : IsProjective (incl z ≫ π) := by
    have := IsProjective.of_isClosedImmersion (incl z)
    exact IsProjective.comp _ _
  have hzx_fin : (incl z ⁻¹' closure ({x} : Set X)).Finite := by
    have hcl : IsClosed (incl z ⁻¹' closure ({x} : Set X)) :=
      isClosed_closure.preimage (incl z).continuous
    have hne : incl z ⁻¹' closure ({x} : Set X) ≠ Set.univ := fun heq => by
      have hmem : genericPoint (locus z) ∈ incl z ⁻¹' closure ({x} : Set X) := by
        rw [heq]; trivial
      exact hz_not ((locus_generic z) ▸ hmem)
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (incl z ≫ π)
    have : JacobsonSpace (locus z) := LocallyOfFiniteType.jacobsonSpace (incl z ≫ π)
    exact (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve (locus_dim z hz_ht) hcl hne).1
  have hj_fin_fib : ∀ w : locus y, (j ⁻¹' {w}).Finite := fun w => by
    by_cases hwp : incl y w = p
    · refine hzx_fin.subset fun a ha => ?_
      have hsa : s (incl z a) = p := by
        rw [← Scheme.Hom.comp_apply, ← hj_comp, Scheme.Hom.comp_apply,
          Set.mem_singleton_iff.mp ha, hwp]
      exact hD ▸ (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hsa))
    · have hsub : (j ⁻¹' {w}).Subsingleton := by
        intro a₁ ha₁ a₂ ha₂
        have hsa₁ : s (incl z a₁) = incl y w := by
          rw [← Scheme.Hom.comp_apply, ← hj_comp, Scheme.Hom.comp_apply,
            Set.mem_singleton_iff.mp ha₁]
        have hsa₂ : s (incl z a₂) = incl y w := by
          rw [← Scheme.Hom.comp_apply, ← hj_comp, Scheme.Hom.comp_apply,
            Set.mem_singleton_iff.mp ha₂]
        have hnot₁ : incl z a₁ ∉ closure ({x} : Set X) := fun hcl =>
          hwp (hsa₁ ▸ hD.ge hcl)
        obtain ⟨V₀, hV₀, hV₀_mem⟩ := mem_isoLocus.mp (hiso (incl z a₁) hnot₁)
        have hV₀_iso : IsIso (s ∣_ V₀) := hV₀
        have hV₀₁ : incl z a₁ ∈ s ⁻¹ᵁ V₀ := hV₀_mem
        have hV₀₂ : incl z a₂ ∈ s ⁻¹ᵁ V₀ := by
          change s (incl z a₂) ∈ V₀; rw [hsa₂, ← hsa₁]; exact hV₀_mem
        have heq_V : (s ∣_ V₀) (⟨incl z a₁, hV₀₁⟩ : (s ⁻¹ᵁ V₀).toScheme) =
            (s ∣_ V₀) (⟨incl z a₂, hV₀₂⟩ : (s ⁻¹ᵁ V₀).toScheme) := by
          apply V₀.ι.isOpenEmbedding.injective
          change ((s ∣_ V₀) ≫ V₀.ι) ⟨incl z a₁, hV₀₁⟩ = ((s ∣_ V₀) ≫ V₀.ι) ⟨incl z a₂, hV₀₂⟩
          rw [morphismRestrict_ι s V₀]
          exact hsa₁.trans hsa₂.symm
        have heq_sub : (⟨incl z a₁, hV₀₁⟩ : (s ⁻¹ᵁ V₀).toScheme) =
            ⟨incl z a₂, hV₀₂⟩ := (s ∣_ V₀).isOpenEmbedding.injective heq_V
        exact (incl z).isEmbedding.injective (congrArg (fun q : (s ⁻¹ᵁ V₀).toScheme => q.1) heq_sub)
      exact hsub.finite
  have hj_proper : IsProper j := by
    have : IsProper (j ≫ incl y) := by
      have : IsProper (incl z ≫ s) := by
        have : IsProper (incl z ≫ s ≫ ρ) := by
          rw [hs]; exact IsProjective.isProper (incl z ≫ π)
        exact IsProper.of_comp (incl z ≫ s) ρ
      rw [hj_comp]; exact this
    exact IsProper.of_comp j (incl y)
  have hj_lqf : LocallyQuasiFinite j :=
    LocallyQuasiFinite.of_finite_preimage_singleton j hj_fin_fib
  have hj_fin : IsFinite j := IsFinite.of_isProper_of_locallyQuasiFinite j
  have hj_deg1 : coverDegree j ≤ 1 := by
    have hbij_j_gen : Function.Bijective (j.mapOs (genericPoint (locus z))) := by
      have hz_iso : s z ∈ isoLocus s := hiso z hz_not
      obtain ⟨U₀, hU₀_iso, hzU₀⟩ := mem_isoLocus.mp hz_iso
      let U_z : (locus z).Opens := incl z ⁻¹ᵁ (s ⁻¹ᵁ U₀)
      let V_y : (locus y).Opens := incl y ⁻¹ᵁ U₀
      have hz_gen_Uz : genericPoint (locus z) ∈ U_z := by
        change s (incl z (genericPoint (locus z))) ∈ U₀
        rw [locus_generic]; exact hzU₀
      have hy_gen_Vy : genericPoint (locus y) ∈ V_y := by
        change incl y (genericPoint (locus y)) ∈ U₀
        rw [locus_generic, ← hsz_eq]; exact hzU₀
      let j_U : U_z.toScheme ⟶ V_y.toScheme :=
        IsOpenImmersion.lift V_y.ι (U_z.ι ≫ j) (fun a ha => by
          obtain ⟨b, rfl⟩ := ha
          rw [Scheme.Opens.range_ι]
          change incl y (j (U_z.ι b)) ∈ U₀
          rw [← Scheme.Hom.comp_apply, hj_comp, Scheme.Hom.comp_apply]
          exact b.2)
      have hj_U : j_U ≫ V_y.ι = U_z.ι ≫ j :=
        IsOpenImmersion.lift_fac V_y.ι (U_z.ι ≫ j) _
      have hj_U_iso : IsIso j_U := by
        let i_Vy : V_y.toScheme ⟶ U₀.toScheme :=
          IsOpenImmersion.lift U₀.ι (V_y.ι ≫ incl y) (fun v hv => by
            obtain ⟨w, rfl⟩ := hv; rw [Scheme.Opens.range_ι]; exact w.2)
        have hi_Vy : i_Vy ≫ U₀.ι = V_y.ι ≫ incl y :=
          IsOpenImmersion.lift_fac U₀.ι (V_y.ι ≫ incl y) _
        let t_sU0 : V_y.toScheme ⟶ (s ⁻¹ᵁ U₀).toScheme := i_Vy ≫ inv (s ∣_ U₀)
        let t_X : V_y.toScheme ⟶ X := t_sU0 ≫ (s ⁻¹ᵁ U₀).ι
        have htX_s : t_X ≫ s = V_y.ι ≫ incl y := by
          calc t_X ≫ s = (i_Vy ≫ inv (s ∣_ U₀)) ≫ ((s ∣_ U₀) ≫ U₀.ι) := by
                dsimp only [t_X, t_sU0]; rw [morphismRestrict_ι s U₀, Category.assoc]
            _ = i_Vy ≫ U₀.ι := by rw [Category.assoc, IsIso.inv_hom_id_assoc]
            _ = V_y.ι ≫ incl y := hi_Vy
        have htX_range : ∀ v : V_y.toScheme, t_X v ∈ Set.range (incl z) := fun v => by
          have htx_U0 : s (t_X v) ∈ U₀ := by
            change (t_X ≫ s) v ∈ U₀; rw [htX_s]; exact v.2
          have hs_cl : s '' closure ({z} : Set X) = closure ({y} : Set Y) := by
            have hcl_img : closure ({s z} : Set Y) = s '' closure ({z} : Set X) := by
              have he := (genericPoint_spec (locus z)).image (incl z ≫ s).continuous
              rw [Set.image_univ, (incl z ≫ s).isClosedMap.isClosed_range.closure_eq] at he
              have hcl_z : closure ({z} : Set X) = Set.range (incl z) := (locus_range z).symm
              have hcl_sz : closure ({s z} : Set Y) = Set.range (incl z ≫ s) := by
                have h1 : (incl z ≫ s) (genericPoint (locus z)) = s z := by
                  rw [Scheme.Hom.comp_apply, locus_generic]
                rw [← h1]
                exact show closure ({(incl z ≫ s) (genericPoint (locus z))} : Set Y) =
                  Set.range (incl z ≫ s) from he
              rw [hcl_sz, hcl_z]
              exact Set.range_comp s (incl z)
            rw [← hcl_img, hsz_eq]
          have hmem : s (t_X v) ∈ s '' closure ({z} : Set X) := by
            have h1 : s (t_X v) = incl y (V_y.ι v) := by
              change (t_X ≫ s) v = (V_y.ι ≫ incl y) v
              rw [htX_s]
            rw [h1, hs_cl]
            exact (locus_range y).le (Set.mem_range_self (V_y.ι v))
          obtain ⟨z', hz'_cl, hz'_eq⟩ := hmem
          have hz'_U0 : s z' ∈ U₀ := hz'_eq.symm ▸ htx_U0
          have heq_sU0 : (⟨t_X v, htx_U0⟩ : (s ⁻¹ᵁ U₀).toScheme) = ⟨z', hz'_U0⟩ := by
            apply (s ∣_ U₀).isOpenEmbedding.injective
            apply U₀.ι.isOpenEmbedding.injective
            change ((s ∣_ U₀) ≫ U₀.ι) ⟨t_X v, htx_U0⟩ = ((s ∣_ U₀) ≫ U₀.ι) ⟨z', hz'_U0⟩
            rw [morphismRestrict_ι]
            exact hz'_eq.symm
          have hz'_eq_tx : z' = t_X v := (congrArg Subtype.val heq_sU0).symm
          have hz'_rng : z' ∈ Set.range (incl z) := locus_range z ▸ hz'_cl
          exact hz'_eq_tx ▸ hz'_rng
        have hrad (Z : Scheme.{0}) (h : Z ⟶ X) [QuasiCompact h] [IsReduced Z] :
            h.ker.radical = h.ker := by
          open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence.MixedTate in
          ext U : 2
          rw [radical_ideal, Scheme.Hom.ker_apply]
          refine le_antisymm (fun r hr => ?_) Ideal.le_radical
          obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hr
          have hm' : ((h.app U).hom r) ^ m = 0 := by
            rw [← map_pow]; exact RingHom.mem_ker.mp hm
          exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨m, hm'⟩)
        have hker_le : (incl z).ker ≤ t_X.ker := by
          open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence.MixedTate in
          have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (incl y ≫ ρ)
          have : QuasiCompact (V_y.ι ≫ incl y) := inferInstance
          have : QuasiCompact (t_X ≫ s) := by rw [htX_s]; infer_instance
          have : QuasiSeparated s := inferInstance
          have : QuasiCompact t_X := QuasiCompact.of_comp t_X s
          have hred_Vy : IsReduced V_y.toScheme := isReduced_of_isOpenImmersion V_y.ι
          calc (incl z).ker = vanishingIdeal (incl z).ker.support :=
                ((vanishingIdeal_support (I := (incl z).ker)).trans (hrad (locus z) (incl z))).symm
            _ ≤ vanishingIdeal t_X.ker.support := by
                apply vanishingIdeal_antimono
                change (↑(t_X.ker.support) : Set X) ⊆ ↑((incl z).ker.support)
                rw [Scheme.Hom.support_ker (incl z), Scheme.Hom.support_ker t_X,
                  (incl z).isClosedMap.isClosed_range.closure_eq]
                exact closure_minimal (Set.range_subset_iff.mpr htX_range)
                  (incl z).isClosedMap.isClosed_range
            _ = t_X.ker := vanishingIdeal_support.trans (hrad V_y.toScheme t_X)
        let t_Z : V_y.toScheme ⟶ locus z := IsClosedImmersion.lift (incl z) t_X hker_le
        have ht_Z : t_Z ≫ incl z = t_X := IsClosedImmersion.lift_fac (incl z) t_X hker_le
        let t : V_y.toScheme ⟶ U_z.toScheme :=
          IsOpenImmersion.lift U_z.ι t_Z (fun v hv => by
            obtain ⟨w, rfl⟩ := hv
            rw [Scheme.Opens.range_ι]
            change (incl z ≫ s) (t_Z w) ∈ U₀
            have h1 : (incl z ≫ s) (t_Z w) = s (t_X w) := by
              change ((t_Z ≫ incl z) ≫ s) w = s (t_X w)
              rw [ht_Z]; rfl
            rw [h1]
            have h2 : s (t_X w) = incl y (V_y.ι w) := by
              change (t_X ≫ s) w = (V_y.ι ≫ incl y) w; rw [htX_s]
            rw [h2]; exact w.2)
        have ht_Uz : t ≫ U_z.ι = t_Z := IsOpenImmersion.lift_fac U_z.ι t_Z _
        have hleft : j_U ≫ t = 𝟙 U_z.toScheme := by
          let k1 : U_z.toScheme ⟶ (s ⁻¹ᵁ U₀).toScheme :=
            IsOpenImmersion.lift (s ⁻¹ᵁ U₀).ι (U_z.ι ≫ incl z) (fun a ha => by
              obtain ⟨b, rfl⟩ := ha; rw [Scheme.Opens.range_ι]; exact b.2)
          have hk1 : k1 ≫ (s ⁻¹ᵁ U₀).ι = U_z.ι ≫ incl z :=
            IsOpenImmersion.lift_fac (s ⁻¹ᵁ U₀).ι (U_z.ι ≫ incl z) _
          have heq1 : j_U ≫ t ≫ k1 = k1 := by
            rw [← cancel_mono (s ⁻¹ᵁ U₀).ι, Category.assoc, Category.assoc, hk1]
            rw [← Category.assoc t U_z.ι, ht_Uz, ht_Z]
            dsimp only [t_X, t_sU0]
            have hk_sU0 : k1 ≫ (s ∣_ U₀) = j_U ≫ i_Vy := by
              refine (cancel_mono U₀.ι).mp ?_
              have h1 : (k1 ≫ (s ∣_ U₀)) ≫ U₀.ι = (U_z.ι ≫ incl z) ≫ s := by
                rw [Category.assoc, morphismRestrict_ι s U₀, ← Category.assoc, hk1]
              have h2 : (j_U ≫ i_Vy) ≫ U₀.ι = (U_z.ι ≫ incl z) ≫ s := by
                rw [Category.assoc, hi_Vy, ← Category.assoc, hj_U, Category.assoc, hj_comp, Category.assoc]
              exact h1.trans h2.symm
            have ht_s : j_U ≫ t_sU0 = k1 := by
              dsimp only [t_sU0]
              rw [← Category.assoc, ← hk_sU0, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            change j_U ≫ (t_sU0 ≫ (s ⁻¹ᵁ U₀).ι) = U_z.ι ≫ incl z
            rw [← Category.assoc, ht_s, hk1]
          rw [← cancel_mono (U_z.ι ≫ incl z), Category.id_comp, ← hk1]
          calc (j_U ≫ t) ≫ k1 ≫ (s ⁻¹ᵁ U₀).ι = (j_U ≫ t ≫ k1) ≫ (s ⁻¹ᵁ U₀).ι := by
                simp only [Category.assoc]
            _ = k1 ≫ (s ⁻¹ᵁ U₀).ι := by rw [heq1]
        have hright : t ≫ j_U = 𝟙 V_y.toScheme := by
          have htZ_j_s : t_Z ≫ j ≫ incl y = V_y.ι ≫ incl y := by
            rw [hj_comp, ← Category.assoc, ht_Z, htX_s]
          have h1 : t_Z ≫ j = V_y.ι := by
            let l2 : V_y.toScheme ⟶ U₀.toScheme :=
              IsOpenImmersion.lift U₀.ι (t_Z ≫ j ≫ incl y) (fun v hv => by
                obtain ⟨w, rfl⟩ := hv; rw [Scheme.Opens.range_ι]
                change incl y (j (t_Z w)) ∈ U₀
                have h2 : incl y (j (t_Z w)) = incl y (V_y.ι w) :=
                  congrArg (fun φ : V_y.toScheme ⟶ Y => φ w) htZ_j_s
                rw [h2]; exact w.2)
            have hl2 : l2 ≫ U₀.ι = t_Z ≫ j ≫ incl y :=
              IsOpenImmersion.lift_fac U₀.ι (t_Z ≫ j ≫ incl y) _
            have hl2_eq : l2 = i_Vy := by
              rw [← cancel_mono U₀.ι, hl2, hi_Vy, htZ_j_s]
            exact (cancel_mono (incl y)).mp (by rw [Category.assoc, ← hl2, hl2_eq, hi_Vy])
          rw [← cancel_mono V_y.ι, Category.id_comp, Category.assoc, hj_U, ← Category.assoc,
            ht_Uz, h1]
        exact ⟨⟨t, hleft, hright⟩⟩
      let gz : U_z.toScheme := ⟨genericPoint (locus z), hz_gen_Uz⟩
      have hbij_U : Function.Bijective (U_z.ι.mapOs gz) := U_z.ι.bijective_mapOs gz
      have hbij_V : Function.Bijective (V_y.ι.mapOs (j_U gz)) := V_y.ι.bijective_mapOs (j_U gz)
      have hpt : j (U_z.ι gz) = V_y.ι (j_U gz) :=
        (congrArg (fun φ : U_z.toScheme ⟶ locus y => φ gz) hj_U).symm
      have hcomp_eq : ∀ a : (locus y).Os (V_y.ι (j_U gz)),
          U_z.ι.mapOs gz ((j.mapOs' (U_z.ι gz) (V_y.ι (j_U gz)) hpt) a) =
            j_U.mapOs gz ((V_y.ι.mapOs (j_U gz)) a) := fun a => by
        have h1 : ∀ (φ ψ : U_z.toScheme ⟶ locus y), φ = ψ →
            ∀ (q : locus y) (hq : φ gz = q) (hq' : ψ gz = q) (b : (locus y).Os q),
            φ.mapOs' gz q hq b = ψ.mapOs' gz q hq' b := by
          rintro _ _ rfl q hq hq' b; rfl
        have h2 := (h1 (U_z.ι ≫ j) (j_U ≫ V_y.ι) hj_U.symm (V_y.ι (j_U gz)) hpt rfl a).symm
        have hcomp (P Q R : Scheme.{0}) (f : P ⟶ Q) (g : Q ⟶ R) (p : P) (r : R)
            (h : (f ≫ g) p = r) (x : R.Os r) :
            (f ≫ g).mapOs' p r h x = f.mapOs p (g.mapOs' (f p) r (show g (f p) = r from h) x) := by
          have hgen : ∀ (r' : R) (g' : g (f p) = r') (x : R.Os r'),
              (f ≫ g).mapOs' p r' (by rw [Scheme.Hom.comp_apply, g']) x =
                f.mapOs p (g.mapOs' (f p) r' g' x) := by
            rintro _ rfl x
            change (f ≫ g).mapOs p x = f.mapOs p (g.mapOs (f p) x)
            rw [Scheme.Hom.comp_mapOs]; rfl
          exact hgen r (show g (f p) = r from h) x
        rw [hcomp U_z.toScheme (locus z) (locus y) U_z.ι j gz (V_y.ι (j_U gz)) hpt a,
          hcomp U_z.toScheme V_y.toScheme (locus y) j_U V_y.ι gz (V_y.ι (j_U gz)) rfl a] at h2
        dsimp only [Scheme.Hom.mapOs, Scheme.Hom.mapOs'] at h2 ⊢
        exact h2.symm
      have hbij_j' : Function.Bijective (j.mapOs' (U_z.ι gz) (V_y.ι (j_U gz)) hpt) := by
        have hbij_comp : Function.Bijective
            ((U_z.ι.mapOs gz) ∘ (j.mapOs' (U_z.ι gz) (V_y.ι (j_U gz)) hpt)) := by
          have heq : ((j_U.mapOs gz).comp (V_y.ι.mapOs (j_U gz)) :
              (locus y).Os (V_y.ι (j_U gz)) →+* U_z.toScheme.Os gz) =
              ((U_z.ι.mapOs gz).comp (j.mapOs' (U_z.ι gz) (V_y.ι (j_U gz)) hpt) :
              (locus y).Os (V_y.ι (j_U gz)) →+* U_z.toScheme.Os gz) :=
            RingHom.ext fun a => (hcomp_eq a).symm
          change Function.Bijective
            (((U_z.ι.mapOs gz).comp (j.mapOs' (U_z.ι gz) (V_y.ι (j_U gz)) hpt) :
              (locus y).Os (V_y.ι (j_U gz)) →+* U_z.toScheme.Os gz))
          rw [← heq]
          exact (j_U.bijective_mapOs gz).comp hbij_V
        exact ((Function.Bijective.of_comp_iff' hbij_U) _).mp hbij_comp
      have htr : ∀ (q₁ q₂ : locus y) (h1 : j (genericPoint (locus z)) = q₁)
          (h2 : j (genericPoint (locus z)) = q₂) (heq : q₁ = q₂),
          Function.Bijective (j.mapOs' (genericPoint (locus z)) q₁ h1) →
          Function.Bijective (j.mapOs' (genericPoint (locus z)) q₂ h2) := by
        rintro q₁ _ h1 h2 rfl; exact id
      exact htr (V_y.ι (j_U gz)) (j (genericPoint (locus z))) hpt rfl hpt.symm hbij_j'
    have hdeg_j_le : coverDegree j ≤ 1 := by
      have hbij_fn : Function.Bijective j.mapFn :=
        bijective_mapFn_of_bijective_generic_mapOs j hbij_j_gen
      let e : (locus y).Fn ≃+* (locus z).Fn := RingEquiv.ofBijective j.mapFn hbij_fn
      let aY : Algebra (locus y).Fn (locus z).Fn := j.mapFn.toAlgebra
      let _ : Algebra (locus y).Fn (locus z).Fn := aY
      let eqv : (locus y).Fn ≃ₗ[(locus y).Fn] (locus z).Fn :=
        { toFun := e
          invFun := e.symm
          map_add' := map_add e
          map_smul' := fun r x => by
            change e (r * x) = j.mapFn r * e x
            rw [map_mul]; rfl
          left_inv := e.symm_apply_apply
          right_inv := e.apply_symm_apply }
      have h1 := eqv.finrank_eq
      change @Module.finrank (locus y).Fn (locus z).Fn _ _ aY.toModule ≤ 1
      rw [← h1]
      exact (Module.finrank_self (locus y).Fn).le
    exact hdeg_j_le
  have hj_iso : IsIso j := degree_one_iso (normal_of_smooth (incl y ≫ ρ)) j hj_deg1
  have hfp := flat_projection (incl y ≫ ρ) (locus_dim y hy) (incl z ≫ π) (locus_dim z hz_ht)
    j (by rw [← Category.assoc, hj_comp, Category.assoc, hs])
    ((incl y).lineMap M)
  have hdeg_j : coverDegree j = 1 := by
    rw [← rank_eq_degree j (genericPoint _), j.finrank_eq_one_of_isIso]; rfl
  rw [hdeg_j, Nat.cast_one, one_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    hj_comp] at hfp
  refine ⟨z, hz_ht, hz_not, ?_⟩
  change degree ((incl z).lineMap (s.lineMap M)) = degree ((incl y).lineMap M)
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
  exact hfp

/-- If `I` is an SNC effective divisor on a smooth projective surface `Y` cut by a section `sA`
whose subscheme `I.subscheme` is smooth of dimension `≤ 1` over `Sp K`, then every height-1
component `y ∈ I.support` is smooth (`Smooth (incl y ≫ ρ)`). -/
private theorem snc_avoiding_p_smooth_prime {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] (dy : topologicalKrullDim Y = 2)
    {I : Y.IdealSheafData}
    (hSNC : ρ.SNC (Option.elim · I (fun _ : Empty => (⊤ : Y.IdealSheafData))))
    {A : Y.Line} {sA : Y.Raw} (_hsA_reg : A.Reg sA) (_hsA_ne : sA ≠ 0)
    (_hI_stalk : ∀ y : Y, I.stalk y = Ideal.span {sA y})
    {y : Y} (hy : Order.height y = 1) (hysupp : y ∈ I.support) :
    Smooth (incl y ≫ ρ) := by
  open AlgebraicGeometry.Scheme.IdealSheafData in
  classical
  have := IsProjective.isProper ρ
  have h2 := rank_two ρ dy
  let j : I.subscheme ⟶ Y := I.subschemeι
  have hj_ker : j.ker = I := I.ker_subschemeι
  have hsm_j : Smooth (j ≫ ρ) := by
    have h : ρ.SmoothIdeal (⨆ o : (Set.univ : Set (Option Empty)), o.1.elim I (fun e : Empty => (⊤ : Y.IdealSheafData))) :=
      hSNC.smoothIdeal Set.univ
    have hsup : (⨆ o : (Set.univ : Set (Option Empty)), o.1.elim I (fun e : Empty => (⊤ : Y.IdealSheafData))) = I := by
      apply le_antisymm
      · exact iSup_le fun o => Option.rec le_rfl (fun e => e.elim) o.1
      · exact le_iSup (fun o : (Set.univ : Set (Option Empty)) => o.1.elim I (fun e : Empty => (⊤ : Y.IdealSheafData))) ⟨none, Set.mem_univ _⟩
    rw [hsup] at h
    exact (Scheme.Hom.smoothIdeal_iff.mp h).1
  have hdim_j : topologicalKrullDim I.subscheme ≤ 1 := by
    have hrd (c : I.subscheme) : (j ≫ ρ).rdim c = 1 := by
      have he := (hSNC.sncAt (j c)).rdim_stratum_range
        (e := fun _ : Unit => none) (fun _ _ _ => Subsingleton.elim _ _)
        (by rw [iSup_const]; exact I.ker_subschemeι)
      rw [(rank_two ρ dy).rdim, Nat.card_unique] at he
      omega
    rw [(j ≫ ρ).dim_eq_iSup_rdim]
    exact iSup_le fun c => by rw [hrd]; rfl
  have hrad : ∀ (Z : Scheme.{0}) (f : Z ⟶ Y) [IsClosedImmersion f] [IsReduced Z], f.ker.radical = f.ker := by
    intro Z f _ _
    ext U : 2
    rw [radical_ideal, Scheme.Hom.ker_apply]
    apply le_antisymm
    · intro r hr
      obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hr
      have hm' : ((f.app U).hom r) ^ m = 0 := by rw [← map_pow]; exact RingHom.mem_ker.mp hm
      exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨m, hm'⟩)
    · exact Ideal.le_radical
  have hker_eq_of_range : ∀ {Z Z' : Scheme.{0}} [IsReduced Z] [IsReduced Z']
      {f : Z ⟶ Y} {g : Z' ⟶ Y} [IsClosedImmersion f] [IsClosedImmersion g],
      Set.range f = Set.range g → f.ker = g.ker := by
    intro Z Z' _ _ f g _ _ hrng
    have hsup : ∀ (W : Scheme.{0}) (h : W ⟶ Y) [IsClosedImmersion h] [IsReduced W],
        vanishingIdeal h.ker.support = h.ker := fun W h _ _ =>
      (vanishingIdeal_support (I := h.ker)).trans (hrad W h)
    rw [← hsup Z f, ← hsup Z' g]
    congr 1
    ext x
    rw [f.support_ker, g.support_ker,
      f.isClosedMap.isClosed_range.closure_eq, g.isClosedMap.isClosed_range.closure_eq, hrng]
  have hy_rng : y ∈ Set.range I.subschemeι := by
    have h : y ∈ (I.support : Set Y) := hysupp
    exact I.range_subschemeι ▸ h
  obtain ⟨c_y, hc_y⟩ := hy_rng
  have hc1 : Order.height c_y = 1 := (j.height_of_isClosedImmersion c_y).symm.trans (hc_y.symm ▸ hy)
  let Cv : Set (I.subscheme) := irreducibleComponent c_y
  have hCv_mem : Cv ∈ irreducibleComponents (I.subscheme) :=
    irreducibleComponent_mem_irreducibleComponents c_y
  have hCv_cl : IsClosed Cv := isClosed_of_mem_irreducibleComponents Cv hCv_mem
  have hCv_op : IsOpen Cv := ((j ≫ ρ).isClopen_component_of_smooth hCv_mem).isOpen
  let U : I.subscheme.Opens := ⟨Cv, hCv_op⟩
  have hU_ci : IsClosedImmersion U.ι := ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hCv_cl⟩⟩
  have : Nonempty U := ⟨⟨c_y, mem_irreducibleComponent⟩⟩
  have : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp hCv_mem.1
  have hsm_U : Smooth (U.ι ≫ j ≫ ρ) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ j ≫ ρ)
  have := Smooth.isReduced (U.ι ≫ j ≫ ρ)
  have hU_int : AlgebraicGeometry.IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  have hU_ci_j : IsClosedImmersion (U.ι ≫ j) := inferInstance
  have hU_gen_ht : Order.height (genericPoint U.toScheme) = 1 := by
    let cyU : U.toScheme := ⟨c_y, mem_irreducibleComponent⟩
    have hcyU_ht : Order.height cyU = 1 := by
      rw [← (j ≫ ρ).height_eq_of_isOpenImmersion U.ι cyU]
      exact hc1
    have hle_cy_gen : cyU ≤ genericPoint U.toScheme := genericPoint_specializes cyU
    have hge1 : (1 : ℕ∞) ≤ Order.height (genericPoint U.toScheme) :=
      hcyU_ht ▸ Order.height_mono hle_cy_gen
    have hle1 : Order.height (genericPoint U.toScheme) ≤ 1 := by
      rw [← (j ≫ ρ).height_eq_of_isOpenImmersion U.ι (genericPoint U.toScheme)]
      have hle_dim : (Order.height (U.ι (genericPoint U.toScheme)) : WithBot ℕ∞) ≤
          (topologicalKrullDim I.subscheme : WithBot ℕ∞) := by
        rw [Scheme.topologicalKrullDim_eq, krullDim_eq_iSup_height]
        exact le_iSup (fun x : I.subscheme => (Order.height x : WithBot ℕ∞))
          (U.ι (genericPoint U.toScheme))
      exact WithBot.coe_le_coe.mp (hle_dim.trans (by exact_mod_cast hdim_j))
    exact le_antisymm hle1 hge1
  let yU : Y := (U.ι ≫ j) (genericPoint U.toScheme)
  have hyU_ht : Order.height yU = 1 := by
    change Order.height ((U.ι ≫ j) (genericPoint U.toScheme)) = 1
    rw [(U.ι ≫ j).height_of_isClosedImmersion, hU_gen_ht]
  have hyU_eq_y : yU = y := by
    have h1 : y ∈ closure ({yU} : Set Y) := by
      have hsp : (U.ι ≫ j) (genericPoint U.toScheme) ⤳ y := by
        have h2 : genericPoint U.toScheme ⤳ (⟨c_y, mem_irreducibleComponent⟩ : U.toScheme) :=
          genericPoint_specializes _
        have h3 : (U.ι ≫ j) (genericPoint U.toScheme) ⤳ (U.ι ≫ j) ⟨c_y, mem_irreducibleComponent⟩ :=
          h2.map (U.ι ≫ j).continuous
        have h4 : (U.ι ≫ j) ⟨c_y, mem_irreducibleComponent⟩ = y := hc_y
        rwa [h4] at h3
      exact specializes_iff_mem_closure.mp hsp
    exact (height_one_eq_of_mem_closure ρ hyU_ht hy h1).symm
  have hyU_cl : closure ({yU} : Set Y) = Set.range (U.ι ≫ j) := by
    have he := (genericPoint_spec U.toScheme).image (U.ι ≫ j).continuous
    rw [Set.image_univ, (U.ι ≫ j).isClosedMap.isClosed_range.closure_eq] at he
    exact he
  have hrng_U : Set.range (U.ι ≫ j) = Set.range (incl y) := by
    rw [← hyU_cl, hyU_eq_y, locus_range y]
  have hker_U_eq : (U.ι ≫ j).ker = (incl y).ker := hker_eq_of_range hrng_U
  let e : U.toScheme ⟶ locus y := IsClosedImmersion.lift (incl y) (U.ι ≫ j) hker_U_eq.symm.le
  have he_comp : e ≫ incl y = U.ι ≫ j := IsClosedImmersion.lift_fac (incl y) (U.ι ≫ j) hker_U_eq.symm.le
  have : IsClosedImmersion e := by
    have : IsClosedImmersion (e ≫ (incl y)) := by rw [he_comp]; infer_instance
    exact IsClosedImmersion.of_comp e (incl y)
  have he_dom : IsDominant e := by
    have he_gen : e (genericPoint U.toScheme) = genericPoint (locus y) := by
      apply (incl y).isEmbedding.injective
      change (e ≫ (incl y)) (genericPoint U.toScheme) = incl y (genericPoint (locus y))
      rw [he_comp, locus_generic]
      exact hyU_eq_y
    have hcl_e : closure (Set.range e) = Set.univ := by
      have hsub : closure ({e (genericPoint U.toScheme)} : Set (locus y)) ⊆ closure (Set.range e) :=
        closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
      rw [he_gen, (genericPoint_spec (locus y))] at hsub
      exact Set.eq_univ_of_univ_subset hsub
    exact ⟨dense_iff_closure_eq.mpr hcl_e⟩
  have he_surj : AlgebraicGeometry.Surjective e :=
    surjective_of_isDominant_of_isClosed_range e e.isClosedMap.isClosed_range
  have : IsIso e := isIso_of_isClosedImmersion_of_surjective e
  have hsm_e : Smooth (e ≫ (incl y ≫ ρ)) := by
    rw [← Category.assoc, he_comp]
    exact hsm_U
  have hsm_inv : Smooth (inv e ≫ (e ≫ (incl y ≫ ρ))) := inferInstance
  rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at hsm_inv
  exact hsm_inv

/-- For a very ample line bundle `A` on `Y` and a closed point `p ∈ Y`, if `M : Y.Line`
satisfies `weight M y = 0` on every smooth height-1 curve `y ∈ Y`, then
`intersection ρ dy M A = 0`. -/
private theorem contraction_veryAmple_intersection_zero {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] (dy : topologicalKrullDim Y = 2)
    {p : Y} (hp_cl : IsClosed ({p} : Set Y)) {A : Y.Line} (ha : A.IsVeryAmple ρ)
    {M : Y.Line} (hM : ∀ y : Y, Order.height y = 1 → Smooth (incl y ≫ ρ) → weight M y = 0) :
    intersection ρ dy M A = 0 := by
  open AlgebraicGeometry.Scheme.IdealSheafData in
  classical
  have := IsProjective.isProper ρ
  have h_snc0 : ρ.SNC (fun _ : Empty => (⊤ : Y.IdealSheafData)) := Scheme.Hom.snc_empty.mpr inferInstance
  obtain ⟨ι, _, u, hu, _⟩ := LineBundle.isVeryAmple_iff.mp ha
  let _ := Fintype.ofFinite ι
  have hjet : ∀ y : Y, ρ.JetSeparatesAt y u := hu.hasCoords.jetSeparatesAt ρ
  obtain ⟨i₀, hi₀⟩ := hu.hasCoords.exists_isUnit p
  have hbert : ∀ᶠ c in generalCoefficients ι K,
      ∃ I : Y.IdealSheafData,
        (∀ y : Y, I.stalk y = Ideal.span {(0 + ∑ i, ρ.spCoord (c i) * u i) y}) ∧
        ∀ y ∈ ({p} : Set Y)ᶜ, ρ.SNCAt y (Option.elim · I (fun _ : Empty => (⊤ : Y.IdealSheafData))) :=
    ρ.bertiniOn hp_cl.isOpen_compl (fun y _ => h_snc0.sncAt y) (LineBundle.reg_zero A) hu.reg (fun y _ => hjet y)
  have hunit_p : ∀ᶠ c in generalCoefficients ι K,
      IsUnit ((0 + ∑ i, ρ.spCoord (c i) * u i) p) :=
    ρ.eventually_isUnit_sum 0 ⟨i₀, hi₀⟩
  obtain ⟨c, ⟨I, hI_stalk, hI_snc⟩, hc_unit⟩ := (hbert.and hunit_p).exists
  let sA : Y.Raw := ∑ i, ρ.spCoord (c i) * u i
  have hsA_eq : (0 : Y.Raw) + sA = sA := zero_add sA
  have hsA_reg : A.Reg sA := ρ.reg_sum_spCoord hu.reg c
  have hsA_unit_p : IsUnit (sA p) := hsA_eq ▸ hc_unit
  have hsA_ne : sA ≠ 0 := fun h0 => hsA_unit_p.ne_zero (by rw [h0]; exact Pi.zero_apply _)
  have hI_stalk' : ∀ y : Y, I.stalk y = Ideal.span {sA y} := fun y => by
    rw [hI_stalk y, zero_add]
  have hSNC : ρ.SNC (Option.elim · I (fun _ : Empty => (⊤ : Y.IdealSheafData))) := by
    rw [Scheme.Hom.snc_iff]
    intro y
    by_cases hyp : y = p
    · subst hyp
      have hnot_supp : y ∉ I.support :=
        I.mem_support_iff_stalk_ne_top.not.mpr
          (not_not.mpr (by rw [hI_stalk' y]; exact Ideal.span_singleton_eq_top.mpr hsA_unit_p))
      exact (h_snc0.sncAt y).option_of_inactive hnot_supp
    · exact hI_snc y hyp
  obtain ⟨P, hP⟩ := effective_prime_presentation ρ dy hsA_reg hsA_ne
  rw [intersection_comm, intersection_eq_of_presentation ρ dy P M]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy_ht : Order.height y = 1 := P.prime y hy
  have hy_not_unit : ¬ IsUnit (sA y) := (hP y hy_ht).1.mp hy
  have hy_supp : y ∈ I.support :=
    I.mem_support_iff_stalk_ne_top.mpr (by
      rw [hI_stalk' y]; exact mt Ideal.span_singleton_eq_top.mp hy_not_unit)
  have hsm_y : Smooth (incl y ≫ ρ) :=
    snc_avoiding_p_smooth_prime ρ dy hSNC hsA_reg hsA_ne hI_stalk' hy_ht hy_supp
  simp [hM y hy_ht hsm_y]

/-- A Castelnuovo contraction strictly decreases the Picard rank `Module.finrank ℝ (NOne X)`. -/
theorem contraction_nOne_finrank_lt {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [Smooth π]
    [IsProjective ρ] [Smooth ρ] (dx : topologicalKrullDim X = 2)
    (dy : topologicalKrullDim Y = 2) (s : X ⟶ Y) [IsProper s] (hs : s ≫ ρ = π)
    (hb : Birat s)
    {x : X} (hx : Order.height x = 1) (hneg : intersection π dx (primeLine x) (primeLine x) < 0)
    {p : Y} (hp_cl : IsClosed {p}) (hD : (⇑s) ⁻¹' {p} = closure {x})
    (hiso : ∀ z, z ∉ closure {x} → s z ∈ isoLocus s) :
    Module.finrank ℝ (NOne Y) < Module.finrank ℝ (NOne X) := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have hdom : IsDominant s := hb.isDominant
  have hneg_wt : weight (primeLine x) x < 0 := by
    rw [← intersection_prime π dx hx (primeLine x)]
    exact hneg
  have hpull_data (L : X.Line) :
      ∃ M : Y.Line, ∃ n : ℤ, (s.lineMap M * (primeLine x) ^ n).Isomorphic L :=
    contraction_picard π ρ dx dy s hs hx hiso L
  have hcancel_exp : ∀ (D : Y.Line) (k : ℤ),
      (s.lineMap D * (primeLine x) ^ k).Isomorphic 1 → D.Isomorphic 1 := by
    intro D k hDk
    have hk0 : k = 0 := by
      have hwt0 : weight (s.lineMap D) x = 0 :=
        weight_contracted π hx ρ s D (fun a b =>
          (hD.ge ((locus_range x).le (mem_range_self a))).trans
            (hD.ge ((locus_range x).le (mem_range_self b))).symm)
      have hwt1 : weight (s.lineMap D * (primeLine x) ^ k) x = weight (1 : X.Line) x :=
        weight_congr_prime π hx hDk
      have h1_wt : weight (1 : X.Line) x = 0 := by
        have := weight_mul_prime π hx (1 : X.Line) 1
        rw [one_mul] at this; omega
      rw [weight_mul_prime π hx (s.lineMap D) ((primeLine x) ^ k),
        weight_zpow_prime π hx (primeLine x) k, hwt0, zero_add, h1_wt] at hwt1
      by_contra hne
      exact hneg_wt.ne ((mul_eq_zero.mp hwt1).resolve_left hne)
    rw [hk0, zpow_zero, mul_one] at hDk
    have hDk' : (s.lineMap D).Isomorphic (s.lineMap 1) :=
      hDk.trans ⟨1, by rw [map_one (principal X.𝒪), one_mul, map_one]⟩
    exact birat_picard_injective s ρ dy hb hDk'
  let M_of (L : X.Line) : Y.Line := (hpull_data L).choose
  have hM_of (L : X.Line) : ∃ n : ℤ, (s.lineMap (M_of L) * (primeLine x) ^ n).Isomorphic L :=
    (hpull_data L).choose_spec
  have hnum_iso {L₁ L₂ : Y.Line} (h : L₁.Isomorphic L₂) :
      DML.HodgeIndex.numClass L₁ = DML.HodgeIndex.numClass L₂ := by
    apply Subtype.ext
    funext t
    have := t.integral
    have := t.closed
    have := IsProjective.of_isClosedImmersion t.i
    have := IsProjective.comp t.i ρ
    change (degree (t.i.lineMap L₁) : ℝ) = (degree (t.i.lineMap L₂) : ℝ)
    exact_mod_cast degree_congr (t.i ≫ ρ) t.dim (h.pull t.i)
  have hnum_mul (L₁ L₂ : Y.Line) :
      DML.HodgeIndex.numClass (L₁ * L₂) =
        DML.HodgeIndex.numClass L₁ + DML.HodgeIndex.numClass L₂ :=
    Subtype.ext (degrees_mul ρ L₁ L₂)
  have hM_uniq (L : X.Line) (M : Y.Line) (n₁ n₂ : ℤ)
      (h₁ : (s.lineMap (M_of L) * (primeLine x) ^ n₁).Isomorphic L)
      (h₂ : (s.lineMap M * (primeLine x) ^ n₂).Isomorphic L) :
      DML.HodgeIndex.numClass (M_of L) = DML.HodgeIndex.numClass M := by
    have hquot : (s.lineMap (M_of L / M) * (primeLine x) ^ (n₁ - n₂)).Isomorphic 1 := by
      have h1 : (s.lineMap (M_of L) * (primeLine x) ^ n₁).Isomorphic
          (s.lineMap M * (primeLine x) ^ n₂) := h₁.trans h₂.symm
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := (LineBundle.Isomorphic.refl (s.lineMap M * (primeLine x) ^ n₂)).inv
      refine ⟨u * v, ?_⟩
      rw [map_mul, map_div, zpow_sub, div_eq_mul_inv]
      calc (principal X.𝒪) u * (principal X.𝒪) v *
            ((s.lineMap (M_of L) * (s.lineMap M)⁻¹) * ((primeLine x) ^ n₁ * (primeLine x ^ n₂)⁻¹))
          = ((principal X.𝒪) u * (s.lineMap (M_of L) * (primeLine x) ^ n₁)) *
              ((principal X.𝒪) v * ((s.lineMap M)⁻¹ * (primeLine x ^ n₂)⁻¹)) := by ac_rfl
        _ = ((principal X.𝒪) u * (s.lineMap (M_of L) * (primeLine x) ^ n₁)) *
              ((principal X.𝒪) v * (s.lineMap M * (primeLine x) ^ n₂)⁻¹) := by rw [mul_inv]
        _ = (s.lineMap M * (primeLine x) ^ n₂) * (s.lineMap M * (primeLine x) ^ n₂)⁻¹ := by
              rw [hu, hv]
        _ = 1 := mul_inv_cancel _
    have hisoD : (M_of L / M).Isomorphic 1 := hcancel_exp _ _ hquot
    have hM_iso : (M_of L).Isomorphic M := by
      obtain ⟨u, hu⟩ := hisoD.mul (LineBundle.Isomorphic.refl M)
      refine ⟨u, ?_⟩
      rw [div_mul_cancel, one_mul] at hu
      exact hu
    exact hnum_iso hM_iso
  have hM_add (L₁ L₂ : X.Line) :
      DML.HodgeIndex.numClass (M_of (L₁ * L₂)) =
        DML.HodgeIndex.numClass (M_of L₁) + DML.HodgeIndex.numClass (M_of L₂) := by
    obtain ⟨n₁, hn₁⟩ := hM_of L₁
    obtain ⟨n₂, hn₂⟩ := hM_of L₂
    obtain ⟨n₃, hn₃⟩ := hM_of (L₁ * L₂)
    have hprod : (s.lineMap (M_of L₁ * M_of L₂) * (primeLine x) ^ (n₁ + n₂)).Isomorphic (L₁ * L₂) := by
      rw [map_mul, zpow_add]
      obtain ⟨u₁, hu₁⟩ := hn₁
      obtain ⟨u₂, hu₂⟩ := hn₂
      refine ⟨u₁ * u₂, ?_⟩
      rw [map_mul]
      calc (principal X.𝒪) u₁ * (principal X.𝒪) u₂ *
            (s.lineMap (M_of L₁) * s.lineMap (M_of L₂) * ((primeLine x) ^ n₁ * (primeLine x) ^ n₂))
          = ((principal X.𝒪) u₁ * (s.lineMap (M_of L₁) * (primeLine x) ^ n₁)) *
              ((principal X.𝒪) u₂ * (s.lineMap (M_of L₂) * (primeLine x) ^ n₂)) := by ac_rfl
        _ = L₁ * L₂ := by rw [hu₁, hu₂]
    have hu1 := hM_uniq (L₁ * L₂) (M_of L₁ * M_of L₂) n₃ (n₁ + n₂) hn₃ hprod
    rw [hu1, hnum_mul]
  have hsmooth_wt_zero {L : X.Line} (hL : degrees L = 0) {M : Y.Line} {n : ℤ}
      (hn : (s.lineMap M * (primeLine x) ^ n).Isomorphic L)
      {y : Y} (hy : Order.height y = 1) (hsm_y : Smooth (incl y ≫ ρ)) :
      weight M y = 0 := by
    obtain ⟨z, hz_ht, hz_not, hfp_eq⟩ :=
      contraction_smooth_weight_eq π ρ dy s hs hb hp_cl hD hiso (M := M) hy hsm_y
    have hLz : weight L z = 0 := by
      have h1 : degrees L (primeTest z hz_ht) = 0 := congrFun hL (primeTest z hz_ht)
      change (degree ((primeTest z hz_ht).i.lineMap L) : ℝ) = 0 at h1
      rw [degree_test_eq_weight π (primeTest z hz_ht) hz_ht (locus_range z)] at h1
      exact_mod_cast h1
    have hLx : weight L x = 0 := by
      have h1 : degrees L (primeTest x hx) = 0 := congrFun hL (primeTest x hx)
      change (degree ((primeTest x hx).i.lineMap L) : ℝ) = 0 at h1
      rw [degree_test_eq_weight π (primeTest x hx) hx (locus_range x)] at h1
      exact_mod_cast h1
    have hn0 : n = 0 := by
      have hwt_x : weight (s.lineMap M * (primeLine x) ^ n) x = weight L x :=
        weight_congr_prime π hx hn
      have hsMx : weight (s.lineMap M) x = 0 :=
        weight_contracted π hx ρ s M (fun a b =>
          (hD.ge ((locus_range x).le (mem_range_self a))).trans
            (hD.ge ((locus_range x).le (mem_range_self b))).symm)
      rw [weight_mul_prime π hx (s.lineMap M) ((primeLine x) ^ n),
        weight_zpow_prime π hx (primeLine x) n, hsMx, zero_add, hLx] at hwt_x
      by_contra hne
      exact hneg_wt.ne ((mul_eq_zero.mp hwt_x).resolve_left hne)
    rw [hn0, zpow_zero, mul_one] at hn
    rw [← hfp_eq, weight_congr_prime π hz_ht hn, hLz]
  have hM_deg_zero (L : X.Line) (hL : degrees L = 0) :
      DML.HodgeIndex.numClass (M_of L) = 0 := by
    let M := M_of L
    obtain ⟨n, hn⟩ := hM_of L
    obtain ⟨H, hH⟩ := IsProjective.exists_isAmple ρ
    have hwt_all : ∀ y : Y, Order.height y = 1 → weight M y = 0 := by
      intro y hy
      obtain ⟨k₀, _, hHk₀⟩ := hH.exists_isVeryAmple ρ
      obtain ⟨k₁, hHk₁Y, hk₁_ge1⟩ :=
        (((ample_of_very hHk₀).eventually_isVeryAmple_mul (primeLine y) ρ).and
          (Filter.eventually_ge_atTop 1)).exists
      have hk₁_pos : 0 < k₁ := hk₁_ge1
      have hHk₀_pow : ((H ^ k₀) ^ k₁).IsVeryAmple ρ := hHk₀.pow (n := k₁) hk₁_pos
      have hHsum_va : ((H ^ k₀) ^ k₁ * H ^ k₀).IsVeryAmple ρ := hHk₀_pow.mul hHk₀
      have hHYsum_va : ((H ^ k₀) ^ k₁ * primeLine y * H ^ k₀).IsVeryAmple ρ := hHk₁Y.mul hHk₀
      have hint_H : intersection ρ dy M ((H ^ k₀) ^ k₁ * H ^ k₀) = 0 :=
        contraction_veryAmple_intersection_zero ρ dy hp_cl hHsum_va
          (fun y' hy' hsm' => hsmooth_wt_zero hL hn hy' hsm')
      have hint_HY : intersection ρ dy M ((H ^ k₀) ^ k₁ * primeLine y * H ^ k₀) = 0 :=
        contraction_veryAmple_intersection_zero ρ dy hp_cl hHYsum_va
          (fun y' hy' hsm' => hsmooth_wt_zero hL hn hy' hsm')
      have hexp : intersection ρ dy M ((H ^ k₀) ^ k₁ * primeLine y * H ^ k₀) =
          ((k₁ + 1) * (k₀ : ℤ)) * intersection ρ dy M H + intersection ρ dy M (primeLine y) := by
        rw [intersection_mul, intersection_mul,
          ← zpow_natCast (H ^ k₀) k₁, intersection_zpow,
          ← zpow_natCast H k₀, intersection_zpow]
        ring
      have hexpH : intersection ρ dy M ((H ^ k₀) ^ k₁ * H ^ k₀) =
          ((k₁ + 1) * (k₀ : ℤ)) * intersection ρ dy M H := by
        rw [intersection_mul,
          ← zpow_natCast (H ^ k₀) k₁, intersection_zpow,
          ← zpow_natCast H k₀, intersection_zpow]
        ring
      have hprime_eq : intersection ρ dy M (primeLine y) = weight M y := by
        rw [intersection_comm, intersection_prime ρ dy hy M]
      linarith [hexp, hprime_eq, hexpH, hint_H, hint_HY]
    have hdegM : degrees M = 0 := by
      ext t
      have : IrreducibleSpace t.C := test_irreducibleSpace t
      obtain ⟨hy, hrange⟩ := test_generic_height_and_range t
      change (degree (t.i.lineMap M) : ℝ) = 0
      rw [degree_test_eq_weight ρ t hy hrange, hwt_all _ hy, Int.cast_zero]
    exact Subtype.ext hdegM
  have hex_t (t : Test Y) : ∃ F : NOne X →ₗ[ℝ] ℝ,
      ∀ L : X.Line, F (DML.HodgeIndex.numClass L) = degrees (M_of L) t := by
    refine Numerical.extends_linear (degrees_mul π)
      (AddMonoidHom.mk' (fun L => degrees (M_of (Additive.toMul L)) t)
        (fun L₁ L₂ => by
          change degrees (M_of (Additive.toMul L₁ * Additive.toMul L₂)) t =
            degrees (M_of (Additive.toMul L₁)) t + degrees (M_of (Additive.toMul L₂)) t
          exact congrFun (congrArg Subtype.val (hM_add _ _)) t))
      (fun L hL => by
        change degrees (M_of L) t = 0
        exact congrFun (congrArg Subtype.val (hM_deg_zero L hL)) t)
  let Ψ₀ : NOne X →ₗ[ℝ] (Test Y → ℝ) :=
    LinearMap.pi fun t => (hex_t t).choose
  have hΨ₀_deg (L : X.Line) : Ψ₀ (DML.HodgeIndex.numClass L) = degrees (M_of L) := by
    funext t
    exact (hex_t t).choose_spec L
  have hΨ₀_mem : ∀ v : NOne X, Ψ₀ v ∈ NOne Y := by
    intro v
    refine NOne_ind (P := fun v => Ψ₀ v ∈ NOne Y) (fun L => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) v
    change Ψ₀ (DML.HodgeIndex.numClass L) ∈ NOne Y
    rw [hΨ₀_deg L]
    exact (DML.HodgeIndex.numClass (M_of L)).2
  let Ψ : NOne X →ₗ[ℝ] NOne Y :=
    { toFun := fun v => ⟨Ψ₀ v, hΨ₀_mem v⟩
      map_add' := fun a b => Subtype.ext (map_add Ψ₀ a b)
      map_smul' := fun c a => Subtype.ext (map_smul Ψ₀ c a) }
  have hΨ_apply (L : X.Line) : Ψ (DML.HodgeIndex.numClass L) = DML.HodgeIndex.numClass (M_of L) :=
    Subtype.ext (hΨ₀_deg L)
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨v, hv⟩
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨M, rfl⟩ := ha
      refine ⟨DML.HodgeIndex.numClass (s.lineMap M), ?_⟩
      change Ψ (DML.HodgeIndex.numClass (s.lineMap M)) = DML.HodgeIndex.numClass M
      rw [hΨ_apply]
      obtain ⟨n₀, hn₀⟩ := hM_of (s.lineMap M)
      exact hM_uniq (s.lineMap M) M n₀ 0 hn₀ (by rw [zpow_zero, mul_one])
    | zero => exact ⟨0, map_zero Ψ⟩
    | add a b _ _ iha ihb =>
      obtain ⟨x₁, hx₁⟩ := iha
      obtain ⟨x₂, hx₂⟩ := ihb
      exact ⟨x₁ + x₂, Subtype.ext (by
        change Ψ₀ (x₁ + x₂) = a + b
        rw [map_add]
        exact congrArg₂ (· + ·) (congrArg Subtype.val hx₁) (congrArg Subtype.val hx₂))⟩
    | smul c a _ iha =>
      obtain ⟨x₁, hx₁⟩ := iha
      exact ⟨c • x₁, Subtype.ext (by
        change Ψ₀ (c • x₁) = c • a
        rw [map_smul]
        exact congrArg (c • ·) (congrArg Subtype.val hx₁))⟩
  have hΨ_primeline : Ψ (DML.HodgeIndex.numClass (primeLine x)) = 0 := by
    rw [hΨ_apply]
    obtain ⟨n, hn⟩ := hM_of (primeLine x)
    have hn1 : n = 1 := by
      have hwt_x : weight (s.lineMap (M_of (primeLine x)) * (primeLine x) ^ n) x =
          weight (primeLine x) x := weight_congr_prime π hx hn
      have hsMx : weight (s.lineMap (M_of (primeLine x))) x = 0 :=
        weight_contracted π hx ρ s (M_of (primeLine x)) (fun a b =>
          (hD.ge ((locus_range x).le (mem_range_self a))).trans
            (hD.ge ((locus_range x).le (mem_range_self b))).symm)
      rw [weight_mul_prime π hx (s.lineMap (M_of (primeLine x))) ((primeLine x) ^ n),
        weight_zpow_prime π hx (primeLine x) n, hsMx, zero_add] at hwt_x
      nlinarith
    rw [hn1, zpow_one] at hn
    have h1_iso : (s.lineMap (M_of (primeLine x))).Isomorphic 1 := by
      have h := hn.mul (LineBundle.Isomorphic.refl (primeLine x)⁻¹)
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using h
    have hM_iso : (M_of (primeLine x)).Isomorphic 1 :=
      birat_picard_injective s ρ dy hb
        (h1_iso.trans ⟨1, by rw [map_one (principal X.𝒪), one_mul, map_one]⟩)
    rw [hnum_iso hM_iso]
    refine Subtype.ext ?_
    funext t
    have := t.integral
    have := t.closed
    have := IsProjective.of_isClosedImmersion t.i
    have := IsProjective.comp t.i ρ
    change (degree (t.i.lineMap 1) : ℝ) = 0
    rw [show t.i.lineMap 1 = 1 from map_one t.i.lineMap, degree_one (t.i ≫ ρ) t.dim]
    exact Int.cast_zero
  have hprime_ne : DML.HodgeIndex.numClass (primeLine x) ≠ 0 := by
    intro h0
    have h1 := intersectionBilinear_numClass π dx (primeLine x) (primeLine x)
    change intersectionBilinear π dx (DML.HodgeIndex.numClass (primeLine x))
        (DML.HodgeIndex.numClass (primeLine x)) =
      (intersection π dx (primeLine x) (primeLine x) : ℝ) at h1
    rw [h0, map_zero] at h1
    have hneg1 : (intersection π dx (primeLine x) (primeLine x) : ℝ) < 0 := by
      exact_mod_cast hneg
    linarith
  have : FiniteDimensional ℝ (NOne X) := nOne_finite (π := π)
  have : FiniteDimensional ℝ (NOne Y) := nOne_finite (π := ρ)
  have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrange : Module.finrank ℝ (LinearMap.range Ψ) = Module.finrank ℝ (NOne Y) := by
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Ψ) := by
    have : Nontrivial (LinearMap.ker Ψ) :=
      ⟨⟨⟨DML.HodgeIndex.numClass (primeLine x), hΨ_primeline⟩, 0,
        fun h => hprime_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos (R := ℝ) (M := LinearMap.ker Ψ)
  omega

/-- A Castelnuovo contraction of a smooth rational `(-1)`-curve `x` on `X` to a smooth
projective surface `Y` over an algebraically closed field `K`. -/
structure CastelnuovoContraction {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (x : X) where
  Y : Scheme.{0}
  integralY : AlgebraicGeometry.IsIntegral Y
  ρ : Y ⟶ Sp K
  projρ : IsProjective ρ
  smoothρ : Smooth ρ
  geomIntρ : GeometricallyIntegral ρ
  dimY : topologicalKrullDim Y = 2
  s : X ⟶ Y
  proj_s : IsProjective s
  s_over : s ≫ ρ = π
  birat : Birat s
  p : Y
  closed_p : IsClosed ({p} : Set Y)
  fibre_p : (⇑s) ⁻¹' {p} = closure ({x} : Set X)
  iso_outside : ∀ z : X, z ∉ closure ({x} : Set X) → s z ∈ isoLocus s

attribute [instance] CastelnuovoContraction.integralY CastelnuovoContraction.projρ
  CastelnuovoContraction.smoothρ CastelnuovoContraction.geomIntρ CastelnuovoContraction.proj_s

/-- Every Castelnuovo contraction strictly decreases the Picard rank `Module.finrank ℝ (NOne X)`. -/
theorem CastelnuovoContraction.nOne_finrank_lt {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {dim : topologicalKrullDim X = 2} {x : X} (hx : IsMinusOneCurve π dim x)
    (C : CastelnuovoContraction π dim x) :
    Module.finrank ℝ (NOne C.Y) < Module.finrank ℝ (NOne X) := by
  have := IsProjective.isProper π
  have := IsProjective.isProper C.ρ
  have := C.proj_s.isProper
  exact contraction_nOne_finrank_lt π C.ρ dim C.dimY C.s C.s_over C.birat
    hx.1 (by rw [hx.2.1]; decide) C.closed_p C.fibre_p C.iso_outside

/-- Castelnuovo descent for an expanding finite dominant endomorphism (`1 < coverDegree f`):
some positive iterate descends to a finite dominant endomorphism of `C.Y` of the same
cover degree, and `FieldDML` on `C.Y` lifts to `FieldDML` on `X`. -/
theorem castelnuovo_descent_finite {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f)
    {x : X} (hx : IsMinusOneCurve π dim x)
    (C : CastelnuovoContraction π dim x) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : C.Y ⟶ C.Y, g ≫ C.ρ = C.ρ ∧
      morphismIterate f n ≫ C.s = C.s ≫ g ∧
      IsFinite g ∧ IsDominant g ∧
      (∀ (hgdom : IsDominant g),
        @coverDegree C.Y C.Y _ _ g hgdom =
          @coverDegree X X _ _ (morphismIterate f n) (iterate_dominant f n)) ∧
      ∀ hg : g ≫ C.ρ = C.ρ, FieldDML C.ρ g hg → FieldDML π f hf := by
  have := IsProjective.isProper π
  have hflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  have := IsProjective.isProper C.ρ
  have := C.proj_s.isProper
  have := C.birat.isDominant
  have hneg : x ∈ NegativePrime X := hx.mem_negativePrime
  obtain ⟨n, hn, hret, g, hg, hcomm, hgfin, hgdom, hgp, hDML⟩ :=
    negative_contraction π dim f hf hdeg C.ρ C.dimY C.s C.s_over C.birat
      hneg C.closed_p C.fibre_p C.iso_outside
  have := (finite_flat_iterate f n).1
  have := hgfin
  have := hgdom
  have := iterate_dominant f n
  have hbij_gen : Function.Bijective (C.s.mapOs (genericPoint X)) := by
    have hgen_not : genericPoint X ∉ closure ({x} : Set X) := by
      intro hmem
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
  exact ⟨n, hn, g, hg, hcomm, hgfin, hgdom, fun _ => hdeg_eq, hDML⟩

/-- Polarized Castelnuovo descent: wraps `polarized_contraction`, `CastelnuovoContraction.nOne_finrank_lt`,
and `coverDegree_eq_of_birat_semiconj`. -/
theorem castelnuovo_descent_polarized {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] (hf_dom : IsDominant f) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H ^ d))
    {x : X} (hx : IsMinusOneCurve π dim x)
    (C : CastelnuovoContraction π dim x) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : C.Y ⟶ C.Y, g ≫ C.ρ = C.ρ ∧
      morphismIterate f n ≫ C.s = C.s ≫ g ∧
      IsFinite g ∧ IsDominant g ∧
      (∀ (hgdom : IsDominant g), 1 < @coverDegree C.Y C.Y _ _ g hgdom) ∧
      (∀ (hgdom : IsDominant g),
        @coverDegree C.Y C.Y _ _ g hgdom =
          @coverDegree X X _ _ (morphismIterate f n) (iterate_dominant f n)) ∧
      Module.finrank ℝ (NOne C.Y) < Module.finrank ℝ (NOne X) ∧
      (∃ (M : C.Y.Line) (a : ℤ), (C.s.lineMap M).Isomorphic (H * (primeLine x) ^ a) ∧
        (g.lineMap M).Isomorphic (M ^ (d ^ n))) ∧
      ∀ hg : g ≫ C.ρ = C.ρ, FieldDML C.ρ g hg → FieldDML π f hf := by
  have := IsProjective.isProper π
  have hflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsProjective.isProper C.ρ
  have := C.proj_s.isProper
  have := C.birat.isDominant
  obtain ⟨n, hn, g, hg, hcomm, hgfin, hgdom, hgp, ⟨M, a, hM, hMpol⟩, hDML⟩ :=
    polarized_contraction π dim f hf ha hd hp C.ρ C.dimY C.s C.s_over C.birat
      hx.mem_negativePrime C.closed_p C.fibre_p C.iso_outside
  have := (finite_flat_iterate f n).1
  have := (finite_flat_iterate f n).2
  have := hgfin
  have := hgdom
  have := iterate_dominant f n
  have := hf_dom
  have hgen_not : genericPoint X ∉ closure ({x} : Set X) := by
    intro hmem
    have hxe : x = genericPoint X :=
      ((show x ⤳ genericPoint X from specializes_iff_mem_closure.mpr hmem).antisymm
        (genericPoint_specializes x)).eq
    have hgen2 : Order.height (genericPoint X) = 2 :=
      WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
        (fun u => genericPoint_specializes u)).symm.trans dim)
    exact (by decide : (2 : ℕ∞) ≠ 1) (hgen2.symm.trans (hxe ▸ hx.1))
  have hbij_gen : Function.Bijective (C.s.mapOs (genericPoint X)) :=
    (isoLocus_bijective_and_height π C.ρ C.s C.s_over (C.iso_outside _ hgen_not)).1
  have hdeg_eq : @coverDegree C.Y C.Y _ _ g hgdom =
      @coverDegree X X _ _ (morphismIterate f n) (iterate_dominant f n) :=
    (coverDegree_eq_of_birat_semiconj C.s hbij_gen (morphismIterate f n) g hcomm).symm
  have hgt1 : 1 < @coverDegree C.Y C.Y _ _ g hgdom := by
    have hdeg_f : 1 < @coverDegree X X _ _ f hf_dom := expanding_degree π f hf dim ha hd hp
    have h1 : @coverDegree X X _ _ (morphismIterate f n) (iterate_dominant f n) =
        @coverDegree X X _ _ f hf_dom ^ n := degree_iterate f n
    change 1 < @coverDegree C.Y C.Y _ _ g hgdom
    rw [hdeg_eq, h1]
    exact one_lt_pow₀ hdeg_f hn.ne'
  exact ⟨n, hn, g, hg, hcomm, hgfin, hgdom, fun _ => hgt1, fun _ => hdeg_eq, C.nOne_finrank_lt hx,
    ⟨M, a, hM, hMpol⟩, hDML⟩

/-- PCF is preserved under iteration (`cor:pcfall`, `main.tex` lines 2180–2187). -/
theorem isPCF_iterate {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (_hf : f ≫ π = π) (hpcf : IsPCF f) (n : ℕ) :
    IsPCF (morphismIterate f n) := by
  classical
  have := IsProjective.isProper π
  have hf_etale_step : ∀ (k : ℕ) (z : X),
      (∀ i < k, f.EtaleAt ((⇑f)^[i] z)) → (morphismIterate f k).EtaleAt z := by
    intro k
    induction k with
    | zero =>
      intro z _
      exact Scheme.Hom.etale_iff_forall_etaleAt.mp (inferInstance : Etale (𝟙 X)) z
    | succ k ih =>
      intro z hall
      have hk_et : (morphismIterate f k).EtaleAt z :=
        ih z fun i hi => hall i (Nat.lt_succ_of_lt hi)
      have hf_et : f.EtaleAt ((morphismIterate f k) z) := by
        rw [DML.iterate_apply f k z]
        exact hall k (Nat.lt_succ_self k)
      change (morphismIterate f k ≫ f).EtaleAt z
      exact hk_et.comp hf_et
  intro x hx
  have hex_w : ∃ i < n, (⇑f)^[i] x ∈ primes f := by
    by_contra hall
    push Not at hall
    apply hx.2
    refine hf_etale_step n x fun i hi => ?_
    by_contra hnet
    exact hall i hi ⟨(height_iterate π f x i).trans hx.1, hnet⟩
  obtain ⟨i, hi, hwi⟩ := hex_w
  let w := (⇑f)^[i] x
  obtain ⟨a, b, hab, hfb⟩ := hpcf w hwi
  let p := b - a
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hab
  let u := (⇑f)^[a] w
  have hpu : (⇑f)^[p] u = u := by
    change (⇑f)^[b - a] ((⇑f)^[a] w) = (⇑f)^[a] w
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, hfb]
  let orbFin : Finset X := (Finset.range b).image (fun k => (⇑f)^[k] w)
  have horb_mem : ∀ k : ℕ, (⇑f)^[k] w ∈ (orbFin : Set X) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < b
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      · have hstep : (⇑f)^[k] w = (⇑f)^[k - p] w := by
          have h1 : k = (k - p - a) + p + a := by omega
          calc (⇑f)^[k] w = (⇑f)^[(k - p - a) + p + a] w := congrArg (fun m => (⇑f)^[m] w) h1
            _ = (⇑f)^[k - p - a] ((⇑f)^[p] ((⇑f)^[a] w)) := by
                rw [Function.iterate_add_apply, Function.iterate_add_apply]
            _ = (⇑f)^[k - p - a] ((⇑f)^[p] u) := rfl
            _ = (⇑f)^[k - p - a] u := by rw [hpu]
            _ = (⇑f)^[k - p - a] ((⇑f)^[a] w) := rfl
            _ = (⇑f)^[k - p] w := by
                rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hstep]
        exact ih (k - p) (by omega)
  have horb_fwd : ∀ y, y ∈ (orbFin : Set X) → f y ∈ (orbFin : Set X) := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [← Function.iterate_succ_apply' f k w]
    exact horb_mem (k + 1)
  let g := morphismIterate f i
  have hflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  have : IsFinite g := (finite_flat_iterate f i).1
  have : IsDominant g := iterate_dominant f i
  let S : Set X := ⋃ y ∈ orbFin, (⇑g) ⁻¹' {y}
  have hS_fin : S.Finite :=
    orbFin.finite_toSet.biUnion fun y _ => g.finite_preimage_singleton y
  have hxS : x ∈ S := by
    refine mem_iUnion₂.mpr ⟨w, horb_mem 0, ?_⟩
    change g x = w
    rw [DML.iterate_apply f i x]
  have hS_fwd : ∀ z ∈ S, f z ∈ S := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨f y, horb_fwd y hy, ?_⟩
    change g (f z) = f y
    rw [DML.iterate_apply f i (f z), ← Function.iterate_succ_apply f i z,
      Function.iterate_succ_apply' f i z, ← DML.iterate_apply f i z]
    exact congrArg f (Set.mem_singleton_iff.mp hzy)
  let SF := hS_fin.toFinset
  have hSF_mem : ∀ k : ℕ, (⇑f)^[k] x ∈ SF := fun k => by
    rw [Set.Finite.mem_toFinset]
    induction k with
    | zero => exact hxS
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hS_fwd _ ih
  let φ : Fin (SF.card + 1) → SF := fun r => ⟨(⇑f)^[n * r.val] x, hSF_mem (n * r.val)⟩
  have hcard : Fintype.card SF < Fintype.card (Fin (SF.card + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨r₁, r₂, hrne, hreq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hval : (⇑f)^[n * r₁.val] x = (⇑f)^[n * r₂.val] x := congrArg Subtype.val hreq
  have hiter_eq (m : ℕ) : (⇑(morphismIterate f n))^[m] x = (⇑f)^[n * m] x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, DML.iterate_apply f n, Nat.mul_succ,
        add_comm (n * m) n]
      exact (Function.iterate_add_apply f n (n * m) x).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with hlt | hlt
  · refine ⟨r₁.val, r₂.val, hlt, ?_⟩
    rw [hiter_eq, hiter_eq, hval]
  · refine ⟨r₂.val, r₁.val, hlt, ?_⟩
    rw [hiter_eq, hiter_eq, hval.symm]

/-- PCF is preserved under Castelnuovo contraction (`cor:pcfall`, `main.tex` lines 2180–2187). -/
theorem isPCF_of_castelnuovo_contraction {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hpcf : IsPCF f)
    {x : X} (_hx : IsMinusOneCurve π dim x)
    (C : CastelnuovoContraction π dim x)
    {n : ℕ} (_hn : 0 < n) (_hinv : (⇑(morphismIterate f n)) ⁻¹' {x} = {x})
    (g : C.Y ⟶ C.Y) (_hg : g ≫ C.ρ = C.ρ)
    (hcomm : morphismIterate f n ≫ C.s = C.s ≫ g)
    (hgp : (⇑g) ⁻¹' {C.p} = {C.p}) :
    IsPCF g := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper C.ρ
  have := C.proj_s.isProper
  have hFn_pcf : IsPCF (morphismIterate f n) := isPCF_iterate π dim f hf hpcf n
  have hsurj_s : AlgebraicGeometry.Surjective C.s := C.birat.surjective
  have hgp_prod : ∀ y : C.Y, Order.height y = 1 → g y ≠ C.p := fun y hy hEq => by
    have hp_ht : Order.height C.p = 0 := Order.height_eq_zero.mpr fun w hw =>
      le_of_eq (Set.mem_singleton_iff.mp (C.closed_p.closure_eq ▸
        (specializes_iff_mem_closure.mp hw : w ∈ closure {C.p}))).symm
    have hyp : y = C.p := Set.mem_singleton_iff.mp (hgp.symm ▸ hEq)
    exact (by decide : (1 : ℕ∞) ≠ 0) (hy.symm.trans (hyp ▸ hp_ht))
  have hcomm_iter : ∀ (m : ℕ) (z : X),
      C.s ((⇑(morphismIterate f n))^[m] z) = (⇑g)^[m] (C.s z) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        ← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  intro y hy
  by_cases hyp : y = C.p
  · subst hyp
    refine ⟨1, 2, by decide, ?_⟩
    have hgp_apply : g C.p = C.p := by
      obtain ⟨z, hz⟩ := hsurj_s.surj C.p
      rw [← hz, ← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]
      have hflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
        rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
      have hFn_cl : (⇑(morphismIterate f n)) '' closure ({x} : Set X) ⊆ closure ({x} : Set X) := by
        have hfx : (morphismIterate f n) x = x := by
          have : x ∈ (⇑(morphismIterate f n)) ⁻¹' {x} := by
            rw [_hinv]; exact Set.mem_singleton x
          exact Set.mem_singleton_iff.mp this
        have hsub : ({x} : Set X) ⊆ (⇑(morphismIterate f n)) ⁻¹' closure ({x} : Set X) :=
          Set.singleton_subset_iff.mpr (Set.mem_preimage.mpr (hfx.symm ▸ subset_closure (Set.mem_singleton x)))
        have hcl_sub : closure ({x} : Set X) ⊆ (⇑(morphismIterate f n)) ⁻¹' closure ({x} : Set X) :=
          closure_minimal hsub (isClosed_closure.preimage (morphismIterate f n).continuous)
        exact fun w ⟨z, hz, hwz⟩ => hwz ▸ hcl_sub hz
      have hz_cl : z ∈ closure ({x} : Set X) :=
        C.fibre_p.le (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hz))
      have hmem : (morphismIterate f n) z ∈ (⇑C.s) ⁻¹' ({C.p} : Set C.Y) :=
        C.fibre_p.symm ▸ hFn_cl ⟨z, hz_cl, rfl⟩
      exact (Set.mem_singleton_iff.mp hmem).trans hz.symm
    simp [Function.iterate_succ_apply', hgp_apply]
  · obtain ⟨z, hz_eq⟩ := hsurj_s.surj y
    have hz_not : z ∉ closure ({x} : Set X) := fun hz_cl => by
      have : C.s z = C.p := C.fibre_p.ge hz_cl
      rw [hz_eq] at this; exact hyp this
    have hz_iso : C.s z ∈ isoLocus C.s := C.iso_outside z hz_not
    have hz_ht : Order.height z = 1 :=
      (isoLocus_bijective_and_height π C.ρ C.s C.s_over hz_iso).2.symm.trans (hz_eq.symm ▸ hy.1)
    have hgs_z : g (C.s z) = C.s ((morphismIterate f n) z) :=
      (Scheme.Hom.comp_apply C.s g z).symm.trans
        ((congrArg (fun φ : X ⟶ C.Y => φ z) hcomm.symm).trans (Scheme.Hom.comp_apply _ _ _))
    have hflat : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
      rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
    have hFn_fin : IsFinite (morphismIterate f n) := (finite_flat_iterate f n).1
    have hFn_over : morphismIterate f n ≫ π = π := iterate_over f π hf n
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
    have : LocallyOfFiniteType (morphismIterate f n) := by
      have : LocallyOfFiniteType (morphismIterate f n ≫ π) := by
        rw [hFn_over]; infer_instance
      exact locallyOfFiniteType_of_comp (morphismIterate f n) π
    have : LocallyOfFinitePresentation (morphismIterate f n) :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    have : Flat (morphismIterate f n) := (finite_flat_iterate f n).2
    have : UniversallyOpen (morphismIterate f n) := UniversallyOpen.of_flat (morphismIterate f n)
    have hFn_open : IsOpenMap (morphismIterate f n) := (morphismIterate f n).isOpenMap
    have hFn_inv_x : (⇑(morphismIterate f n)) ⁻¹' closure ({x} : Set X) = closure ({x} : Set X) := by
      calc (⇑(morphismIterate f n)) ⁻¹' closure ({x} : Set X)
          = (⇑(morphismIterate f n)) ⁻¹' ((⇑C.s) ⁻¹' ({C.p} : Set C.Y)) := by rw [C.fibre_p]
        _ = (⇑C.s) ⁻¹' ((⇑g) ⁻¹' ({C.p} : Set C.Y)) := by
            ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
            have h1 : C.s ((morphismIterate f n) a) = g (C.s a) :=
              (Scheme.Hom.comp_apply (morphismIterate f n) C.s a).symm.trans
                ((congrArg (fun φ : X ⟶ C.Y => φ a) hcomm).trans (Scheme.Hom.comp_apply C.s g a))
            rw [h1]
        _ = (⇑C.s) ⁻¹' ({C.p} : Set C.Y) := by rw [hgp]
        _ = closure ({x} : Set X) := C.fibre_p
    let w : X := (morphismIterate f n) z
    have hw_ht : Order.height w = 1 := (height_image π (morphismIterate f n) z).trans hz_ht
    by_cases hex_ram : ∃ z' : X, (morphismIterate f n) z' = w ∧ ¬ (morphismIterate f n).EtaleAt z'
    · obtain ⟨z', hz'w, hz'_net⟩ := hex_ram
      have hz'_ht : Order.height z' = 1 := by
        have hge1 : (1 : ℕ∞) ≤ Order.height z' := by
          have h1 := π.height_apply_le (morphismIterate f n) z'
          rw [hz'w, hw_ht] at h1
          exact h1
        have := iterate_dominant f n
        have hne_gen : z' ≠ genericPoint X := fun hgen => by
          have hfg : (morphismIterate f n) (genericPoint X) = genericPoint X :=
            fixes_generic (morphismIterate f n)
          have hw_gen : w = genericPoint X :=
            hz'w.symm.trans ((congrArg (morphismIterate f n) hgen).trans hfg)
          have hgen2 : Order.height (genericPoint X) = 2 :=
            WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
              (fun u => genericPoint_specializes u)).symm.trans dim)
          exact (by decide : (1 : ℕ∞) ≠ 2) (hw_ht.symm.trans (hw_gen ▸ hgen2))
        have hle1 : Order.height z' ≤ 1 := by
          have hlt_gen : z' < genericPoint X :=
            lt_iff_le_not_ge.mpr ⟨genericPoint_specializes z', fun hrev =>
              hne_gen ((show z' ⤳ genericPoint X from hrev).antisymm (genericPoint_specializes z')).eq⟩
          have hgen2 : Order.height (genericPoint X) = 2 :=
            WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint X)
              (fun u => genericPoint_specializes u)).symm.trans dim)
          have hadd : Order.height z' + 1 ≤ 2 := by
            have := Order.height_add_one_le hlt_gen
            rwa [hgen2] at this
          by_contra hgt1
          push Not at hgt1
          have h2 : (2 : ℕ∞) ≤ Order.height z' :=
            (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr hgt1
          exact (by decide : ¬ (2 : ℕ∞) + 1 ≤ 2) ((add_le_add h2 le_rfl).trans hadd)
        exact le_antisymm hle1 hge1
      obtain ⟨a, b, hab, hfab⟩ := hFn_pcf z' ⟨hz'_ht, hz'_net⟩
      refine ⟨a + 1, b + 1, Nat.add_lt_add_right hab 1, ?_⟩
      have hwa : (⇑(morphismIterate f n))^[a] w = (⇑(morphismIterate f n))^[b] w := by
        rw [← hz'w, ← Function.iterate_succ_apply (⇑(morphismIterate f n)) a z',
          ← Function.iterate_succ_apply (⇑(morphismIterate f n)) b z',
          Function.iterate_succ_apply' (⇑(morphismIterate f n)) a z',
          Function.iterate_succ_apply' (⇑(morphismIterate f n)) b z']
        exact congrArg (morphismIterate f n) hfab
      rw [← hz_eq, ← hcomm_iter (a + 1) z, ← hcomm_iter (b + 1) z,
        Function.iterate_succ_apply (⇑(morphismIterate f n)) a z,
        Function.iterate_succ_apply (⇑(morphismIterate f n)) b z, hwa]
    · push Not at hex_ram
      have hw_not : w ∉ closure ({x} : Set X) := fun hmem => hz_not (hFn_inv_x.symm ▸ hmem)
      have hcs_w : C.s w ∈ isoLocus C.s := C.iso_outside w hw_not
      obtain ⟨U₁, hU₁_iso, hwU₁⟩ := mem_isoLocus.mp hcs_w
      obtain ⟨U₀, hU₀_iso, hzU₀⟩ := mem_isoLocus.mp (C.iso_outside z hz_not)
      have hOz0_open : IsOpen (interior {u : X | (morphismIterate f n).EtaleAt u}) := isOpen_interior
      let O_et : X.Opens := ⟨interior {u : X | (morphismIterate f n).EtaleAt u}, hOz0_open⟩
      have hOet_cl : IsClosed ((O_et : Set X)ᶜ) := O_et.is_open'.isClosed_compl
      let W : X.Opens :=
        ⟨((⇑(morphismIterate f n) '' (O_et : Set X)ᶜ)ᶜ),
         isOpen_compl_iff.mpr ((morphismIterate f n).isClosedMap _ hOet_cl)⟩
      have hw_W : w ∈ W := by
        intro hmem
        obtain ⟨v, hv, hvw⟩ := hmem
        exact hv (mem_interior_iff_mem_nhds.mpr
          (Scheme.Hom.EtaleAt.eventually (hex_ram v hvw)))
      have hpre_W : ∀ a : X, (morphismIterate f n) a ∈ W → a ∈ O_et := fun a ha => by
        by_contra hna
        exact ha ⟨a, hna, rfl⟩
      let W₁ : X.Opens := W ⊓ C.s ⁻¹ᵁ U₁
      have hw_W1 : w ∈ W₁ := ⟨hw_W, hwU₁⟩
      let V_z : X.Opens := (morphismIterate f n) ⁻¹ᵁ W₁ ⊓ C.s ⁻¹ᵁ U₀
      have hz_Vz : z ∈ V_z := ⟨hw_W1, hzU₀⟩
      have hVz0_open : IsOpen {a : (C.s ⁻¹ᵁ U₀).toScheme | a.1 ∈ V_z} :=
        V_z.is_open'.preimage (C.s ⁻¹ᵁ U₀).ι.continuous
      let U_y : C.Y.Opens :=
        ⟨U₀.ι '' ((C.s ∣_ U₀) '' {a : (C.s ⁻¹ᵁ U₀).toScheme | a.1 ∈ V_z}),
         U₀.ι.isOpenEmbedding.isOpenMap _ ((C.s ∣_ U₀).homeomorph.isOpenMap _ hVz0_open)⟩
      have hUy_le_U₀ : U_y ≤ U₀ := fun u hu => by
        rcases hu with ⟨a₀, ⟨a, _, rfl⟩, rfl⟩
        exact ((C.s ∣_ U₀) a).2
      have hy_Uy : y ∈ U_y := by
        refine ⟨(C.s ∣_ U₀) ⟨z, hzU₀⟩, ⟨⟨z, hzU₀⟩, ⟨hz_Vz, rfl⟩⟩, ?_⟩
        change ((C.s ∣_ U₀) ≫ U₀.ι) ⟨z, hzU₀⟩ = y
        rw [morphismRestrict_ι]
        exact hz_eq
      have hUy_le_gU1 : U_y ≤ g ⁻¹ᵁ U₁ := fun u hu => by
        rcases hu with ⟨_, ⟨a, ⟨ha_W1, _⟩, rfl⟩, rfl⟩
        change g (U₀.ι ((C.s ∣_ U₀) a)) ∈ U₁
        have hcs_a : C.s a.1 = U₀.ι ((C.s ∣_ U₀) a) := by
          have h1 : ((C.s ∣_ U₀) ≫ U₀.ι) a = ((C.s ⁻¹ᵁ U₀).ι ≫ C.s) a := by
            rw [morphismRestrict_ι C.s U₀]
          rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
          exact h1.symm
        have hcomm_a : g (C.s a.1) = C.s ((morphismIterate f n) a.1) := by
          have h1 : (C.s ≫ g) a.1 = ((morphismIterate f n) ≫ C.s) a.1 := by rw [hcomm]
          rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
          exact h1
        rw [← hcs_a, hcomm_a]
        exact ha_W1.2
      let O_z : X.Opens := (morphismIterate f n) ⁻¹ᵁ W₁ ⊓ C.s ⁻¹ᵁ U_y
      have hz_Oz : z ∈ O_z := ⟨hw_W1, by change C.s z ∈ U_y; rw [hz_eq]; exact hy_Uy⟩
      let j_Oz : O_z.toScheme ⟶ (C.s ⁻¹ᵁ U₀).toScheme :=
        IsOpenImmersion.lift (C.s ⁻¹ᵁ U₀).ι O_z.ι (fun a ha => by
          obtain ⟨b, rfl⟩ := ha; rw [Scheme.Opens.range_ι]; exact hUy_le_U₀ b.2.2)
      have hj_Oz : j_Oz ≫ (C.s ⁻¹ᵁ U₀).ι = O_z.ι :=
        IsOpenImmersion.lift_fac (C.s ⁻¹ᵁ U₀).ι O_z.ι _
      let O_f : X.Opens :=
        ⟨(morphismIterate f n) '' (O_z : Set X) ∩ (W₁ : Set X),
         (hFn_open _ O_z.is_open').inter W₁.is_open'⟩
      have hOf_mem : ∀ a : O_z.toScheme, (morphismIterate f n) a.1 ∈ O_f := fun a =>
        ⟨⟨a.1, a.2, rfl⟩, a.2.1⟩
      let f_1 : O_z.toScheme ⟶ O_f.toScheme :=
        IsOpenImmersion.lift O_f.ι (O_z.ι ≫ morphismIterate f n) (fun a ha => by
          obtain ⟨b, rfl⟩ := ha; rw [Scheme.Opens.range_ι]; exact hOf_mem b)
      have hf_1 : f_1 ≫ O_f.ι = O_z.ι ≫ morphismIterate f n :=
        IsOpenImmersion.lift_fac O_f.ι (O_z.ι ≫ morphismIterate f n) _
      have hOz_et : Etale (O_z.ι ≫ morphismIterate f n) :=
        Scheme.Hom.etale_iff_forall_etaleAt.mpr fun a =>
          (Scheme.Hom.etale_iff_forall_etaleAt.mp inferInstance _).comp
            (interior_subset (hpre_W a.1 a.2.1.1))
      have hf_1_et : Etale f_1 := by
        have : IsLocallyNoetherian O_f.toScheme := isLocallyNoetherian_of_isOpenImmersion O_f.ι
        have : WeaklyEtale (f_1 ≫ O_f.ι) := by rw [hf_1]; infer_instance
        have : FormallyUnramified (f_1 ≫ O_f.ι) := by rw [hf_1]; infer_instance
        have : LocallyOfFiniteType (f_1 ≫ O_f.ι) := by rw [hf_1]; infer_instance
        have hwe : WeaklyEtale f_1 := WeaklyEtale.of_comp f_1 O_f.ι
        have hfu : FormallyUnramified f_1 := FormallyUnramified.of_comp f_1 O_f.ι
        have hlft : LocallyOfFiniteType f_1 := locallyOfFiniteType_of_comp f_1 O_f.ι
        have : LocallyOfFinitePresentation f_1 :=
          LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hlft
        exact Etale.of_formallyUnramified_of_flat f_1
      let j_OetW : O_f.toScheme ⟶ (C.s ⁻¹ᵁ U₁).toScheme :=
        IsOpenImmersion.lift (C.s ⁻¹ᵁ U₁).ι O_f.ι (fun a ha => by
          obtain ⟨b, rfl⟩ := ha; rw [Scheme.Opens.range_ι]; exact b.2.2.2)
      have hj_OetW : j_OetW ≫ (C.s ⁻¹ᵁ U₁).ι = O_f.ι :=
        IsOpenImmersion.lift_fac (C.s ⁻¹ᵁ U₁).ι O_f.ι _
      let j_U : U_y.toScheme ⟶ U₀.toScheme :=
        IsOpenImmersion.lift U₀.ι U_y.ι (fun u hu => by
          obtain ⟨a, rfl⟩ := hu; rw [Scheme.Opens.range_ι]; exact hUy_le_U₀ a.2)
      have hj_U : j_U ≫ U₀.ι = U_y.ι := IsOpenImmersion.lift_fac U₀.ι U_y.ι _
      let i_y : U_y.toScheme ⟶ (C.s ⁻¹ᵁ U₀).toScheme := j_U ≫ inv (C.s ∣_ U₀)
      have hiy_mem : ∀ u : U_y.toScheme, (i_y ≫ (C.s ⁻¹ᵁ U₀).ι) u ∈ O_z := fun u => by
        rcases u.2 with ⟨a₀, ⟨a, ⟨ha_Vz, rfl⟩⟩, ha₀⟩
        let xu : X := (i_y ≫ (C.s ⁻¹ᵁ U₀).ι) u
        have hcs_u : C.s xu = u.1 := by
          change (i_y ≫ ((C.s ⁻¹ᵁ U₀).ι ≫ C.s)) u = u.1
          rw [← morphismRestrict_ι C.s U₀]
          dsimp only [i_y]
          rw [Category.assoc, IsIso.inv_hom_id_assoc, hj_U]; rfl
        have hxu_U0 : xu ∈ C.s ⁻¹ᵁ U₀ := by change C.s xu ∈ U₀; rw [hcs_u]; exact hUy_le_U₀ u.2
        let a_xu : (C.s ⁻¹ᵁ U₀).toScheme := ⟨xu, hxu_U0⟩
        have heq_sub : a_xu = a := by
          apply (C.s ∣_ U₀).isOpenEmbedding.injective
          apply U₀.ι.isOpenEmbedding.injective
          have h1 : U₀.ι ((C.s ∣_ U₀) a_xu) = u.1 := by
            have h2 := congrArg (fun φ : (C.s ⁻¹ᵁ U₀).toScheme ⟶ C.Y => φ a_xu)
              (morphismRestrict_ι C.s U₀)
            change ((C.s ∣_ U₀) ≫ U₀.ι) a_xu = ((C.s ⁻¹ᵁ U₀).ι ≫ C.s) a_xu at h2
            rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
            exact h2.trans hcs_u
          exact h1.trans ha₀.symm
        have heq : xu = a.1 := congrArg Subtype.val heq_sub
        refine ⟨?_, ?_⟩
        · change (morphismIterate f n) xu ∈ W₁
          rw [heq]; exact ha_Vz.1
        · change C.s xu ∈ U_y
          rw [hcs_u]; exact u.2
      let e_y : U_y.toScheme ⟶ O_z.toScheme :=
        IsOpenImmersion.lift O_z.ι (i_y ≫ (C.s ⁻¹ᵁ U₀).ι) (fun u hu => by
          obtain ⟨a, rfl⟩ := hu; rw [Scheme.Opens.range_ι]; exact hiy_mem a)
      have he_y : e_y ≫ O_z.ι = i_y ≫ (C.s ⁻¹ᵁ U₀).ι :=
        IsOpenImmersion.lift_fac O_z.ι (i_y ≫ (C.s ⁻¹ᵁ U₀).ι) _
      have he_y_comp : e_y ≫ j_Oz = i_y := by
        rw [← cancel_mono (C.s ⁻¹ᵁ U₀).ι, Category.assoc, hj_Oz, he_y]
      have he_y_iso : IsIso e_y := by
        have he_y_oi : IsOpenImmersion e_y := by
          have : IsOpenImmersion (e_y ≫ j_Oz ≫ (C.s ∣_ U₀)) := by
            rw [← Category.assoc e_y j_Oz, he_y_comp]
            have : IsOpenImmersion (j_U ≫ inv (C.s ∣_ U₀) ≫ (C.s ∣_ U₀)) := by
              rw [IsIso.inv_hom_id, Category.comp_id]; infer_instance
            exact this
          exact IsOpenImmersion.of_comp e_y (j_Oz ≫ (C.s ∣_ U₀))
        have hrng_ey : Set.range e_y = Set.univ := by
          ext a
          simp only [Set.mem_range, Set.mem_univ, iff_true]
          let w0 : U₀.toScheme := (C.s ∣_ U₀) (j_Oz a)
          have hcs_a : C.s a.1 = U₀.ι w0 := by
            have h1 : ((C.s ∣_ U₀) ≫ U₀.ι) (j_Oz a) = ((C.s ⁻¹ᵁ U₀).ι ≫ C.s) (j_Oz a) := by
              rw [morphismRestrict_ι C.s U₀]
            rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
            have h2 : (C.s ⁻¹ᵁ U₀).ι (j_Oz a) = a.1 :=
              congrArg (fun φ : O_z.toScheme ⟶ X => φ a) hj_Oz
            rw [h2] at h1
            exact h1.symm
          have hw0_Uy : U₀.ι w0 ∈ U_y := by
            refine ⟨w0, ⟨j_Oz a, ⟨?_, rfl⟩⟩, rfl⟩
            change (j_Oz a).1 ∈ V_z
            have heq_jOz : (j_Oz a).1 = a.1 :=
              congrArg (fun φ : O_z.toScheme ⟶ X => φ a) hj_Oz
            rw [heq_jOz]; exact ⟨a.2.1, hUy_le_U₀ a.2.2⟩
          let w1 : U_y.toScheme := ⟨U₀.ι w0, hw0_Uy⟩
          refine ⟨w1, O_z.ι.isOpenEmbedding.injective ?_⟩
          change (e_y ≫ O_z.ι) w1 = O_z.ι a
          rw [he_y]
          have hjw : j_U w1 = w0 := by
            have h4 : (j_U ≫ U₀.ι) w1 = U₀.ι w0 := by rw [hj_U]; rfl
            exact U₀.ι.isOpenEmbedding.injective h4
          have heq_w : (i_y ≫ (C.s ⁻¹ᵁ U₀).ι) w1 = (j_Oz a).1 := by
            have h4 : i_y w1 = j_Oz a := by
              change (inv (C.s ∣_ U₀)) (j_U w1) = j_Oz a
              rw [hjw]
              exact (C.s ∣_ U₀).isOpenEmbedding.injective (by
                change (inv (C.s ∣_ U₀) ≫ (C.s ∣_ U₀)) w0 = (C.s ∣_ U₀) (j_Oz a)
                rw [IsIso.inv_hom_id]; rfl)
            exact congrArg (C.s ⁻¹ᵁ U₀).ι h4
          have h3 : (i_y ≫ (C.s ⁻¹ᵁ U₀).ι) w1 = a.1 :=
            heq_w.trans (congrArg (fun φ : O_z.toScheme ⟶ X => φ a) hj_Oz)
          rw [h3]; rfl
        have : IsOpenImmersion e_y := he_y_oi
        have hhomeo : IsHomeomorph e_y :=
          ⟨e_y.continuous, e_y.isOpenMap, e_y.isOpenEmbedding.injective,
            Set.range_eq_univ.mp hrng_ey⟩
        have : QuasiCompact e_y := ⟨fun U hU hc => hhomeo.homeomorph.isCompact_preimage.mpr hc⟩
        have : AlgebraicGeometry.Surjective e_y := ⟨Set.range_eq_univ.mp hrng_ey⟩
        exact Flat.isIso_of_surjective_of_mono e_y
      let j_gU : U_y.toScheme ⟶ (g ⁻¹ᵁ U₁).toScheme :=
        IsOpenImmersion.lift (g ⁻¹ᵁ U₁).ι U_y.ι (fun u hu => by
          obtain ⟨a, rfl⟩ := hu; rw [Scheme.Opens.range_ι]; exact hUy_le_gU1 a.2)
      have hj_gU : j_gU ≫ (g ⁻¹ᵁ U₁).ι = U_y.ι :=
        IsOpenImmersion.lift_fac (g ⁻¹ᵁ U₁).ι U_y.ι _
      let g_to_W : U_y.toScheme ⟶ U₁.toScheme := j_gU ≫ (g ∣_ U₁)
      have hg_to_W_fac : U_y.ι ≫ g = g_to_W ≫ U₁.ι := by
        rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hj_gU]
      have hsq_Oz : g_to_W = e_y ≫ f_1 ≫ j_OetW ≫ (C.s ∣_ U₁) := by
        rw [← cancel_mono U₁.ι, ← hg_to_W_fac]
        calc U_y.ι ≫ g = (j_U ≫ U₀.ι) ≫ g := by rw [hj_U]
          _ = (j_U ≫ (inv (C.s ∣_ U₀) ≫ (C.s ∣_ U₀))) ≫ U₀.ι ≫ g := by
              rw [IsIso.inv_hom_id (C.s ∣_ U₀), Category.comp_id, Category.assoc]
          _ = i_y ≫ ((C.s ⁻¹ᵁ U₀).ι ≫ (C.s ≫ g)) := by
              dsimp only [i_y]
              rw [← Category.assoc j_U (inv (C.s ∣_ U₀)), Category.assoc (j_U ≫ inv (C.s ∣_ U₀)),
                ← Category.assoc (C.s ∣_ U₀) U₀.ι g, morphismRestrict_ι C.s U₀]
              simp only [Category.assoc]
          _ = i_y ≫ ((C.s ⁻¹ᵁ U₀).ι ≫ (morphismIterate f n ≫ C.s)) := by rw [hcomm]
          _ = e_y ≫ (O_z.ι ≫ (morphismIterate f n ≫ C.s)) := by
              rw [← Category.assoc i_y (C.s ⁻¹ᵁ U₀).ι, ← he_y, Category.assoc e_y O_z.ι]
          _ = (e_y ≫ f_1 ≫ j_OetW ≫ (C.s ∣_ U₁)) ≫ U₁.ι := by
              simp only [Category.assoc, morphismRestrict_ι]
              rw [← Category.assoc O_z.ι (morphismIterate f n) C.s, ← hf_1,
                Category.assoc f_1 O_f.ι C.s,
                ← Category.assoc j_OetW (C.s ⁻¹ᵁ U₁).ι C.s, hj_OetW]
      have hg_to_W_et : Etale g_to_W := by
        rw [hsq_Oz]
        have : IsIso e_y := he_y_iso
        have : IsIso (C.s ∣_ U₁) := hU₁_iso
        infer_instance
      have hsm_comp : (U_y.ι ≫ g).SmoothAt ⟨y, hy_Uy⟩ := by
        rw [hg_to_W_fac]
        exact ((Scheme.Hom.etale_iff_forall_etaleAt.mp hg_to_W_et ⟨y, hy_Uy⟩).smoothAt).comp
          (U₁.ι.smoothAt (g_to_W ⟨y, hy_Uy⟩))
      have hg_sm : g.SmoothAt y :=
        Scheme.Hom.SmoothAt.of_open (f := U_y.ι) (x := ⟨y, hy_Uy⟩) hsm_comp
      have hg_rdim : g.rdim y = 0 := by
        have hr1 := ((Scheme.Hom.etale_iff_forall_etaleAt.mp hg_to_W_et ⟨y, hy_Uy⟩).smoothAt).rdim_comp
          (U₁.ι.smoothAt (g_to_W ⟨y, hy_Uy⟩))
        rw [(U₁.ι.etaleAt (g_to_W ⟨y, hy_Uy⟩)).rdim,
          (Scheme.Hom.etale_iff_forall_etaleAt.mp hg_to_W_et ⟨y, hy_Uy⟩).rdim] at hr1
        have hr2 := (U_y.ι.smoothAt ⟨y, hy_Uy⟩).rdim_comp hg_sm
        rw [hg_to_W_fac, (U_y.ι.etaleAt ⟨y, hy_Uy⟩).rdim] at hr2
        exact Nat.add_left_cancel (hr2.symm.trans hr1)
      exact False.elim (hy.2 (Scheme.Hom.etaleAt_iff_rdim.mpr ⟨hg_sm, hg_rdim⟩))

end CastelnuovoReduction

/-! ## Part 4: `ℙ²` polarization & minimal-model reduction (`EnriquesManinClassification`) -/

section MinimalModelReduction

local instance instIsIntegralSpace (K : Type) [Field K] : AlgebraicGeometry.IsIntegral (space K) :=
  integral K

/-- There exists a height-1 prime `x` on `space K = Sp K ⨯ PSpace (Fin 3)` along which
the coordinate hyperplane `hyperplane K` has intersection weight `1`. -/
theorem plane_hyperplane_weight_eq_one {K : Type} [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ x : space K, Order.height x = 1 ∧ weight (hyperplane K) x = 1 := by
  have := geometric K
  have := IsProjective.isProper (base K)
  let c0 : Fin 3 → K := Pi.single (0 : Fin 3) (1 : K)
  have hne0 : c0 ≠ 0 := by
    intro h
    have := congrFun h (0 : Fin 3)
    simp [c0] at this
  obtain ⟨l, _⟩ := DML.ProjectivePlane.Line.of_combination c0 hne0
  have := l.closed_immersion
  have := DML.ProjectivePlane.Line.integral_source K
  let x : space K := l.incl (genericPoint (source K))
  have hsrc_dim : topologicalKrullDim (source K) = 1 := by
    rw [DML.ProjectivePlane.source, PSpace.dim]; simp
  have hx : Order.height x = 1 := by
    rw [show x = l.incl (genericPoint (source K)) from rfl, l.incl.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint (source K))
      (fun z => genericPoint_specializes z)).symm.trans hsrc_dim)
  have hrng : Set.range l.incl = Set.range (incl x) := by
    have he := (genericPoint_spec (source K)).image l.incl.continuous
    rw [Set.image_univ, l.incl.isClosedMap.isClosed_range.closure_eq] at he
    rw [locus_range x]
    exact he.symm
  obtain ⟨u, hu_iso, hu⟩ := presentation_iso hrng
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) (base K)
  have hisDeg : ∀ {P Q : Scheme.{0}} (e : P ⟶ Q) [IsIso e] {M : Q.Line} {d : ℤ},
      IsDegree M d → IsDegree (e.lineMap M) d := by
    intro P Q e _ M d ⟨N, s, t, hs, ns, ht, nt, hd⟩
    have hzeros : ∀ (v : Q.Raw), zeros (e.rawMap v) = zeros v := fun v => by
      refine finsum_eq_of_bijective _ ⟨e.isOpenEmbedding.injective, e.surjective⟩ fun z => ?_
      rw [Module.length_quotient, Module.length_quotient]
      have h1 : Ideal.span {e.rawMap v z} = (Ideal.span {v (e z)}).map (e.mapOs z) := by
        rw [Ideal.map_span, Set.image_singleton]; rfl
      rw [h1, ← Ideal.coheight_comap_of_surjective _ (e.bijective_mapOs z).surjective,
        Ideal.comap_map_of_bijective _ (e.bijective_mapOs z)]
    have ne (v : Q.Raw) (nv : ∀ z, v z ≠ 0) (z : P) : e.rawMap v z ≠ 0 :=
      (map_ne_zero_iff _ (e.bijective_mapOs z).injective).mpr (nv _)
    exact ⟨e.lineMap N, _, _, by simpa only [map_mul] using hs.pull e,
      ne s ns, ht.pull e, ne t nt, by rw [hzeros, hzeros]; exact hd⟩
  have hk_deg : IsDegree ((incl x).lineMap (hyperplane K)) (weight (hyperplane K) x) :=
    (isDegree_iff (incl x ≫ base K) (locus_dim x hx)).mpr rfl
  have hu_deg : IsDegree (u.lineMap ((incl x).lineMap (hyperplane K))) (weight (hyperplane K) x) :=
    hisDeg u hk_deg
  have hcomp : u.lineMap ((incl x).lineMap (hyperplane K)) = l.incl.lineMap (hyperplane K) := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hu]
  have : IsProjective l.incl := IsProjective.of_isClosedImmersion l.incl
  have : IsProjective (l.incl ≫ base K) := inferInstance
  have hdeg_l : IsDegree (l.incl.lineMap (hyperplane K)) 1 :=
    (isDegree_iff (l.incl ≫ base K) hsrc_dim).mpr l.degree_one
  rw [hcomp] at hu_deg
  have h1 := (isDegree_iff (l.incl ≫ base K) hsrc_dim).mp hu_deg
  have h2 := (isDegree_iff (l.incl ≫ base K) hsrc_dim).mp hdeg_l
  exact ⟨x, hx, h1.symm.trans h2⟩

/-- Every finite dominant endomorphism `f` of `ℙ²_K` (`space K`, `IsAlgClosed K`) with
`1 < coverDegree f` is polarized by `hyperplane K` with integer degree `d > 1`
(`d ^ 2 = coverDegree f`). -/
theorem plane_polarized_of_coverDegree_gt_one {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hdeg : 1 < coverDegree f) :
    ∃ d : ℕ, 1 < d ∧ (f.lineMap (hyperplane K)).Isomorphic ((hyperplane K) ^ (d : ℤ)) := by
  have := geometric K
  have := IsProjective.isProper (base K)
  have := LocallyOfFiniteType.isLocallyNoetherian (base K)
  have hflat : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun _ => by
    rw [(rank_two (base K) (surface K)).rdim, (rank_two (base K) (surface K)).rdim])
  obtain ⟨d, hd⟩ := multiplier K f
  obtain ⟨x, hx, hwt1⟩ := plane_hyperplane_weight_eq_one (K := K)
  have hHself : intersection (base K) (surface K) (hyperplane K) (hyperplane K) = 1 := by
    obtain ⟨B, hB⟩ := cyclic K
    obtain ⟨k, hk⟩ := hB (hyperplane K)
    obtain ⟨m, hm⟩ := hB (primeLine x)
    have h1 : intersection (base K) (surface K) (hyperplane K) (primeLine x) = 1 := by
      rw [intersection_comm (base K) (surface K) (hyperplane K) (primeLine x),
        intersection_prime (base K) (surface K) hx (hyperplane K), hwt1]
    have hpos : 0 < intersection (base K) (surface K) (hyperplane K) (hyperplane K) :=
      ample_intersection_pos (base K) (surface K) (ample K)
    have hH_eq : intersection (base K) (surface K) (hyperplane K) (hyperplane K) =
        k * (k * intersection (base K) (surface K) B B) := by
      calc intersection (base K) (surface K) (hyperplane K) (hyperplane K)
          = intersection (base K) (surface K) (B ^ k) (hyperplane K) :=
              (intersection_iso_left (base K) (surface K) hk _).symm
        _ = k * intersection (base K) (surface K) B (hyperplane K) := by
              rw [intersection_comm (base K) (surface K) (B ^ k) (hyperplane K),
                intersection_zpow, intersection_comm]
        _ = k * (k * intersection (base K) (surface K) B B) := by
              rw [intersection_comm (base K) (surface K) B (hyperplane K),
                (intersection_iso_left (base K) (surface K) hk _).symm,
                intersection_comm (base K) (surface K) (B ^ k) B,
                intersection_zpow, intersection_comm]
    have hHx_eq : intersection (base K) (surface K) (hyperplane K) (primeLine x) =
        k * m * intersection (base K) (surface K) B B := by
      calc intersection (base K) (surface K) (hyperplane K) (primeLine x)
          = intersection (base K) (surface K) (B ^ k) (primeLine x) :=
              (intersection_iso_left (base K) (surface K) hk _).symm
        _ = k * intersection (base K) (surface K) B (primeLine x) := by
              rw [intersection_comm (base K) (surface K) (B ^ k) (primeLine x),
                intersection_zpow, intersection_comm]
        _ = k * (m * intersection (base K) (surface K) B B) := by
              rw [intersection_comm (base K) (surface K) B (primeLine x),
                (intersection_iso_left (base K) (surface K) hm _).symm,
                intersection_comm (base K) (surface K) (B ^ m) B,
                intersection_zpow, intersection_comm]
        _ = k * m * intersection (base K) (surface K) B B := by ring
    rw [hHx_eq] at h1
    rw [hH_eq] at hpos
    have hBB : intersection (base K) (surface K) B B = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨_, hBB⟩ | ⟨_, hBB⟩
      · exact hBB
      · exfalso
        rw [hBB] at hpos
        nlinarith [sq_nonneg k]
    have hkm : k * m = 1 := by
      rw [hBB, mul_one] at h1; exact h1
    rw [hBB, mul_one] at hH_eq
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hkm with ⟨hk1, _⟩ | ⟨hkm1, _⟩
    · rw [hH_eq, hk1]; decide
    · rw [hH_eq, hkm1]; decide
  have hproj := finite_surface_projection_formula (base K) (surface K) (base K) (surface K) f hf
    (hyperplane K) (hyperplane K)
  rw [hHself, mul_one] at hproj
  have hLHS : intersection (base K) (surface K) (f.lineMap (hyperplane K))
      (f.lineMap (hyperplane K)) = d ^ 2 := by
    calc intersection (base K) (surface K) (f.lineMap (hyperplane K))
          (f.lineMap (hyperplane K))
        = intersection (base K) (surface K) ((hyperplane K) ^ d)
          (f.lineMap (hyperplane K)) :=
            intersection_iso_left (base K) (surface K) (hd (hyperplane K)) _
      _ = d * intersection (base K) (surface K) (hyperplane K)
          (f.lineMap (hyperplane K)) := by
            rw [intersection_comm (base K) (surface K) ((hyperplane K) ^ d),
              intersection_zpow, intersection_comm]
      _ = d * (d * intersection (base K) (surface K) (hyperplane K) (hyperplane K)) := by
            rw [intersection_comm (base K) (surface K) (hyperplane K),
              intersection_iso_left (base K) (surface K) (hd (hyperplane K)) _,
              intersection_comm (base K) (surface K) ((hyperplane K) ^ d),
              intersection_zpow, intersection_comm]
      _ = d ^ 2 := by rw [hHself, mul_one]; ring
  rw [hLHS] at hproj
  have hd_sq : d ^ 2 = (coverDegree f : ℤ) := hproj
  have hd_nonneg : 0 ≤ d := by
    obtain ⟨m, hm_va, hm_ge1⟩ :=
      (((ample K).eventually_isVeryAmple_mul 1 (base K)).and (Filter.eventually_ge_atTop 1)).exists
    rw [mul_one] at hm_va
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_ge1
    obtain ⟨ι, _, u, hu, _⟩ := LineBundle.isVeryAmple_iff.mp hm_va
    let _ := Fintype.ofFinite ι
    obtain ⟨i₀, hi₀⟩ := hu.hasCoords.exists_isUnit (genericPoint (space K))
    obtain ⟨c, hc⟩ := ((base K).eventually_isUnit_sum 0 ⟨i₀, hi₀⟩).exists
    let s : (space K).Raw := ∑ i, (base K).spCoord (c i) * u i
    have hs_eq : (0 : (space K).Raw) + s = s := zero_add s
    have hs_reg : ((hyperplane K) ^ m).Reg s := (base K).reg_sum_spCoord hu.reg c
    have hs_unit_gen : IsUnit (s (genericPoint (space K))) := hs_eq ▸ hc
    have hs_ne : s ≠ 0 := fun h0 => hs_unit_gen.ne_zero (by rw [h0]; exact Pi.zero_apply _)
    have hfs_reg : (f.lineMap ((hyperplane K) ^ m)).Reg (f.rawMap s) := hs_reg.pull f
    have hfs_unit_gen : IsUnit ((f.rawMap s) (genericPoint (space K))) := by
      rw [Scheme.Hom.rawMap_apply]
      have h1 : IsUnit (s (f (genericPoint (space K)))) := by
        rw [fixes_generic f]
        exact hs_unit_gen
      exact h1.map (f.mapOs (genericPoint (space K)))
    have hfs_ne : f.rawMap s ≠ 0 := fun h0 =>
      hfs_unit_gen.ne_zero (by rw [h0]; exact Pi.zero_apply _)
    obtain ⟨P, hP⟩ := effective_prime_presentation (base K) (surface K) hfs_reg hfs_ne
    have hint_nonneg : 0 ≤ intersection (base K) (surface K) (f.lineMap ((hyperplane K) ^ m))
        (hyperplane K) := by
      rw [intersection_eq_of_presentation (base K) (surface K) P (hyperplane K)]
      refine Finset.sum_nonneg fun y hy => ?_
      exact mul_nonneg ((hP y (P.prime y hy)).2 hy).le
        (weight_pos y (base K) (P.prime y hy) (ample K)).le
    have hint_eq : intersection (base K) (surface K) (f.lineMap ((hyperplane K) ^ m))
        (hyperplane K) = d * (m : ℤ) := by
      have hiso : (f.lineMap ((hyperplane K) ^ m)).Isomorphic ((hyperplane K) ^ (d * (m : ℤ))) := by
        have h1 := hd ((hyperplane K) ^ m)
        rw [map_pow, ← zpow_natCast (hyperplane K) m, ← zpow_mul, mul_comm (m : ℤ) d, ← map_pow] at h1
        exact h1
      rw [intersection_iso_left (base K) (surface K) hiso (hyperplane K),
        intersection_comm (base K) (surface K) ((hyperplane K) ^ (d * (m : ℤ))) (hyperplane K),
        intersection_zpow, intersection_comm, hHself, mul_one]
    rw [hint_eq] at hint_nonneg
    exact nonneg_of_mul_nonneg_left hint_nonneg hm_pos
  have hd_gt1 : 1 < d := by
    have h2 : (1 : ℤ) < d ^ 2 := by
      rw [hd_sq]; exact_mod_cast hdeg
    by_contra hle
    push Not at hle
    have hle0 : d = 0 ∨ d = 1 := by omega
    rcases hle0 with rfl | rfl <;> norm_num at h2
  have hd_pos : 0 < d := by omega
  refine ⟨d.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hd_pos.le]
  exact hd (hyperplane K)

/-- A smooth projective surface `π : X ⟶ Sp K` over an algebraically closed field `K` is
minimal if it contains no `(-1)`-curve. -/
def NoMinusOneCurves {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) : Prop :=
  ∀ x : X, ¬ IsMinusOneCurve π dim x

/-- The Enriques–Manin classification of minimal smooth projective surfaces over an
algebraically closed field `K` of characteristic zero (`main.tex` lines 1690–1700):
every minimal smooth projective surface is either a `ℙ¹`-bundle over a smooth projective
curve, `ℙ²`, or has pseudo-effective canonical class `QEff (canonical π)`. -/
def EnriquesManinClassification : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2),
    NoMinusOneCurves π dim →
    (∃ (B : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral B)
        (ρ : B ⟶ Sp K) (_ : IsProjective ρ) (_ : SmoothN ρ 1)
        (p : X ⟶ B) (_ : IsProjective p) (_ : Smooth p) (_ : GeometricallyIntegral p)
        (s : B ⟶ X) (_ : IsClosedImmersion s),
      p ≫ ρ = π ∧ s ≫ p = 𝟙 B ∧
      ∃ e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn),
        e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)) ∧
      ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
        ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i) ∨
    (∃ e : X ≅ space K, e.hom ≫ base K = π) ∨
    QEff (canonical π)

/-- DML for expanding (`1 < coverDegree f`) finite dominant endomorphisms of the two
expanding minimal surface types (`ℙ¹`-bundles over curves and `ℙ²`), over any algebraically
closed field of characteristic zero. -/
def MinimalSurfaceExpandingDML : Prop :=
  (∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X B : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (_dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (_ : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (_hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (_hs : s ≫ p = 𝟙 B)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (_he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (_hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π),
    1 < coverDegree f → FieldDML π f hf) ∧
  (∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K),
    1 < coverDegree f → FieldDML (base K) f hf)

/-- **§9 Minimal-surface DML without `(-1)`-curves (`FieldDML` form)**:
assuming only `EnriquesManinClassification` and `MinimalSurfaceExpandingDML` (no Castelnuovo
contractibility needed), every surjective endomorphism of a smooth projective surface with no
`(-1)`-curves satisfies `FieldDML`. -/
theorem minimal_surface_no_minus_one_fieldDML
    (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (hminX : NoMinusOneCurves π dim)
    (f : X ⟶ X) (hf : f ≫ π = π) (hsurj_f : AlgebraicGeometry.Surjective f) :
    FieldDML π f hf := by
  have := IsProjective.isProper π
  have hdom : IsDominant f := ⟨hsurj_f.surj.denseRange⟩
  have hfin : IsFinite f := surface_dominant_finite π dim.le f hf
  by_cases hdeg : 1 < coverDegree f
  · rcases hEM K X π dim hminX with
      ⟨B, hBint, ρ, hρproj, w, p, hpproj, hpsm, hpgi, s, hsci, hp, hs, e, he, hF⟩ |
      ⟨e, he⟩ | hqeff
    · exact hmin.1 K X B π dim ρ w p hp s hs e he hF f hf hdeg
    · have : IsFinite (e.inv ≫ f ≫ e.hom) := inferInstance
      have : IsDominant (e.inv ≫ f ≫ e.hom) := by
        have h1 : IsDominant (f ≫ e.hom) := inferInstance
        have h2 : IsDominant (e.inv ≫ (f ≫ e.hom)) := inferInstance
        exact h2
      have he_inv : e.inv ≫ π = base K := by
        rw [← he, Iso.inv_hom_id_assoc]
      have hcomm_e : (e.inv ≫ f ≫ e.hom) ≫ base K = base K := by
        rw [Category.assoc, Category.assoc, he, hf, he_inv]
      have hdeg_e : coverDegree (e.inv ≫ f ≫ e.hom) = coverDegree f := by
        have h1 : f ≫ e.hom = e.hom ≫ (e.inv ≫ f ≫ e.hom) := by
          simp only [Iso.hom_inv_id_assoc]
        exact (coverDegree_eq_of_birat_semiconj e.hom
          (e.hom.bijective_mapOs (genericPoint X)) f (e.inv ≫ f ≫ e.hom) h1).symm
      have hgt1_e : 1 < coverDegree (e.inv ≫ f ≫ e.hom) := hdeg_e.symm ▸ hdeg
      have hdml_e : FieldDML (base K) (e.inv ≫ f ≫ e.hom) hcomm_e :=
        hmin.2 K (e.inv ≫ f ≫ e.hom) hcomm_e hgt1_e
      have hiter_e : ∀ (m : ℕ) (z : X),
          (⇑(e.inv ≫ f ≫ e.hom))^[m] (e.hom z) = e.hom ((⇑f)^[m] z) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro z
          rw [Function.iterate_succ_apply', ihm, Function.iterate_succ_apply']
          rw [← Scheme.Hom.comp_apply e.hom (e.inv ≫ f ≫ e.hom), ← Category.assoc,
            Iso.hom_inv_id, Category.id_comp]
          rfl
      intro L _ P z Y hY
      let P' : Sp L ⟶ space K := P ≫ e.hom
      have hP' : P' ≫ base K = P ≫ π := by
        change (P ≫ e.hom) ≫ base K = P ≫ π
        rw [Category.assoc, he]
      let q : pullback (base K) (P' ≫ base K) ⟶ pullback π (P ≫ π) :=
        pullback.lift (pullback.fst (base K) (P' ≫ base K) ≫ e.inv) (pullback.snd _ _) (by
          rw [Category.assoc (pullback.fst _ _), he_inv, ← Category.assoc, pullback.condition,
            hP', Category.assoc])
      have hq_p (n : ℕ) :
          q (Extension.iteratePoint (base K) (e.inv ≫ f ≫ e.hom) hcomm_e P' n z) =
            Extension.iteratePoint π f hf P n z := by
        have hiter_inv (m : ℕ) :
            morphismIterate (e.inv ≫ f ≫ e.hom) m ≫ e.inv = e.inv ≫ morphismIterate f m := by
          induction m with
          | zero =>
            change (𝟙 _) ≫ e.inv = e.inv ≫ (𝟙 _)
            simp only [Category.id_comp, Category.comp_id]
          | succ m ihm =>
            change ((morphismIterate (e.inv ≫ f ≫ e.hom) m) ≫ (e.inv ≫ f ≫ e.hom)) ≫ e.inv =
              e.inv ≫ ((morphismIterate f m) ≫ f)
            rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
              Category.comp_id, ← Category.assoc, ihm, Category.assoc]
        have hq_eq : Extension.iteratePoint (base K) (e.inv ≫ f ≫ e.hom) hcomm_e P' n ≫ q =
            Extension.iteratePoint π f hf P n := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            unfold Extension.iteratePoint
            rw [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, hiter_inv n,
              ← Category.assoc]
            change (P ≫ e.hom) ≫ e.inv ≫ morphismIterate f n = P ≫ morphismIterate f n
            rw [Category.assoc, Iso.hom_inv_id_assoc]
          · rw [Category.assoc, pullback.lift_snd]
            unfold Extension.iteratePoint
            rw [pullback.lift_snd, pullback.lift_snd]
        exact congrArg (fun φ : Sp L ⟶ pullback π (P ≫ π) => φ z) hq_eq
      have hdml_L := hdml_e L P' z ((⇑q) ⁻¹' Y) (hY.preimage q.continuous)
      obtain ⟨p_per, hp_pos, hper⟩ := hdml_L
      refine ⟨p_per, hp_pos, ?_⟩
      filter_upwards [hper] with n hn
      rwa [Set.mem_preimage, Set.mem_preimage, hq_p (n + p_per), hq_p n] at hn
    · exact surface_fieldDML_of_qEff_canonical π dim hqeff f hf
  · exact surface_fieldDML_of_coverDegree_le_one π f hf (Nat.le_of_not_lt hdeg)

/-- **§9 Minimal-surface reduction (`FieldDML` over an algebraically closed field `K`)**:
given Castelnuovo contractibility of every `(-1)`-curve, `EnriquesManinClassification`, and
`MinimalSurfaceExpandingDML`, every surjective endomorphism of any smooth projective
surface over an algebraically closed field of characteristic zero satisfies `FieldDML`. -/
theorem minimal_surface_reduction_fieldDML
    (hcast : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
      (x : X), IsMinusOneCurve π dim x → Nonempty (CastelnuovoContraction π dim x))
    (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hsurj : AlgebraicGeometry.Surjective f) :
    FieldDML π f hf := by
  suffices hstrong : ∀ (r : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
      (dim : topologicalKrullDim X = 2)
      (_hr : Module.finrank ℝ (NOne X) ≤ r)
      (f : X ⟶ X) (hf : f ≫ π = π) (_hsurj : AlgebraicGeometry.Surjective f),
      FieldDML π f hf by
    exact hstrong (Module.finrank ℝ (NOne X)) K X π dim le_rfl f hf hsurj
  intro r
  induction r with
  | zero =>
    intro K _ _ _ X _ π _ _ _ dim hr f hf hsurj_f
    have := IsProjective.isProper π
    have : Module.Finite ℝ (NOne X) := nOne_finite π
    have hfin_rank : Module.finrank ℝ (NOne X) = 0 := Nat.eq_zero_of_le_zero hr
    obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
    have hnum_zero : DML.HodgeIndex.numClass H = 0 := by
      have := Module.finrank_zero_iff.mp hfin_rank
      exact Subsingleton.elim _ _
    have hHself : intersection π dim H H = 0 := by
      have h1 := intersectionBilinear_numClass π dim H H
      change intersectionBilinear π dim (DML.HodgeIndex.numClass H) (DML.HodgeIndex.numClass H) =
        (intersection π dim H H : ℝ) at h1
      rw [hnum_zero, map_zero] at h1
      exact_mod_cast h1.symm
    have hpos : 0 < intersection π dim H H := ample_intersection_pos π dim hH
    omega
  | succ r ih =>
    intro K _ _ _ X _ π _ _ _ dim hr f hf hsurj_f
    have := IsProjective.isProper π
    have hdom : IsDominant f := ⟨hsurj_f.surj.denseRange⟩
    have hfin : IsFinite f := surface_dominant_finite π dim.le f hf
    by_cases hdeg : 1 < coverDegree f
    · by_cases hminX : NoMinusOneCurves π dim
      · exact minimal_surface_no_minus_one_fieldDML hEM hmin π dim hminX f hf hsurj_f
      · unfold NoMinusOneCurves at hminX
        push Not at hminX
        obtain ⟨x, hx⟩ := hminX
        obtain ⟨C⟩ := hcast K X π dim x hx
        have := C.proj_s.isProper
        obtain ⟨n, hn, g, hg, _, hgfin, hgdom, _, hDML⟩ :=
          castelnuovo_descent_finite π dim f hf hdeg hx C
        have hg_surj : AlgebraicGeometry.Surjective g :=
          surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range
        exact hDML hg (ih K C.Y C.ρ C.dimY (Nat.le_of_lt_succ (lt_of_lt_of_le (C.nOne_finrank_lt hx) hr)) g hg hg_surj)
    · exact surface_fieldDML_of_coverDegree_le_one π f hf (Nat.le_of_not_lt hdeg)

/-- **§9 Minimal-surface reduction (`SchemeDML` form)**. -/
theorem minimal_surface_reduction_schemeDML
    (hcast : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
      (x : X), IsMinusOneCurve π dim x → Nonempty (CastelnuovoContraction π dim x))
    (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hsurj : AlgebraicGeometry.Surjective f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (minimal_surface_reduction_fieldDML hcast hEM hmin π dim f hf hsurj)

end MinimalModelReduction

end DML.Surface
