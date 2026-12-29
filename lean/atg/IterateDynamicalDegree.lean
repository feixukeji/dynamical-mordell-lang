import SurfaceIntersectionPairing
import IntersectionProjectionFormula
import EffectivePrimePresentation
import AmpleIntersection
import GeometricFinite
import OrbitPairs
import Remaining
import GenericSheets
import NumericFinitePull
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Iterate dynamical degree on smooth projective surfaces

Core infrastructure for §13:
1. `exists_smooth_model` (for smooth projective integral surfaces), together with
   `exists_smooth_resolution` and `exists_smooth_graph_model` for projective integral
   surfaces over a characteristic-zero field.
   Note: for a singular normal projective surface `S`, an arbitrary dominant self-morphism
   `f : S ⟶ S` need not lift to an endomorphism of a smooth model `r : S' ⟶ S`
   (`f' ≫ r = r ≫ f`), since `f` can map a singular point to a smooth point, forcing any
   finite lift to contract the exceptional curve over the singular point (e.g. the quadric
   cone `S = {U V = W^2} ⊂ ℙ^3` with `f([U:V:W:T]) = [(W-T)^2 : V^2 : (W-T)V : U^2]`).
   The graph-resolution model `exists_smooth_graph_model` (`q = p ≫ f` on a smooth
   projective surface `S'` with birational projective `p : S' ⟶ S` and dominant projective
   `q : S' ⟶ S`) holds in full generality, and on smooth projective surfaces
   `exists_smooth_model` holds directly.
2. `submultiplicative_iterate_degree`: submultiplicativity
   `d (m + n) ≤ C * d m * d n` for `d n = ((f^n)^* H · H)` on a smooth projective
   integral surface over an algebraically closed field of characteristic zero, via
   `PrimeNOne S` (`primeNOne_finite`, `primePull_class`), nondegeneracy of the
   intersection pairing on `PrimeNOne S`, and nef-cone coordinate bounds.
3. `tendsto_root_iterate_degree`: existence of the first dynamical degree
   `lam = lim_{n→∞} d_n^(1/n) ≥ 1` and the equivalent ratio limit
   `lim_{s→∞} (d_{2s} / (3 d_s))^(1/s) = lam`, via Mathlib's `Subadditive.tendsto_lim`.
-/

noncomputable section

namespace DML.HeightGrowth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard DML.Numeric

/-! ## Part 1: Smooth models and birational graph lifts -/

section SmoothModels

variable {K : Type} [Field K] [CharZero K]

private local instance {S : Scheme.{0}} (π : S ⟶ Sp K) [IsProjective π] :
    LocallyOfFinitePresentation π := by
  have := IsProjective.isProper π
  have : IsQuasiProjective π := IsProjective.isQuasiProjective π
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

omit [CharZero K] in
/-- On a smooth projective integral surface, any dominant self-morphism already acts on
a smooth projective model with the trivial birational identity. -/
theorem exists_smooth_model {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (π : S ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim S = 2)
    (f : S ⟶ S) [IsDominant f] (hf : f ≫ π = π) :
    ∃ (S' : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S')
      (π' : S' ⟶ Sp K) (_ : IsProjective π') (_ : Smooth π')
      (r : S' ⟶ S) (_ : IsProjective r) (_ : Birat r)
      (f' : S' ⟶ S') (_ : IsDominant f'),
      topologicalKrullDim S' = 2 ∧ f' ≫ π' = π' ∧ f' ≫ r = r ≫ f :=
  ⟨S, inferInstance, π, inferInstance, inferInstance, 𝟙 S, inferInstance, Birat.id S,
    f, inferInstance, dim, hf, by simp⟩

/-- Every projective integral surface in characteristic zero admits a smooth projective
birational resolution isomorphic over its smooth locus. -/
theorem exists_smooth_resolution {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (π : S ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim S = 2) :
    ∃ (S' : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S')
      (π' : S' ⟶ Sp K) (_ : IsProjective π') (_ : Smooth π')
      (r : S' ⟶ S) (_ : IsProjective r) (_ : Birat r),
      topologicalKrullDim S' = 2 ∧ π' = r ≫ π ∧ IsIso (r ∣_ π.smoothLocus) := by
  have := IsProjective.isProper π
  obtain ⟨Y, r, hr, hriso⟩ :=
    exists_resolves_projective π isClosed_empty (Set.empty_ne_univ (α := S))
  have := hr.integral
  have hproj : IsProjective (r ≫ π) := hr.projective
  have hsm : Smooth (r ≫ π) := hr.snc.smooth
  have hb : Birat r := hr.birat
  have := hb.isDominant
  have hdimY : topologicalKrullDim Y = 2 := by
    obtain ⟨U, j, _, _, _, _⟩ := hb
    have : Nonempty U := j.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion j
    exact (dim_open (r ≫ π) j).symm.trans ((dim_open π (j ≫ r)).trans dim)
  have hrproj : IsProjective r := hr.projective_map
  have hW : (π.smoothLocus ⊓ ⟨_, isClosed_empty.isOpen_compl⟩) = π.smoothLocus := by
    ext x; simp
  rw [hW] at hriso
  exact ⟨Y, inferInstance, r ≫ π, hproj, hsm, r, hrproj, hb, hdimY, rfl, hriso⟩

/-- For any dominant self-morphism of a projective integral surface in characteristic zero,
there exists a smooth projective integral surface dominating `S` via a birational
projective morphism `p : S' ⟶ S` and a dominant projective morphism `q : S' ⟶ S`
satisfying `q = p ≫ f`. -/
theorem exists_smooth_graph_model {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (π : S ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim S = 2)
    (f : S ⟶ S) [IsDominant f] (hf : f ≫ π = π) :
    ∃ (S' : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S')
      (π' : S' ⟶ Sp K) (_ : IsProjective π') (_ : Smooth π')
      (p q : S' ⟶ S) (_ : IsProjective p) (_ : IsProjective q)
      (_ : Birat p) (_ : IsDominant q),
      topologicalKrullDim S' = 2 ∧ p ≫ π = π' ∧ q ≫ π = π' ∧ q = p ≫ f := by
  have := IsProjective.isProper π
  obtain ⟨Y, r, hr, _⟩ :=
    exists_resolves_projective π isClosed_empty (Set.empty_ne_univ (α := S))
  have := hr.integral
  have := hr.projective
  have := hr.proper_comp
  have := hr.snc.smooth
  have hrproj : IsProjective r := hr.projective_map
  have := IsProjective.isProper r
  have := hr.birat.isDominant
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  have hhit : ∃ y : Y, (r ≫ f) y ∈ isoLocus r := by
    obtain ⟨s, hs⟩ := hr.birat.dense_isoLocus.nonempty
    have hcl := mem_closure_iff.mp (show s ∈ closure (Set.range (⇑(r ≫ f))) from
      (inferInstance : IsDominant (r ≫ f)).denseRange s)
    obtain ⟨s', hs'iso, ⟨y, hy⟩⟩ := hcl (isoLocus r) (isoLocus r).isOpen hs
    exact ⟨y, hy.symm ▸ hs'iso⟩
  obtain ⟨Γ, b₁, b₂, hΓint, _, hb₁birat, hbcomm⟩ := exists_birat_lift r (r ≫ f) hhit
  have := hΓint
  have : IsProper (b₁ ≫ r ≫ π) := inferInstance
  have : Nonempty Γ := hb₁birat.isDominant.denseRange.nonempty
  obtain ⟨Z, ρ, hρ⟩ := exists_resolves (b₁ ≫ r ≫ π) isClosed_empty
    (Set.empty_ne_univ (α := Γ))
  have := hρ.integral
  have hπZ : IsProjective (ρ ≫ b₁ ≫ r ≫ π) := by
    have h := hρ.projective
    rwa [← Category.assoc] at h
  have hsmZ : Smooth (ρ ≫ b₁ ≫ r ≫ π) := hρ.snc.smooth
  have hdimY : topologicalKrullDim Y = 2 := by
    obtain ⟨U, j, _, _, _, _⟩ := hr.birat
    have : Nonempty U := j.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion j
    exact (dim_open (r ≫ π) j).symm.trans ((dim_open π (j ≫ r)).trans dim)
  have hdimΓ : topologicalKrullDim Γ = 2 := by
    obtain ⟨U, j, _, _, _, _⟩ := hb₁birat
    have : Nonempty U := j.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion j
    exact (dim_open (b₁ ≫ r ≫ π) j).symm.trans ((dim_open (r ≫ π) (j ≫ b₁)).trans hdimY)
  have hdimZ : topologicalKrullDim Z = 2 := by
    obtain ⟨U, j, _, _, _, _⟩ := hρ.birat
    have : Nonempty U := j.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion j
    exact (dim_open (ρ ≫ b₁ ≫ r ≫ π) j).symm.trans ((dim_open (b₁ ≫ r ≫ π) (j ≫ ρ)).trans hdimΓ)
  let p : Z ⟶ S := ρ ≫ b₁ ≫ r
  let q : Z ⟶ S := ρ ≫ b₂ ≫ r
  have hpq : q = p ≫ f := by
    dsimp [p, q]
    rw [Category.assoc, Category.assoc, hbcomm, ← Category.assoc]
  have hqπ : q ≫ π = ρ ≫ b₁ ≫ r ≫ π := by
    rw [hpq]
    dsimp [p]
    rw [Category.assoc, Category.assoc, Category.assoc, hf]
  have hp_proj : IsProjective p := by
    have : IsProjective (p ≫ π) := hπZ
    exact IsProjective.of_comp p π
  have hq_proj : IsProjective q := by
    have : IsProjective (q ≫ π) := hqπ ▸ hπZ
    exact IsProjective.of_comp q π
  have hp_birat : Birat p := (hρ.birat.comp hb₁birat).comp hr.birat
  have hq_dom : IsDominant q := by
    have : IsDominant b₁ := hb₁birat.isDominant
    have : IsDominant ρ := hρ.birat.isDominant
    have : IsProper ((b₁ ≫ r ≫ f) ≫ π) := by
      rw [Category.assoc, Category.assoc, hf]; infer_instance
    have : IsProper (b₁ ≫ r ≫ f) := IsProper.of_comp (b₁ ≫ r ≫ f) π
    have h1 : IsDominant (b₁ ≫ r ≫ f) := inferInstance
    have h2 : IsDominant (b₂ ≫ r) := by rw [hbcomm]; exact h1
    have hpb2r : IsProper (b₂ ≫ r) := by rw [hbcomm]; infer_instance
    have hpb2 : IsProper b₂ := IsProper.of_comp b₂ r
    have hρprop : IsProper ρ := hρ.proper
    have : IsProper (ρ ≫ b₂) := by
      let _ := hpb2; let _ := hρprop; infer_instance
    have h3 : IsDominant (ρ ≫ b₂ ≫ r) := inferInstance
    have hWcl : IsClosed (Set.range ⇑(ρ ≫ b₂)) := (ρ ≫ b₂).isClosedMap.isClosed_range
    have hsub1 : Set.range ⇑q ⊆ r '' Set.range ⇑(ρ ≫ b₂) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨(ρ ≫ b₂) z, ⟨z, rfl⟩, rfl⟩
    have hsub2 : r '' Set.range ⇑(ρ ≫ b₂) ⊆ Set.range ⇑q := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    have hrW : r '' Set.range ⇑(ρ ≫ b₂) = Set.univ := by
      have hcl_im : IsClosed (r '' Set.range ⇑(ρ ≫ b₂)) := r.isClosedMap _ hWcl
      have hne : (r '' Set.range ⇑(ρ ≫ b₂))ᶜ = ∅ := by
        by_contra hcompl
        have hopen : IsOpen (r '' Set.range ⇑(ρ ≫ b₂))ᶜ := hcl_im.isOpen_compl
        have hne' : ((r '' Set.range ⇑(ρ ≫ b₂))ᶜ).Nonempty := Set.nonempty_iff_ne_empty.mpr hcompl
        obtain ⟨s, hs1, hs2⟩ := h3.denseRange.inter_open_nonempty _ hopen hne'
        exact hs1 (hsub1 hs2)
      exact Set.compl_empty_iff.mp hne
    have hW_univ : Set.range ⇑(ρ ≫ b₂) = Set.univ := by
      by_contra hne
      have hcompl_ne : ((Set.range ⇑(ρ ≫ b₂))ᶜ : Set Y).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr (fun e => hne (Set.compl_empty_iff.mp e))
      obtain ⟨y, hyW, hyU⟩ :=
        hr.birat.dense_preimage_isoLocus.inter_open_nonempty _ hWcl.isOpen_compl hcompl_ne
      obtain ⟨y', hy'W, hy'r⟩ : ∃ y' ∈ Set.range ⇑(ρ ≫ b₂), r y' = r y := by
        have : r y ∈ r '' Set.range ⇑(ρ ≫ b₂) := hrW ▸ trivial
        exact this
      obtain ⟨V, hViso, hyV⟩ := (mem_isoLocus (f := r)).mp hyU
      have hy'V : r y' ∈ V := hy'r.symm ▸ hyV
      have hhom : (r ∣_ V) ≫ inv (r ∣_ V) = 𝟙 (r ⁻¹ᵁ V : Scheme.{0}) := IsIso.hom_inv_id (r ∣_ V)
      have hbase : ∀ z (hz : r z ∈ V), ((r ∣_ V).base ⟨z, hz⟩).1 = r z := fun z hz => by
        have hι := r.resLE_comp_ι (U := V) (V := r ⁻¹ᵁ V) le_rfl
        rw [Scheme.Hom.resLE_eq_morphismRestrict] at hι
        exact congrArg (fun φ : (r ⁻¹ᵁ V : Scheme.{0}) ⟶ S => φ ⟨z, hz⟩) hι
      have hpt : ((r ∣_ V) ≫ inv (r ∣_ V)).base ⟨y', hy'V⟩ =
          ((r ∣_ V) ≫ inv (r ∣_ V)).base ⟨y, hyV⟩ := by
        change (inv (r ∣_ V)).base ((r ∣_ V).base ⟨y', hy'V⟩) =
          (inv (r ∣_ V)).base ((r ∣_ V).base ⟨y, hyV⟩)
        congr 1
        exact Subtype.ext ((hbase y' hy'V).trans (hy'r.trans (hbase y hyV).symm))
      rw [hhom] at hpt
      have heq : y' = y := congrArg Subtype.val hpt
      exact hyW (heq ▸ hy'W)
    have hq_univ : Set.range ⇑q = Set.univ := by
      ext s
      simp only [Set.mem_univ, iff_true]
      exact hsub2 (hrW ▸ Set.mem_univ s)
    exact ⟨by rw [DenseRange, hq_univ]; exact dense_univ⟩
  exact ⟨Z, inferInstance, p ≫ π, hπZ, hsmZ, p, q, hp_proj, hq_proj, hp_birat, hq_dom,
    hdimZ, rfl, hqπ, hpq⟩

end SmoothModels

/-! ## Part 2: Iterate degrees, bilinear intersection form, and submultiplicativity -/

section IterateDegree

private theorem iterate_finite {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] (n : ℕ) :
    IsFinite (morphismIterate f n) := by
  induction n with
  | zero => rw [morphismIterate]; infer_instance
  | succ n ih => rw [morphismIterate]; infer_instance

private theorem finite_coverDegree_pos {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (g : X ⟶ X) [IsFinite g] [IsDominant g] : 0 < coverDegree g := by
  unfold coverDegree
  have hg : IsFinite (Sp.map g.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square g) inferInstance
  have hfin : @Module.Finite X.Fn X.Fn _ _ (g.mapFn.toAlgebra).toModule :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom g.mapFn)).mp hg
  exact @Module.finrank_pos X.Fn X.Fn _ _ (g.mapFn.toAlgebra).toModule
    inferInstance hfin inferInstance inferInstance inferInstance

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (π : S ⟶ Sp k) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim S = 2)

/-- The `n`-th iterate intersection degree `d n = ((f^n)^* H · H)`. -/
def iterateDegree (f : S ⟶ S) (H : S.Line) (n : ℕ) : ℤ :=
  intersection π dim ((morphismIterate f n).lineMap H) H

include π in
omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [Smooth π] in
private theorem weight_nonneg_of_globallyGenerated {A : S.Line} (hA : A.GloballyGenerated)
    {x : S} (hx : Order.height x = 1) : 0 ≤ weight A x := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have hdim : topologicalKrullDim (locus x) = 1 := locus_dim x hx
  have : Nontrivial (locus x) := nontrivial_of_dim (by rw [hdim]; decide)
  obtain ⟨s, hs, z, hz⟩ := (hA.pull (incl x)).eff
  have hn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  rw [weight, degree_eq_zeros (incl x ≫ π) hdim hs hn]
  exact Int.natCast_nonneg _

omit [CharZero k] in
private theorem intersection_nonneg_of_eff_of_globallyGenerated {E A : S.Line}
    (hE : OAI.NumberTheory.Vojta.Geometry.Eff E) (hA : A.GloballyGenerated) :
    0 ≤ intersection π dim E A := by
  have := IsProjective.isProper π
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace π
  have : Nontrivial S := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨s, hs, z, hz⟩ := hE
  have hn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  obtain ⟨P, hP⟩ := effective_prime_presentation π dim hs hn
  rw [intersection_eq_of_presentation π dim P A]
  exact Finset.sum_nonneg fun y hy =>
    mul_nonneg ((hP y (P.prime y hy)).2 hy).le
      (weight_nonneg_of_globallyGenerated π hA (P.prime y hy))

omit [CharZero k] in
private theorem intersection_nonneg_of_eff_of_ample {E A : S.Line}
    (hE : OAI.NumberTheory.Vojta.Geometry.Eff E) (hA : A.IsAmple) :
    0 ≤ intersection π dim E A := by
  have := IsProjective.isProper π
  obtain ⟨m, hm_pos, hmv⟩ := hA.exists_isVeryAmple π
  have h0 : 0 ≤ intersection π dim E (A ^ m) :=
    intersection_nonneg_of_eff_of_globallyGenerated π dim hE hmv.globallyGenerated
  rw [← zpow_natCast A m, intersection_zpow] at h0
  have hm_int : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
  exact nonneg_of_mul_nonneg_right h0 hm_int

omit [CharZero k] in
private theorem iterate_pullback_ample_nonneg (f : S ⟶ S) [IsDominant f]
    {A B : S.Line} (hA : A.IsAmple) (hB : B.IsAmple) (n : ℕ) :
    0 ≤ intersection π dim ((morphismIterate f n).lineMap A) B := by
  have := IsProjective.isProper π
  have := iterate_dominant f n
  obtain ⟨k, hk_pos, hkv⟩ := hA.exists_isVeryAmple π
  have heff : OAI.NumberTheory.Vojta.Geometry.Eff ((morphismIterate f n).lineMap (A ^ k)) :=
    hkv.globallyGenerated.eff.pull (morphismIterate f n)
  rw [map_pow] at heff
  have h0 : 0 ≤ intersection π dim (((morphismIterate f n).lineMap A) ^ k) B :=
    intersection_nonneg_of_eff_of_ample π dim heff hB
  have hz : intersection π dim (((morphismIterate f n).lineMap A) ^ (k : ℤ)) B =
      (k : ℤ) * intersection π dim ((morphismIterate f n).lineMap A) B := by
    rw [intersection_comm, intersection_zpow, intersection_comm]
  rw [← zpow_natCast, hz] at h0
  have hk_int : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk_pos
  exact nonneg_of_mul_nonneg_right h0 hk_int

include π in
omit [AlgebraicGeometry.IsIntegral S] [IsAlgClosed k] [CharZero k] [Smooth π] in
private theorem exists_pos_ample_div (A B : S.Line) (hA : A.IsAmple) :
    ∃ k : ℕ, 0 < k ∧ (A ^ k / B).IsAmple := by
  have := IsProjective.isProper π
  have hev := (eventually_gt_atTop (0 : ℕ)).and (hA.eventually_isAmple_mul B⁻¹)
  obtain ⟨k, hk_pos, hk_amp⟩ := hev.exists
  exact ⟨k, hk_pos, by rwa [div_eq_mul_inv]⟩

/-! ### Bilinear intersection pairing and linear pullback on `PrimeNOne S` -/

omit [IsAlgClosed k] [CharZero k] [IsProjective π] [Smooth π] in
private def evalPresentation {L : S.Line} (P : PrimePresentation L) : PrimeNOne S →ₗ[ℝ] ℝ :=
  ∑ z ∈ P.F.attach,
    (P.a z.1 : ℝ) • ((LinearMap.proj ⟨z.1, P.prime z.1 z.2⟩).comp
      (PrimeNOne S).subtype)

omit [CharZero k] in
private lemma evalPresentation_class {L : S.Line} (P : PrimePresentation L) (M : S.Line) :
    evalPresentation P (primeClass M) = (intersection π dim L M : ℝ) := by
  classical
  rw [intersection_eq_of_presentation π dim P M]
  simp only [evalPresentation, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul]
  change ∑ z ∈ P.F.attach, (P.a z.1 : ℝ) * (weight M z.1 : ℝ) =
    ((∑ z ∈ P.F, P.a z * weight M z : ℤ) : ℝ)
  rw [Int.cast_sum, Finset.sum_attach P.F fun z => (P.a z : ℝ) * (weight M z : ℝ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  push_cast
  rfl

omit [IsAlgClosed k] [CharZero k] in
private def classPair (L : S.Line) : PrimeNOne S →ₗ[ℝ] ℝ :=
  evalPresentation (primePresentation π dim L)

omit [CharZero k] in
private lemma classPair_class (L M : S.Line) :
    classPair π dim L (primeClass M) = (intersection π dim L M : ℝ) :=
  evalPresentation_class π dim (primePresentation π dim L) M

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [IsProjective π] [Smooth π] in
private lemma mem_span_primeClass (y : PrimeNOne S) :
    y ∈ Submodule.span ℝ (Set.range (primeClass (X := S))) := by
  rcases y with ⟨v, hv⟩
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨N, rfl⟩ := hx
    exact Submodule.subset_span ⟨N, rfl⟩
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

omit [CharZero k] in
private lemma classPair_mul (L M : S.Line) :
    classPair π dim (L * M) = classPair π dim L + classPair π dim M := by
  ext y
  induction mem_span_primeClass y using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨N, rfl⟩ := hx
    simp only [LinearMap.add_apply, classPair_class,
      intersection_comm π dim (L * M) N, intersection_mul,
      intersection_comm π dim L N, intersection_comm π dim M N, Int.cast_add]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => simp [ha]

omit [CharZero k] in
private lemma classPair_eq_zero_of_primeDegree {L : S.Line} (h : primeDegree L = 0) :
    classPair π dim L = 0 := by
  ext y
  induction mem_span_primeClass y using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, rfl⟩ := hx
    simp only [LinearMap.zero_apply, classPair_class]
    have hwt : ∀ z : S, Order.height z = 1 → weight L z = weight (1 : S.Line) z := by
      intro z hz
      have hz' : (weight L z : ℝ) = 0 := congrFun h ⟨z, hz⟩
      have h1 : weight (1 : S.Line) z = 0 := by
        have := weight_mul_prime π hz (1 : S.Line) 1
        rw [one_mul] at this
        omega
      have h1r : (weight L z : ℝ) = (weight (1 : S.Line) z : ℝ) := by
        rw [h1, Int.cast_zero, hz']
      exact_mod_cast h1r
    have h0 : intersection π dim L M = 0 := by
      rw [intersection_comm, intersection_numeric π dim L 1 M hwt,
        show (1 : S.Line) = M ^ (0 : ℤ) from (zpow_zero M).symm, intersection_zpow]
      simp
    simp [h0]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [Smooth π] in
private lemma primeClass_mul (π : S ⟶ Sp k) [IsProjective π] (M N : S.Line) :
    primeClass (M * N) = primeClass M + primeClass N := by
  apply Subtype.ext
  funext x
  change (weight (M * N) x.1 : ℝ) = (weight M x.1 : ℝ) + (weight N x.1 : ℝ)
  exact_mod_cast weight_mul_prime π x.2 M N

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [Smooth π] in
private lemma primeClass_one (π : S ⟶ Sp k) [IsProjective π] : primeClass (1 : S.Line) = 0 := by
  apply Subtype.ext
  funext x
  have := weight_mul_prime π x.2 (1 : S.Line) 1
  rw [one_mul] at this
  change (weight (1 : S.Line) x.1 : ℝ) = 0
  have h0 : weight (1 : S.Line) x.1 = 0 := by omega
  exact_mod_cast h0

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [IsProjective π] [Smooth π] in
private def primeOfNOne : NOne S →ₗ[ℝ] PrimeNOne S :=
  (LinearMap.pi fun x : PrimePoint S =>
    (LinearMap.proj (⟨locus x.1, inferInstance, locus_dim x.1 x.2, incl x.1, inferInstance⟩ :
      Test S)).comp (NOne S).subtype).codRestrict (PrimeNOne S) (by
    rintro ⟨w, hv⟩
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨N, rfl⟩ := ha
      exact Submodule.subset_span ⟨N, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha)

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] in
private lemma primeOfNOne_numClass (L : S.Line) :
    primeOfNOne (numClass L) = primeClass L := rfl

include π in
/-- Linear extension of `L ↦ classPair π dim L` to `NOne S`. -/
private def intersectionLinearNOne : NOne S →ₗ[ℝ] PrimeNOne S →ₗ[ℝ] ℝ :=
  let p := Finsupp.linearCombination ℝ (numClass (X := S))
  let q := Finsupp.linearCombination ℝ (fun L : S.Line => classPair π dim L)
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.map_injective_of_injective (NOne S).subtype_injective
    rw [Finsupp.range_linearCombination, Submodule.map_subtype_top,
      Submodule.map_span, ← Set.range_comp]
    rfl
  have hle : LinearMap.ker p ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext y
    let dy : Additive S.Line →+ ℝ :=
      AddMonoidHom.mk' (fun L => classPair π dim L.toMul y)
        (fun L M => by
          change classPair π dim (L.toMul * M.toMul) y =
            classPair π dim L.toMul y + classPair π dim M.toMul y
          rw [classPair_mul, LinearMap.add_apply])
    let ker' : ∀ L : S.Line, degrees L = 0 → dy (Additive.ofMul L) = 0 := fun L hL => by
      change classPair π dim L y = 0
      have hp0 : primeDegree L = 0 := by
        have h1 : primeOfNOne (numClass L) = 0 := by
          rw [primeOfNOne_numClass]
          apply Subtype.ext; funext x
          exact congrFun hL ⟨locus x.1, inferInstance, locus_dim x.1 x.2, incl x.1, inferInstance⟩
        ext x
        exact congrFun (congrArg Subtype.val h1) x
      rw [classPair_eq_zero_of_primeDegree π dim hp0, LinearMap.zero_apply]
    obtain ⟨F, hF⟩ := Numerical.extends_linear (degrees_mul π) dy ker'
    have hF0 : F (p x) = 0 := by rw [hx, map_zero]
    have hFq : F (p x) = (q x) y := by
      simp only [p, q, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun L _ => ?_
      congr 1
      exact hF L
    exact hFq.symm.trans hF0
  ((LinearMap.ker p).liftQ q hle).comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap

omit [CharZero k] in
private lemma intersectionLinearNOne_numClass (L : S.Line) :
    intersectionLinearNOne π dim (numClass L) = classPair π dim L := by
  let p := Finsupp.linearCombination ℝ (numClass (X := S))
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.map_injective_of_injective (NOne S).subtype_injective
    rw [Finsupp.range_linearCombination, Submodule.map_subtype_top,
      Submodule.map_span, ← Set.range_comp]
    rfl
  have hpL : p (Finsupp.single L 1) = numClass L := by simp [p]
  unfold intersectionLinearNOne
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← hpL]
  have hsymm : (p.quotKerEquivOfSurjective hp).symm (p (Finsupp.single L 1)) =
      Submodule.Quotient.mk (Finsupp.single L 1) := by
    apply (p.quotKerEquivOfSurjective hp).injective
    simp
  rw [hsymm]
  simp [p]

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] in
private lemma primeOfNOne_surjective : Function.Surjective (primeOfNOne (S := S)) := by
  intro y
  induction mem_span_primeClass y using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨L, rfl⟩ := ha
    exact ⟨numClass L, primeOfNOne_numClass L⟩
  | zero => exact ⟨0, map_zero _⟩
  | add a b _ _ ha hb =>
    rcases ha with ⟨va, hva⟩
    rcases hb with ⟨vb, hvb⟩
    exact ⟨va + vb, by rw [map_add, hva, hvb]⟩
  | smul c a _ ha =>
    rcases ha with ⟨va, hva⟩
    exact ⟨c • va, by rw [map_smul, hva]⟩

include π in
/-- Symmetric bilinear intersection pairing on `PrimeNOne S`, descended from `NOne S`
along the surjective restriction `primeOfNOne : NOne S →ₗ[ℝ] PrimeNOne S`. -/
private def intersectionBilinear : PrimeNOne S →ₗ[ℝ] PrimeNOne S →ₗ[ℝ] ℝ :=
  let r := primeOfNOne (S := S)
  let p := Finsupp.linearCombination ℝ (numClass (X := S))
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.map_injective_of_injective (NOne S).subtype_injective
    rw [Finsupp.range_linearCombination, Submodule.map_subtype_top,
      Submodule.map_span, ← Set.range_comp]
    rfl
  have hr : Function.Surjective r := primeOfNOne_surjective
  have hle : LinearMap.ker r ≤ LinearMap.ker (intersectionLinearNOne π dim) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    obtain ⟨w, rfl⟩ := hp v
    ext y
    have hpair : ∀ M : S.Line, intersectionLinearNOne π dim (p w) (primeClass M) = 0 := by
      intro M
      have hsym : ∀ L : S.Line,
          intersectionLinearNOne π dim (numClass L) (primeClass M) =
            classPair π dim M (primeClass L) := fun L => by
        rw [intersectionLinearNOne_numClass, classPair_class, classPair_class, intersection_comm]
      have h0 : classPair π dim M (r (p w)) = 0 := by
        unfold classPair evalPresentation
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hz : (r (p w)).val ⟨z.1, (primePresentation π dim M).prime z.1 z.2⟩ = 0 :=
          congrFun (congrArg Subtype.val hv) ⟨z.1, (primePresentation π dim M).prime z.1 z.2⟩
        change ((primePresentation π dim M).a z.1 : ℝ) * (r (p w)).val _ = 0
        rw [hz, mul_zero]
      rw [← h0]
      simp only [p, r, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, primeOfNOne_numClass, hsym]
    induction mem_span_primeClass y using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨M, rfl⟩ := ha
      exact hpair M
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  let Φ : PrimeNOne S →ₗ[ℝ] PrimeNOne S →ₗ[ℝ] ℝ :=
    ((LinearMap.ker r).liftQ (intersectionLinearNOne π dim) hle).comp
      (r.quotKerEquivOfSurjective hr).symm.toLinearMap
  LinearMap.mk₂ ℝ
    (fun x y => Φ x y)
    (fun x₁ x₂ y => by rw [map_add, LinearMap.add_apply])
    (fun c x y => by rw [map_smul, LinearMap.smul_apply])
    (fun x y₁ y₂ => by rw [map_add])
    (fun c x y => by rw [map_smul])

omit [CharZero k] in
private lemma intersectionBilinear_class (L M : S.Line) :
    intersectionBilinear π dim (primeClass L) (primeClass M) = (intersection π dim L M : ℝ) := by
  let r := primeOfNOne (S := S)
  have hr : Function.Surjective r := primeOfNOne_surjective
  have hrL : r (numClass L) = primeClass L := primeOfNOne_numClass L
  unfold intersectionBilinear
  dsimp only [LinearMap.mk₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← hrL]
  have hsymm : (r.quotKerEquivOfSurjective hr).symm (r (numClass L)) =
      Submodule.Quotient.mk (numClass L) := by
    apply (r.quotKerEquivOfSurjective hr).injective
    simp
  rw [hsymm, Submodule.liftQ_apply]
  change intersectionLinearNOne π dim (numClass L) (primeClass M) = _
  rw [intersectionLinearNOne_numClass, classPair_class]

omit [CharZero k] in
private lemma intersectionBilinear_symm (x y : PrimeNOne S) :
    intersectionBilinear π dim x y = intersectionBilinear π dim y x := by
  induction mem_span_primeClass x using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨L, rfl⟩ := ha
    induction mem_span_primeClass y using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨M, rfl⟩ := hb
      rw [intersectionBilinear_class, intersectionBilinear_class, intersection_comm]
    | zero => simp
    | add b₁ b₂ _ _ hb₁ hb₂ => simp [hb₁, hb₂]
    | smul c b _ hb => simp [hb]
  | zero => simp
  | add a₁ a₂ _ _ ha₁ ha₂ => simp [ha₁, ha₂]
  | smul c a _ ha => simp [ha]

omit [CharZero k] in
include π in
private lemma eq_zero_of_forall_class_eq_zero (y : PrimeNOne S)
    (hy : ∀ L : S.Line, intersectionBilinear π dim (primeClass L) y = 0) : y = 0 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_primeClass y)
  apply Subtype.ext
  funext x
  have hsum : intersectionBilinear π dim (primeClass (primeLine x.1)) y = y.val x := by
    have h1 : intersectionBilinear π dim (primeClass (primeLine x.1)) y =
        ∑ L ∈ c.support, c L * (weight L x.1 : ℝ) := by
      rw [← hc, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [map_smul, intersectionBilinear_class, intersection_prime π dim x.2]
      simp
    have h2 : y.val x = ∑ L ∈ c.support, c L * (weight L x.1 : ℝ) := by
      rw [← hc, Finsupp.sum]
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul]
      rfl
    exact h1.trans h2.symm
  rw [← hsum, hy (primeLine x.1)]
  rfl

/-! ### Ample decomposition and nef-cone coordinate bounds on `PrimeNOne S` -/

include π in
omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [Smooth π] in
private lemma primeClass_eq_sub_ample (L : S.Line) :
    ∃ P Q : S.Line, P.IsAmple ∧ Q.IsAmple ∧ primeClass L = primeClass P - primeClass Q := by
  have := IsProjective.isProper π
  obtain ⟨A, hA⟩ := IsProjective.exists_isVeryAmple π
  have hAamp := ample_of_very hA
  obtain ⟨t, htL, ht1⟩ := (hAamp.eventually_isAmple_mul L |>.and
    (hAamp.eventually_isAmple_mul (1 : S.Line))).exists
  exact ⟨A ^ t * L, A ^ t, htL, by simpa only [mul_one] using ht1, by
    rw [primeClass_mul π, add_sub_cancel_left]⟩

omit [AlgebraicGeometry.IsIntegral S] [IsAlgClosed k] [CharZero k] [Smooth π] in
/-- Every vector in `PrimeNOne S` is a finite real linear combination of `primeClass L`. -/
private lemma exists_finsupp_primeClass (x : PrimeNOne S) :
    ∃ c : S.Line →₀ ℝ, c.sum (fun L r => r • primeClass L) = x :=
  Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_primeClass x)

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [Smooth π] in
private lemma primeClass_inv_eq_neg (π : S ⟶ Sp k) [IsProjective π] (A : S.Line) :
    primeClass A⁻¹ = -primeClass A := by
  have h : primeClass A + primeClass A⁻¹ = 0 := by
    rw [← primeClass_mul π, mul_inv_cancel, primeClass_one π]
  exact eq_neg_of_add_eq_zero_right h

omit [AlgebraicGeometry.IsIntegral S] [CharZero k] [Smooth π] in
private lemma primeClass_nsmul (π : S ⟶ Sp k) [IsProjective π] (A : S.Line) (k : ℕ) :
    primeClass (A ^ k) = (k : ℝ) • primeClass A := by
  induction k with
  | zero => rw [pow_zero, primeClass_one π, Nat.cast_zero, zero_smul]
  | succ k ih =>
    rw [pow_succ, primeClass_mul π, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

include π in
omit [CharZero k] in
/-- For any ample `H`, ample `A`, and dominant iterate `f^n`, `|((f^n)^* A) · H|` is
bounded by a fixed constant multiple of `((f^n)^* H) · H`. -/
private lemma abs_iterate_pullback_le (f : S ⟶ S) [IsDominant f]
    {H A : S.Line} (hH : H.IsAmple) (hA : A.IsAmple) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      |(intersection π dim ((morphismIterate f n).lineMap A) H : ℝ)| ≤
        K * (iterateDegree π dim f H n : ℝ) := by
  obtain ⟨u, hu_pos, hu_amp⟩ := exists_pos_ample_div π H A hH
  obtain ⟨v, hv_pos, hv_amp⟩ := exists_pos_ample_div π A H hA
  refine ⟨max (u : ℝ) (v : ℝ), by positivity, fun n => ?_⟩
  have hdn_nn : 0 ≤ (iterateDegree π dim f H n : ℝ) := by
    exact_mod_cast iterate_pullback_ample_nonneg π dim f hH hH n
  have hup : 0 ≤ intersection π dim ((morphismIterate f n).lineMap (H ^ u / A)) H :=
    iterate_pullback_ample_nonneg π dim f hu_amp hH n
  have hlow : 0 ≤ intersection π dim ((morphismIterate f n).lineMap (A ^ v / H)) H :=
    iterate_pullback_ample_nonneg π dim f hv_amp hH n
  have hexp1 : intersection π dim ((morphismIterate f n).lineMap (H ^ u / A)) H =
      (u : ℤ) * iterateDegree π dim f H n -
        intersection π dim ((morphismIterate f n).lineMap A) H := by
    rw [div_eq_mul_inv, ← zpow_natCast H u, map_mul, map_zpow, map_inv,
      intersection_comm π dim _ H, intersection_mul, intersection_comm π dim _ H,
      intersection_zpow, ← zpow_neg_one ((morphismIterate f n).lineMap A),
      intersection_zpow, intersection_comm π dim H ((morphismIterate f n).lineMap H)]
    unfold iterateDegree
    ring
  have hexp2 : intersection π dim ((morphismIterate f n).lineMap (A ^ v / H)) H =
      (v : ℤ) * intersection π dim ((morphismIterate f n).lineMap A) H -
        iterateDegree π dim f H n := by
    rw [div_eq_mul_inv, ← zpow_natCast A v, map_mul, map_zpow, map_inv,
      intersection_comm π dim _ H, intersection_mul, intersection_comm π dim _ H,
      intersection_zpow, ← zpow_neg_one ((morphismIterate f n).lineMap H),
      intersection_zpow, intersection_comm π dim H ((morphismIterate f n).lineMap H)]
    unfold iterateDegree
    ring
  have h1 : (intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) ≤
      (u : ℝ) * (iterateDegree π dim f H n : ℝ) := by
    have : (0 : ℝ) ≤ (u : ℝ) * (iterateDegree π dim f H n : ℝ) -
        (intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) := by
      exact_mod_cast (hexp1 ▸ hup)
    linarith
  have h2 : (iterateDegree π dim f H n : ℝ) ≤
      (v : ℝ) * (intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) := by
    have : (0 : ℝ) ≤ (v : ℝ) * (intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) -
        (iterateDegree π dim f H n : ℝ) := by
      exact_mod_cast (hexp2 ▸ hlow)
    linarith
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
  have hv_pos' : (0 : ℝ) < (v : ℝ) := by linarith
  have h1' : (intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) ≤
      max (u : ℝ) (v : ℝ) * (iterateDegree π dim f H n : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdn_nn)
  have h2' : -(max (u : ℝ) (v : ℝ) * (iterateDegree π dim f H n : ℝ)) ≤
      (intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) := by
    have hle1 : (1 : ℝ) ≤ max (u : ℝ) (v : ℝ) := hv_ge1.trans (le_max_right _ _)
    have hneg : -(intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) ≤
        (iterateDegree π dim f H n : ℝ) / (v : ℝ) := by
      rw [le_div_iff₀ hv_pos']; linarith
    have hdiv : (iterateDegree π dim f H n : ℝ) / (v : ℝ) ≤
        iterateDegree π dim f H n :=
      div_le_self hdn_nn hv_ge1
    have hneg2 : -(intersection π dim ((morphismIterate f n).lineMap A) H : ℝ) ≤
        iterateDegree π dim f H n := hneg.trans hdiv
    nlinarith [hdn_nn, hle1]
  rw [abs_le]
  exact ⟨h2', h1'⟩

omit [CharZero k] in
/-- `1 ≤ iterateDegree π dim f H n` for every `n : ℕ` when `H` is ample and `f` is finite
dominant. -/
theorem one_le_iterateDegree (f : S ⟶ S) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : S.Line} (ha : H.IsAmple) (n : ℕ) :
    1 ≤ iterateDegree π dim f H n := by
  have h0_int : 0 ≤ iterateDegree π dim f H n :=
    iterate_pullback_ample_nonneg π dim f ha ha n
  by_contra hlt
  have hzero : iterateDegree π dim f H n = 0 := by omega
  let y : PrimeNOne S := primeClass ((morphismIterate f n).lineMap H)
  have hy_zero : ∀ L : S.Line, intersectionBilinear π dim (primeClass L) y = 0 := by
    have hamp : ∀ A : S.Line, A.IsAmple → intersectionBilinear π dim (primeClass A) y = 0 := by
      intro A hA
      have hnn : 0 ≤ intersectionBilinear π dim (primeClass A) y := by
        rw [intersectionBilinear_symm, intersectionBilinear_class]
        exact_mod_cast iterate_pullback_ample_nonneg π dim f ha hA n
      obtain ⟨k, _, hk_amp⟩ := exists_pos_ample_div π H A ha
      have h0 : 0 ≤ intersectionBilinear π dim (primeClass (H ^ k / A)) y := by
        rw [intersectionBilinear_symm, intersectionBilinear_class]
        exact_mod_cast iterate_pullback_ample_nonneg π dim f ha hk_amp n
      have hdiv : primeClass (H ^ k / A) = (k : ℝ) • primeClass H - primeClass A := by
        rw [div_eq_mul_inv, primeClass_mul π, primeClass_nsmul π H k,
          primeClass_inv_eq_neg π A, sub_eq_add_neg]
      rw [hdiv, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        intersectionBilinear_class, intersection_comm π dim H] at h0
      change 0 ≤ (k : ℝ) * (iterateDegree π dim f H n : ℝ) -
        intersectionBilinear π dim (primeClass A) y at h0
      rw [hzero, Int.cast_zero, mul_zero, zero_sub] at h0
      linarith
    intro L
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := primeClass_eq_sub_ample π L
    rw [hPQ, map_sub, LinearMap.sub_apply, hamp P hP, hamp Q hQ, sub_self]
  have hself : intersection π dim ((morphismIterate f n).lineMap H)
      ((morphismIterate f n).lineMap H) = 0 := by
    have h := hy_zero ((morphismIterate f n).lineMap H)
    rw [intersectionBilinear_class] at h
    exact_mod_cast h
  have := iterate_dominant f n
  have := iterate_finite f n
  have hproj := intersection_pull_self π dim (morphismIterate f n) (iterate_over f π hf n) H
  rw [hself] at hproj
  have hcpos : (0 : ℤ) < (coverDegree (morphismIterate f n) : ℤ) := by
    exact_mod_cast finite_coverDegree_pos (morphismIterate f n)
  have hHpos : 0 < intersection π dim H H := ample_intersection_pos π dim ha
  nlinarith

include π in
omit [CharZero k] in
/-- On finite-dimensional `PrimeNOne S`, every coordinate functional `b.coord a` is represented
by intersecting with a vector `w : PrimeNOne S` via the nondegenerate pairing `B`. -/
private lemma exists_dual_coord [FiniteDimensional ℝ (PrimeNOne S)]
    (a : Fin (Module.finrank ℝ (PrimeNOne S))) :
    ∃ w : PrimeNOne S, ∀ y : PrimeNOne S,
      intersectionBilinear π dim w y = (Module.finBasis ℝ (PrimeNOne S)).repr y a := by
  let Φ : PrimeNOne S →ₗ[ℝ] Module.Dual ℝ (PrimeNOne S) :=
    { toFun := fun x =>
        { toFun := fun y => intersectionBilinear π dim x y
          map_add' := fun y₁ y₂ => by simp
          map_smul' := fun c y => by simp }
      map_add' := fun x₁ x₂ => by ext y; simp
      map_smul' := fun c x => by ext y; simp }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply eq_zero_of_forall_class_eq_zero π dim x
    intro L
    rw [intersectionBilinear_symm]
    exact congrArg (fun g : Module.Dual ℝ (PrimeNOne S) => g (primeClass L)) hx
  have hfr : Module.finrank ℝ (PrimeNOne S) = Module.finrank ℝ (Module.Dual ℝ (PrimeNOne S)) :=
    Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
  obtain ⟨w, hw⟩ := hsurj ((Module.finBasis ℝ (PrimeNOne S)).coord a)
  exact ⟨w, fun y => congrArg (fun g : Module.Dual ℝ (PrimeNOne S) => g y) hw⟩

include π in
omit [CharZero k] in
/-- Uniform coordinate bound on the nef cone in `PrimeNOne S`: there exists `M > 0` such that
every `y : PrimeNOne S` with nonnegative intersection against all ample classes satisfies
`|b.repr y a| ≤ M * (y · H)` for every basis index `a`. -/
private lemma exists_nef_coord_bound [FiniteDimensional ℝ (PrimeNOne S)] {H : S.Line}
    (ha : H.IsAmple) :
    ∃ M : ℝ, 0 < M ∧
      ∀ y : PrimeNOne S,
        (∀ A : S.Line, A.IsAmple → 0 ≤ intersectionBilinear π dim (primeClass A) y) →
        ∀ a : Fin (Module.finrank ℝ (PrimeNOne S)),
          |(Module.finBasis ℝ (PrimeNOne S)).repr y a| ≤
            M * intersectionBilinear π dim (primeClass H) y := by
  let b := Module.finBasis ℝ (PrimeNOne S)
  let r := Module.finrank ℝ (PrimeNOne S)
  choose w hw using exists_dual_coord π dim
  choose c hc using fun a => exists_finsupp_primeClass (w a)
  have hc_apply : ∀ a (y : PrimeNOne S),
      b.repr y a = ∑ L ∈ (c a).support, c a L * intersectionBilinear π dim (primeClass L) y := by
    intro a y
    rw [← hw a y, ← hc a]
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  choose P Q hP hQ hPQ using primeClass_eq_sub_ample π
  choose kP _ hkP_amp using fun L => exists_pos_ample_div π H (P L) ha
  choose kQ _ hkQ_amp using fun L => exists_pos_ample_div π H (Q L) ha
  let M : ℝ := 1 + ∑ a : Fin r, ∑ L ∈ (c a).support, |c a L| * ((kP L : ℝ) + (kQ L : ℝ))
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ a : Fin r, ∑ L ∈ (c a).support, |c a L| * ((kP L : ℝ) + (kQ L : ℝ)) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun L _ => by positivity
    linarith
  refine ⟨M, hM_pos, fun y hy a => ?_⟩
  have hH_nn : 0 ≤ intersectionBilinear π dim (primeClass H) y := hy H ha
  have hample_bound : ∀ A : S.Line, ∀ k : ℕ, (H ^ k / A).IsAmple →
      intersectionBilinear π dim (primeClass A) y ≤
        (k : ℝ) * intersectionBilinear π dim (primeClass H) y := by
    intro A k hk_amp
    have h0 := hy (H ^ k / A) hk_amp
    have hdiv : primeClass (H ^ k / A) = (k : ℝ) • primeClass H - primeClass A := by
      rw [div_eq_mul_inv, primeClass_mul π, primeClass_nsmul π H k,
        primeClass_inv_eq_neg π A, sub_eq_add_neg]
    rw [hdiv, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    linarith
  have hterm : ∀ L : S.Line,
      |intersectionBilinear π dim (primeClass L) y| ≤ ((kP L : ℝ) + (kQ L : ℝ)) *
        intersectionBilinear π dim (primeClass H) y := by
    intro L
    have hP_nn : 0 ≤ intersectionBilinear π dim (primeClass (P L)) y := hy (P L) (hP L)
    have hQ_nn : 0 ≤ intersectionBilinear π dim (primeClass (Q L)) y := hy (Q L) (hQ L)
    have hP_le : intersectionBilinear π dim (primeClass (P L)) y ≤
        (kP L : ℝ) * intersectionBilinear π dim (primeClass H) y :=
      hample_bound (P L) (kP L) (hkP_amp L)
    have hQ_le : intersectionBilinear π dim (primeClass (Q L)) y ≤
        (kQ L : ℝ) * intersectionBilinear π dim (primeClass H) y :=
      hample_bound (Q L) (kQ L) (hkQ_amp L)
    rw [hPQ L, map_sub, LinearMap.sub_apply, abs_le]
    constructor <;> nlinarith [hP_nn, hQ_nn, hP_le, hQ_le, hH_nn]
  rw [hc_apply a y]
  calc |∑ L ∈ (c a).support, c a L * intersectionBilinear π dim (primeClass L) y|
      ≤ ∑ L ∈ (c a).support, |c a L * intersectionBilinear π dim (primeClass L) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ L ∈ (c a).support, |c a L| * |intersectionBilinear π dim (primeClass L) y| := by
        refine Finset.sum_congr rfl fun L _ => abs_mul _ _
    _ ≤ ∑ L ∈ (c a).support, |c a L| * (((kP L : ℝ) + (kQ L : ℝ)) *
          intersectionBilinear π dim (primeClass H) y) :=
        Finset.sum_le_sum fun L _ =>
          mul_le_mul_of_nonneg_left (hterm L) (abs_nonneg _)
    _ = (∑ L ∈ (c a).support, |c a L| * ((kP L : ℝ) + (kQ L : ℝ))) *
          intersectionBilinear π dim (primeClass H) y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun L _ => by ring
    _ ≤ (∑ a' : Fin r, ∑ L ∈ (c a').support, |c a' L| * ((kP L : ℝ) + (kQ L : ℝ))) *
          intersectionBilinear π dim (primeClass H) y := by
        apply mul_le_mul_of_nonneg_right _ hH_nn
        exact Finset.single_le_sum
          (f := fun a' : Fin r => ∑ L ∈ (c a').support, |c a' L| * ((kP L : ℝ) + (kQ L : ℝ)))
          (fun a' _ => Finset.sum_nonneg fun L _ => by positivity) (Finset.mem_univ a)
    _ ≤ M * intersectionBilinear π dim (primeClass H) y := by
        apply mul_le_mul_of_nonneg_right _ hH_nn
        exact le_add_of_nonneg_left zero_le_one

omit [CharZero k] in
private lemma iterate_pull_basis_bound
    (φ : PrimeNOne S →ₗ[ℝ] ℝ) (f : S ⟶ S) [IsDominant f] (hf : f ≫ π = π)
    {H : S.Line} (ha : H.IsAmple) (n : ℕ)
    [IsFinite (morphismIterate f n)] [IsDominant (morphismIterate f n)]
    (hφ : ∀ L : S.Line, φ (primeClass L) = (intersection π dim L H : ℝ))
    (P Q : S.Line → S.Line) (hP : ∀ L, (P L).IsAmple) (hQ : ∀ L, (Q L).IsAmple)
    (hPQ : ∀ L, primeClass L = primeClass (P L) - primeClass (Q L))
    (c : S.Line →₀ ℝ) {x : PrimeNOne S} (hx : c.sum (fun L r => r • primeClass L) = x)
    (KP KQ : S.Line → ℝ) (hKP_nn : ∀ L, 0 ≤ KP L) (hKQ_nn : ∀ L, 0 ≤ KQ L)
    (hKP : ∀ L, (intersection π dim ((morphismIterate f n).lineMap (P L)) H : ℝ) ≤
      KP L * (iterateDegree π dim f H n : ℝ))
    (hKQ : ∀ L, (intersection π dim ((morphismIterate f n).lineMap (Q L)) H : ℝ) ≤
      KQ L * (iterateDegree π dim f H n : ℝ)) :
    |φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha x)| ≤
      (∑ L ∈ c.support, |c L| * (KP L + KQ L)) * (iterateDegree π dim f H n : ℝ) := by
  have hdn_nn : 0 ≤ (iterateDegree π dim f H n : ℝ) := by
    exact_mod_cast iterate_pullback_ample_nonneg π dim f ha ha n
  have hterm : ∀ L : S.Line,
      |φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (primeClass L))| ≤
        (KP L + KQ L) * (iterateDegree π dim f H n : ℝ) := by
    intro L
    have hpull_eq : primeClass ((morphismIterate f n).lineMap L) =
        primeClass ((morphismIterate f n).lineMap (P L)) -
          primeClass ((morphismIterate f n).lineMap (Q L)) := by
      have h1 := congrArg (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha) (hPQ L)
      rw [primePull_class, map_sub, primePull_class, primePull_class] at h1
      exact h1
    have hφL : φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (primeClass L)) =
        (intersection π dim ((morphismIterate f n).lineMap (P L)) H : ℝ) -
          (intersection π dim ((morphismIterate f n).lineMap (Q L)) H : ℝ) := by
      rw [primePull_class, hpull_eq, map_sub, hφ, hφ]
    have hP_nn : 0 ≤ (intersection π dim ((morphismIterate f n).lineMap (P L)) H : ℝ) := by
      exact_mod_cast iterate_pullback_ample_nonneg π dim f (hP L) ha n
    have hQ_nn : 0 ≤ (intersection π dim ((morphismIterate f n).lineMap (Q L)) H : ℝ) := by
      exact_mod_cast iterate_pullback_ample_nonneg π dim f (hQ L) ha n
    rw [hφL, abs_le]
    have h1 := hKP L
    have h2 := hKQ L
    have hk1 := hKP_nn L
    have hk2 := hKQ_nn L
    constructor <;> nlinarith [hP_nn, hQ_nn, h1, h2, hdn_nn, hk1, hk2]
  rw [← hx, Finsupp.sum, map_sum, map_sum]
  calc |∑ L ∈ c.support,
          φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha
            (c L • primeClass L))|
      ≤ ∑ L ∈ c.support,
          |φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha
            (c L • primeClass L))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ L ∈ c.support, |c L| *
          |φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (primeClass L))| := by
        refine Finset.sum_congr rfl fun L _ => by rw [map_smul, map_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ L ∈ c.support, |c L| * ((KP L + KQ L) * (iterateDegree π dim f H n : ℝ)) :=
        Finset.sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (hterm L) (abs_nonneg _)
    _ = (∑ L ∈ c.support, |c L| * (KP L + KQ L)) * (iterateDegree π dim f H n : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun L _ => by ring

/-- **Theorem 2 (Submultiplicativity of iterate degrees).**
For a smooth projective integral surface `π : S ⟶ Sp k` over an algebraically closed field
of characteristic zero, a finite dominant self-morphism `f : S ⟶ S`, and an ample line
bundle `H : S.Line`, there exists `C > 0` such that
`(d (m + n) : ℝ) ≤ C * (d m : ℝ) * (d n : ℝ)` for all `m, n : ℕ`, where
`d n = ((f^n)^* H · H)`. -/
theorem submultiplicative_iterate_degree (f : S ⟶ S) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) {H : S.Line} (ha : H.IsAmple) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ,
      (iterateDegree π dim f H (m + n) : ℝ) ≤
        C * (iterateDegree π dim f H m : ℝ) * (iterateDegree π dim f H n : ℝ) := by
  have : FiniteDimensional ℝ (PrimeNOne S) := primeNOne_finite π
  let b := Module.finBasis ℝ (PrimeNOne S)
  let r := Module.finrank ℝ (PrimeNOne S)
  obtain ⟨M, hM_pos, hM⟩ := exists_nef_coord_bound π dim ha
  choose c hc using fun a : Fin r => exists_finsupp_primeClass (b a)
  choose P Q hP hQ hPQ using primeClass_eq_sub_ample π
  choose KP hKP_nn hKP using fun L => abs_iterate_pullback_le π dim f ha (hP L)
  choose KQ hKQ_nn hKQ using fun L => abs_iterate_pullback_le π dim f ha (hQ L)
  let C : ℝ := 1 + ∑ a : Fin r, M * ∑ L ∈ (c a).support, |c a L| * (KP L + KQ L)
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ a : Fin r, M * ∑ L ∈ (c a).support, |c a L| * (KP L + KQ L) :=
      Finset.sum_nonneg fun a _ =>
        mul_nonneg hM_pos.le (Finset.sum_nonneg fun L _ => by
          have := hKP_nn L; have := hKQ_nn L; positivity)
    linarith
  refine ⟨C, hC_pos, fun m n => ?_⟩
  have := iterate_dominant f n
  have := iterate_finite f n
  let ym : PrimeNOne S := primeClass ((morphismIterate f m).lineMap H)
  let φ : PrimeNOne S →ₗ[ℝ] ℝ :=
    { toFun := fun z => intersectionBilinear π dim z (primeClass H)
      map_add' := fun z₁ z₂ => by simp
      map_smul' := fun t z => by simp }
  have hφ_y : ∀ k : ℕ, φ (primeClass ((morphismIterate f k).lineMap H)) =
      (iterateDegree π dim f H k : ℝ) := fun k => by
    change intersectionBilinear π dim (primeClass ((morphismIterate f k).lineMap H))
      (primeClass H) = _
    exact intersectionBilinear_class π dim _ _
  have hy_nef : ∀ k : ℕ, ∀ A : S.Line, A.IsAmple →
      0 ≤ intersectionBilinear π dim (primeClass A)
        (primeClass ((morphismIterate f k).lineMap H)) := by
    intro k A hA
    rw [intersectionBilinear_symm, intersectionBilinear_class]
    exact_mod_cast iterate_pullback_ample_nonneg π dim f ha hA k
  have hcomp : primeClass ((morphismIterate f (m + n)).lineMap H) =
      primePull π (morphismIterate f n) (iterate_over f π hf n) H ha ym := by
    rw [primePull_class]
    congr 1
    rw [Nat.add_comm m n, ← iterate_add_hom f n m, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  have hdn_nn : 0 ≤ (iterateDegree π dim f H n : ℝ) := by
    exact_mod_cast (one_le_iterateDegree π dim f hf ha n).trans' zero_le_one
  have hdm_nn : 0 ≤ (iterateDegree π dim f H m : ℝ) := by
    exact_mod_cast (one_le_iterateDegree π dim f hf ha m).trans' zero_le_one
  have hφ_pull_basis : ∀ a : Fin r,
      |φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (b a))| ≤
        (∑ L ∈ (c a).support, |c a L| * (KP L + KQ L)) *
          (iterateDegree π dim f H n : ℝ) := fun a =>
    iterate_pull_basis_bound π dim φ f hf ha n
      (fun L => intersectionBilinear_class π dim L H)
      P Q hP hQ hPQ (c a) (hc a)
      KP KQ hKP_nn hKQ_nn
      (fun L => (abs_le.mp (hKP L n)).2)
      (fun L => (abs_le.mp (hKQ L n)).2)
  have hsum_eq : (iterateDegree π dim f H (m + n) : ℝ) =
      ∑ a : Fin r, b.repr ym a *
        φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (b a)) := by
    rw [← hφ_y (m + n), hcomp]
    conv_lhs => rw [← b.sum_repr ym]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  rw [hsum_eq]
  calc ∑ a : Fin r, b.repr ym a *
          φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (b a))
      ≤ |∑ a : Fin r, b.repr ym a *
          φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (b a))| :=
        le_abs_self _
    _ ≤ ∑ a : Fin r, |b.repr ym a *
          φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (b a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin r, |b.repr ym a| *
          |φ (primePull π (morphismIterate f n) (iterate_over f π hf n) H ha (b a))| := by
        refine Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ ≤ ∑ a : Fin r, (M * (iterateDegree π dim f H m : ℝ)) *
          ((∑ L ∈ (c a).support, |c a L| * (KP L + KQ L)) *
            (iterateDegree π dim f H n : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul ?_ (hφ_pull_basis a) (abs_nonneg _)
          (mul_nonneg hM_pos.le hdm_nn)
        rw [← hφ_y m]
        change |b.repr ym a| ≤ M * intersectionBilinear π dim ym (primeClass H)
        rw [intersectionBilinear_symm]
        exact hM ym (hy_nef m) a
    _ = (∑ a : Fin r, M * ∑ L ∈ (c a).support, |c a L| * (KP L + KQ L)) *
          (iterateDegree π dim f H m : ℝ) * (iterateDegree π dim f H n : ℝ) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ C * (iterateDegree π dim f H m : ℝ) * (iterateDegree π dim f H n : ℝ) := by
        have hleC : (∑ a : Fin r, M * ∑ L ∈ (c a).support, |c a L| * (KP L + KQ L)) ≤ C := by
          dsimp [C]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hleC hdm_nn) hdn_nn

/-! ## Part 3: First dynamical degree limit -/

/-- **Theorem 3 (First dynamical degree limit).**
Under the hypotheses of `submultiplicative_iterate_degree`, there exists `lam : ℝ`
with `1 ≤ lam` such that:
1. `(d n)^(1 / n) → lam` as `n → ∞`, and
2. `(d (2 * s) / (3 * d s))^(1 / s) → lam` as `s → ∞`. -/
theorem tendsto_root_iterate_degree (f : S ⟶ S) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) {H : S.Line} (ha : H.IsAmple) :
    ∃ lam : ℝ, 1 ≤ lam ∧
      Tendsto (fun n : ℕ => (iterateDegree π dim f H n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
        atTop (𝓝 lam) ∧
      Tendsto (fun s : ℕ =>
          ((iterateDegree π dim f H (2 * s) : ℝ) /
            (3 * (iterateDegree π dim f H s : ℝ))) ^ ((1 : ℝ) / (s : ℝ)))
        atTop (𝓝 lam) := by
  obtain ⟨C, hC_pos, hsub⟩ := submultiplicative_iterate_degree π dim f hf ha
  have hpos : ∀ n : ℕ, 1 ≤ iterateDegree π dim f H n := one_le_iterateDegree π dim f hf ha
  have hd_pos : ∀ n : ℕ, 0 < (iterateDegree π dim f H n : ℝ) := fun n => by
    exact_mod_cast (show 0 < iterateDegree π dim f H n from hpos n)
  let a : ℕ → ℝ := fun n => Real.log C + Real.log (iterateDegree π dim f H n : ℝ)
  have hsubadd : Subadditive a := by
    intro m n
    have hm := hd_pos m
    have hn := hd_pos n
    have hmn := hd_pos (m + n)
    have hle : (iterateDegree π dim f H (m + n) : ℝ) ≤
        C * (iterateDegree π dim f H m : ℝ) * (iterateDegree π dim f H n : ℝ) := hsub m n
    have hlog := Real.log_le_log hmn hle
    rw [Real.log_mul (mul_pos hC_pos hm).ne' hn.ne', Real.log_mul hC_pos.ne' hm.ne'] at hlog
    dsimp [a]
    linarith
  have hbdd : BddBelow (Set.range fun n : ℕ => a n / (n : ℝ)) := by
    refine ⟨-|Real.log C|, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
      simp only [Nat.cast_zero, div_zero]
      linarith [neg_abs_le (Real.log C), abs_nonneg (Real.log C)]
    | succ n =>
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_succ n
      have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hlog_nn : 0 ≤ Real.log (iterateDegree π dim f H (n + 1) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpos (n + 1))
      have hdivC : -|Real.log C| ≤ Real.log C / ((n + 1 : ℕ) : ℝ) := by
        by_cases hsign : 0 ≤ Real.log C
        · have : 0 ≤ Real.log C / ((n + 1 : ℕ) : ℝ) := div_nonneg hsign hn_pos.le
          linarith [neg_abs_le (Real.log C), abs_nonneg (Real.log C)]
        · push Not at hsign
          rw [abs_of_neg hsign, neg_neg, le_div_iff₀ hn_pos]
          nlinarith
      have hdivL : 0 ≤ Real.log (iterateDegree π dim f H (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        div_nonneg hlog_nn hn_pos.le
      dsimp [a]
      rw [add_div]
      linarith
  let h := hsubadd
  have htend_a : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 h.lim) :=
    h.tendsto_lim hbdd
  have htend_log : Tendsto (fun n : ℕ => Real.log (iterateDegree π dim f H n : ℝ) / (n : ℝ))
      atTop (𝓝 h.lim) := by
    have h1 : Tendsto (fun n : ℕ => a n / (n : ℝ) - Real.log C / (n : ℝ))
        atTop (𝓝 (h.lim - 0)) :=
      htend_a.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log C))
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    change (Real.log C + Real.log (iterateDegree π dim f H n : ℝ)) / (n : ℝ) -
      Real.log C / (n : ℝ) = Real.log (iterateDegree π dim f H n : ℝ) / (n : ℝ)
    ring
  let lam : ℝ := Real.exp h.lim
  have hlog_nn : ∀ n : ℕ, 0 ≤ Real.log (iterateDegree π dim f H n : ℝ) / (n : ℝ) := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos (n + 1))) (Nat.cast_nonneg _)
  have hlim_nn : 0 ≤ h.lim :=
    ge_of_tendsto htend_log (Eventually.of_forall hlog_nn)
  have hlam_ge1 : 1 ≤ lam := Real.one_le_exp hlim_nn
  have htend_root : Tendsto (fun n : ℕ => (iterateDegree π dim f H n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp htend_log
    refine he.congr fun n => ?_
    change Real.exp (Real.log (iterateDegree π dim f H n : ℝ) / (n : ℝ)) = _
    rw [Real.rpow_def_of_pos (hd_pos n)]
    congr 1
    ring
  have htend_2s : Tendsto
      (fun s : ℕ => (iterateDegree π dim f H (2 * s) : ℝ) ^ ((1 : ℝ) / ((2 * s : ℕ) : ℝ)))
      atTop (𝓝 lam) :=
    htend_root.comp (tendsto_atTop_mono (fun s => by omega : ∀ s : ℕ, s ≤ 2 * s) tendsto_id)
  have htend_sq : Tendsto
      (fun s : ℕ => (iterateDegree π dim f H (2 * s) : ℝ) ^ ((1 : ℝ) / (s : ℝ)))
      atTop (𝓝 (lam ^ 2)) := by
    have hmul := htend_2s.mul htend_2s
    rw [← sq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with s hs
    rw [← sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hd_pos (2 * s)).le]
    congr 1
    push_cast
    field_simp
  have htend_three : Tendsto (fun s : ℕ => (3 : ℝ) ^ ((1 : ℝ) / (s : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℕ => (1 : ℝ) / (s : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have h3 : ContinuousAt (fun x : ℝ => (3 : ℝ) ^ x) 0 :=
      Real.continuousAt_const_rpow (by norm_num : (3 : ℝ) ≠ 0)
    simpa only [Real.rpow_zero, Function.comp_def] using h3.tendsto.comp h1
  have htend_den : Tendsto
      (fun s : ℕ => (3 : ℝ) ^ ((1 : ℝ) / (s : ℝ)) *
        (iterateDegree π dim f H s : ℝ) ^ ((1 : ℝ) / (s : ℝ)))
      atTop (𝓝 (1 * lam)) :=
    htend_three.mul htend_root
  have hlam_ne : lam ≠ 0 := by linarith
  have htend_ratio := htend_sq.div htend_den (by simpa using hlam_ne)
  rw [one_mul] at htend_ratio
  have hratio_eq : lam ^ 2 / lam = lam := by
    rw [sq, mul_div_cancel_right₀ lam hlam_ne]
  rw [hratio_eq] at htend_ratio
  refine ⟨lam, hlam_ge1, htend_root, htend_ratio.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with s _
  dsimp only [Pi.div_apply]
  have h2s : 0 ≤ (iterateDegree π dim f H (2 * s) : ℝ) := (hd_pos (2 * s)).le
  have hds : 0 ≤ (iterateDegree π dim f H s : ℝ) := (hd_pos s).le
  rw [Real.div_rpow h2s (by positivity : 0 ≤ 3 * (iterateDegree π dim f H s : ℝ)),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hds]

end IterateDegree

end DML.HeightGrowth
