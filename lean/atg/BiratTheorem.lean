import BiratOneStep
import HodgeIndex
import ContractionMargin
import BiratReduction
import SingularMarks
import BiratStatement
import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Jacobson.Radical

/-!
# Hodge-index finiteness of one-step contractions and Theorem 1.2 reduction

On any arithmetic candidate `t` with a birational self-map `f`, we construct a
single fixed smooth projective graph resolution `S` over `AlgebraicClosure t.K`
dominating the projective closure `Y` of the base change `X'`, lift any `n`
one-step contracted curves with pairwise distinct closed images to `X'`, push
them forward along the open immersion `X' ⟶ Γ` into the graph, lift each curve
to a height-1 point of `S`, and show the resulting `n` curves on `S` are
pairwise disjoint, orthogonal to the big nef pullback `H = b₂^* A`, and hence
have strictly negative self-intersection by strict Hodge index. Applying
`DML.HodgeIndex.finrank_lt_of_disjoint_negative` at `n = finrank ℝ (NOne S) + 1`
proves `(oneStepContracted t.r.c.f).Finite` unconditionally. Combined with the
one-step contraction reduction, this closes Paper Theorem 1.2
(`birational_surface_theorem` and `birational_field_theorem`).
-/

@[expose] public noncomputable section

namespace DML

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.HodgeIndex

/-! ## Part 1: Strict Hodge Index and basic intersection inequalities -/

section IntersectionBounds

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {W : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral W] (π : W ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim W = 2)

omit [AlgebraicGeometry.IsIntegral W] [Smooth π] [CharZero K] in
include π in
private theorem weight_nonneg_of_globallyGenerated' {B : W.Line} (hB : B.GloballyGenerated)
    {x : W} (hx : Order.height x = 1) : 0 ≤ weight B x := by
  have := IsProjective.isProper π
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have hdim : topologicalKrullDim (locus x) = 1 := locus_dim x hx
  have : Nontrivial (locus x) := nontrivial_of_dim (by rw [hdim]; decide)
  obtain ⟨s, hs, z, hz⟩ := (hB.pull (incl x)).eff
  have hn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  rw [weight, degree_eq_zeros (incl x ≫ π) hdim hs hn]
  exact Int.natCast_nonneg _

omit [CharZero K] in
private theorem intersection_nonneg_of_eff' {A B : W.Line}
    (hA : Eff A) (hB : B.GloballyGenerated) :
    0 ≤ intersection π dim A B := by
  have := IsProjective.isProper π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : Nontrivial W := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨s, hs, z, hz⟩ := hA
  have hn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  obtain ⟨P, hP⟩ := effective_prime_presentation π dim hs hn
  rw [intersection_eq_of_presentation π dim P B]
  exact Finset.sum_nonneg fun y hy =>
    mul_nonneg ((hP y (P.prime y hy)).2 hy).le
      (weight_nonneg_of_globallyGenerated' π hB (P.prime y hy))

omit [CharZero K] in
private theorem very_ample_intersection_pos_of_big' {H : W.Line} (hH : H.IsVeryAmple π)
    {A : W.Line} (hA : Big A) : 0 < intersection π dim H A := by
  have := IsProjective.isProper π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated π
  have hHbig : Big H := (ample_of_very hH).big
  obtain ⟨n, hn, heff⟩ := hA.exists_eff_div H
  have hnonneg : 0 ≤ intersection π dim H (A ^ n / H) := by
    rw [intersection_comm]
    exact intersection_nonneg_of_eff' π dim heff hH.globallyGenerated
  have hexpand : intersection π dim H (A ^ n / H) =
      (n : ℤ) * intersection π dim H A - intersection π dim H H := by
    have hinv : intersection π dim H H⁻¹ = -intersection π dim H H := by
      rw [← zpow_neg_one H, intersection_zpow]; ring
    rw [div_eq_mul_inv, intersection_mul, hinv, ← zpow_natCast A n, intersection_zpow]
    ring
  have hHH : 0 < intersection π dim H H := very_ample_intersection_pos π dim hH
  have hmul : 0 < (n : ℤ) * intersection π dim H A := by linarith
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  exact pos_of_mul_pos_right hmul hn_pos.le

/-- Strict Hodge index for a big nef class orthogonal to a prime curve:
if `H` is big and nef and `H · primeLine z = 0`, then `(primeLine z)^2 < 0`. -/
theorem self_intersection_neg_of_big_nef_orth {H : W.Line}
    (hHbig : Big H) (hH_nef : ∀ z : W, Order.height z = 1 → 0 ≤ weight H z)
    {z : W} (hz : Order.height z = 1)
    (hHz : intersection π dim H (primeLine z) = 0) :
    intersection π dim (primeLine z) (primeLine z) < 0 := by
  have _ := hH_nef
  have := IsProjective.isProper π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated π
  have : Nontrivial W := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨A, hA⟩ := IsProjective.exists_isVeryAmple π
  have hHL_pos : 0 < intersection π dim L H :=
    very_ample_intersection_pos_of_big' π dim hL hHbig
  have hH_pos : 0 < intersection π dim H H := by
    obtain ⟨n, hn, heff⟩ := hHbig.exists_eff_div L
    have hnonneg : 0 ≤ intersection π dim (H ^ n / L) H := by
      obtain ⟨s, hs, z, hz⟩ := heff
      have hsn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
      obtain ⟨P, hP⟩ := effective_prime_presentation π dim hs hsn
      rw [intersection_eq_of_presentation π dim P H]
      exact Finset.sum_nonneg fun y hy =>
        mul_nonneg ((hP y (P.prime y hy)).2 hy).le (hH_nef _ (P.prime y hy))
    have hinv : intersection π dim L⁻¹ H = -intersection π dim L H := by
      rw [← zpow_neg_one L, intersection_comm, intersection_zpow, intersection_comm]; ring
    have hexpand : intersection π dim (H ^ n / L) H =
        (n : ℤ) * intersection π dim H H - intersection π dim L H := by
      rw [div_eq_mul_inv, intersection_comm π dim (H ^ n * L⁻¹) H, intersection_mul,
        ← zpow_natCast H n, intersection_zpow, intersection_comm π dim H L⁻¹, hinv]
      ring
    rw [hexpand] at hnonneg
    have hge : intersection π dim L H ≤ (n : ℤ) * intersection π dim H H := sub_nonneg.mp hnonneg
    have hmul : 0 < (n : ℤ) * intersection π dim H H := hHL_pos.trans_le hge
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    exact pos_of_mul_pos_right hmul hn_pos.le
  have hLL_pos : 0 < intersection π dim L L := very_ample_intersection_pos π dim hL
  let C := primeLine z
  let B := intersectionBilinear π dim
  have hB_eq : ∀ M N : W.Line, B (HodgeIndex.numClass M) (HodgeIndex.numClass N) =
      (intersection π dim M N : ℝ) :=
    fun M N => intersectionBilinear_numClass π dim M N
  have hBHH : 0 < B (HodgeIndex.numClass H) (HodgeIndex.numClass H) := by
    rw [hB_eq]; exact_mod_cast hH_pos
  have hBHC : B (HodgeIndex.numClass H) (HodgeIndex.numClass C) = 0 := by
    rw [hB_eq, hHz, Int.cast_zero]
  by_contra hge
  push Not at hge
  have hBCC : 0 ≤ B (HodgeIndex.numClass C) (HodgeIndex.numClass C) := by
    rw [hB_eq]; exact_mod_cast hge
  by_cases hLC : intersection π dim L C = 0
  · have hle0 : B (HodgeIndex.numClass C) (HodgeIndex.numClass C) ≤ 0 := by
      refine hodge_index π dim hL (x := HodgeIndex.numClass C) ?_
      rw [intersectionBilinear_symm, hB_eq, hLC, Int.cast_zero]
    have hBCC0 : B (HodgeIndex.numClass C) (HodgeIndex.numClass C) = 0 := le_antisymm hle0 hBCC
    have hBLC0 : B (HodgeIndex.numClass C) (HodgeIndex.numClass L) = 0 := by
      rw [intersectionBilinear_symm, hB_eq, hLC, Int.cast_zero]
    have horth_L : ∀ v : NOne W, B v (HodgeIndex.numClass L) = 0 →
        B v (HodgeIndex.numClass C) = 0 := by
      intro v hv
      by_contra hne
      have hlin_ne : 2 * B v (HodgeIndex.numClass C) ≠ 0 := mul_ne_zero (by norm_num) hne
      let t : ℝ := (1 - B v v) / (2 * B v (HodgeIndex.numClass C))
      have hbound := hodge_index π dim hL (x := v + t • HodgeIndex.numClass C) (by
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hv, hBLC0, mul_zero, add_zero])
      have hexp : B (v + t • HodgeIndex.numClass C) (v + t • HodgeIndex.numClass C) =
          B v v + t * (2 * B v (HodgeIndex.numClass C)) := by
        have hBCv : B (HodgeIndex.numClass C) v = B v (HodgeIndex.numClass C) :=
          intersectionBilinear_symm π dim _ _
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hBCv, hBCC0]
        ring
      rw [hexp] at hbound
      have hmul : t * (2 * B v (HodgeIndex.numClass C)) = 1 - B v v :=
        div_mul_cancel₀ _ hlin_ne
      rw [hmul] at hbound
      linarith
    have horth_all : ∀ v : NOne W, B v (HodgeIndex.numClass C) = 0 := by
      intro v
      let lam : ℝ := B v (HodgeIndex.numClass L) / B (HodgeIndex.numClass L) (HodgeIndex.numClass L)
      have hBLL_ne : B (HodgeIndex.numClass L) (HodgeIndex.numClass L) ≠ 0 := by
        rw [hB_eq]; exact_mod_cast hLL_pos.ne'
      have hvL : B (v - lam • HodgeIndex.numClass L) (HodgeIndex.numClass L) = 0 := by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hBLL_ne, sub_self]
      have hv_eq : v = (v - lam • HodgeIndex.numClass L) + lam • HodgeIndex.numClass L := by abel
      have hBLC0' : B (HodgeIndex.numClass L) (HodgeIndex.numClass C) = 0 := by
        rw [hB_eq, hLC, Int.cast_zero]
      rw [hv_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        horth_L _ hvL, hBLC0', mul_zero, add_zero]
    have hAC_pos : 0 < intersection π dim A C := by
      rw [intersection_comm, intersection_prime π dim hz A]
      exact weight_pos z π hz (ample_of_very hA)
    have hBAC : B (HodgeIndex.numClass A) (HodgeIndex.numClass C) = (intersection π dim A C : ℝ) :=
      hB_eq A C
    have hpos : (0 : ℝ) < (intersection π dim A C : ℝ) := by exact_mod_cast hAC_pos
    have h0 : B (HodgeIndex.numClass A) (HodgeIndex.numClass C) = 0 :=
      horth_all (HodgeIndex.numClass A)
    rw [hBAC] at h0
    linarith
  · by_cases hLH : intersection π dim L H = 0
    · have hleH : B (HodgeIndex.numClass H) (HodgeIndex.numClass H) ≤ 0 := by
        refine hodge_index π dim hL (x := HodgeIndex.numClass H) ?_
        rw [intersectionBilinear_symm, hB_eq, hLH, Int.cast_zero]
      linarith
    · let mu : ℝ :=
        B (HodgeIndex.numClass L) (HodgeIndex.numClass C) /
          B (HodgeIndex.numClass L) (HodgeIndex.numClass H)
      have hBLC_ne : B (HodgeIndex.numClass L) (HodgeIndex.numClass C) ≠ 0 := by
        rw [hB_eq]; exact_mod_cast hLC
      have hBLH_ne : B (HodgeIndex.numClass L) (HodgeIndex.numClass H) ≠ 0 := by
        rw [hB_eq]; exact_mod_cast hLH
      let x : NOne W := HodgeIndex.numClass C - mu • HodgeIndex.numClass H
      have hxL : B x (HodgeIndex.numClass L) = 0 := by
        dsimp [x, mu]
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          intersectionBilinear_symm π dim (HodgeIndex.numClass C) (HodgeIndex.numClass L),
          intersectionBilinear_symm π dim (HodgeIndex.numClass H) (HodgeIndex.numClass L),
          div_mul_cancel₀ _ hBLH_ne, sub_self]
      have hle := hodge_index π dim hL hxL
      have hexp : B x x = B (HodgeIndex.numClass C) (HodgeIndex.numClass C) +
          mu ^ 2 * B (HodgeIndex.numClass H) (HodgeIndex.numClass H) := by
        change B (HodgeIndex.numClass C - mu • HodgeIndex.numClass H)
          (HodgeIndex.numClass C - mu • HodgeIndex.numClass H) = _
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have hBCH : B (HodgeIndex.numClass C) (HodgeIndex.numClass H) = 0 := by
          rw [intersectionBilinear_symm]; exact hBHC
        rw [hBHC, hBCH]
        ring
      rw [hexp] at hle
      have hmu_ne : mu ≠ 0 := div_ne_zero hBLC_ne hBLH_ne
      have hpos : 0 < mu ^ 2 * B (HodgeIndex.numClass H) (HodgeIndex.numClass H) :=
        mul_pos (sq_pos_of_ne_zero hmu_ne) hBHH
      linarith

end IntersectionBounds

/-! ## Part 2: Smooth projective graph resolution of a birational self-map -/

section GraphResolution

/-- For any birational self-map `f` of a 2-dimensional integral quasi-projective
surface `X` over an algebraically closed field of characteristic zero, there
exists a single smooth projective integral surface `S` resolving the graph `Γ`
of `(j₀, f ≫ j₀)` inside `Y ×_K Y` (where `Y` is the projective closure of `X`),
with an open immersion `g.toImage : X ⟶ Γ` and a projective birational morphism
`b₂ : S ⟶ Y` satisfying `g.toImage ≫ pr₂ = f ≫ j₀`. -/
theorem exists_smooth_projective_model
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    ∃ (S Γ Y : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S)
      (_ : AlgebraicGeometry.IsIntegral Γ) (_ : AlgebraicGeometry.IsIntegral Y)
      (ρS : S ⟶ Sp K) (_ : IsProjective ρS) (_ : Smooth ρS)
      (ρΓ : Γ ⟶ Sp K) (_ : IsProjective ρΓ)
      (ρY : Y ⟶ Sp K) (_ : IsProjective ρY)
      (g : X ⟶ Γ) (_ : IsOpenImmersion g) (_ : IsDominant g)
      (r : S ⟶ Γ) (_ : IsProjective r) (_ : Birat r)
      (pr₂ : Γ ⟶ Y) (_ : IsProjective pr₂) (_ : Birat pr₂)
      (j₀ : X ⟶ Y) (_ : IsOpenImmersion j₀) (_ : IsDominant j₀),
      topologicalKrullDim S = 2 ∧ topologicalKrullDim Γ = 2 ∧
      j₀ ≫ ρY = π ∧ g ≫ pr₂ = f ≫ j₀ := by
  have := qp_noetherian π
  have := IsQuasiProjective.isSeparated π
  have := IsQuasiProjective.locallyOfFiniteType π
  have hsep_f : IsSeparated f := by
    have : IsSeparated (f ≫ π) := by rw [hf]; infer_instance
    exact IsSeparated.of_comp f π
  have hgeo : GeometricallyIntegral π := geom_integral_of_closed π
  obtain ⟨Y, ρY, j₀, hprojY, hgeoY, _, hdom_j₀, hj₀, hdimY⟩ := projective_closure π
  have := hprojY
  have := hprojY.isProper
  have := hgeoY
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρY
  have := hdom_j₀
  have := hb.isDominant
  have hfixes : f (genericPoint X) = genericPoint X := fixes_generic f
  have hdimY2 : topologicalKrullDim Y = 2 := hdimY.trans hd
  let Z : Scheme.{0} := pullback ρY ρY
  let fstZ : Z ⟶ Y := pullback.fst ρY ρY
  let sndZ : Z ⟶ Y := pullback.snd ρY ρY
  let gZ : X ⟶ Z := pullback.lift j₀ (f ≫ j₀) (by rw [Category.assoc, hj₀, hf])
  have hg_fst : gZ ≫ fstZ = j₀ := pullback.lift_fst j₀ (f ≫ j₀) _
  have hg_snd : gZ ≫ sndZ = f ≫ j₀ := pullback.lift_snd j₀ (f ≫ j₀) _
  let XY : Scheme.{0} := pullback π ρY
  let p₁ : XY ⟶ X := pullback.fst π ρY
  let p₂ : XY ⟶ Y := pullback.snd π ρY
  have hXY_qc : QuasiCompact p₁ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback π ρY).flip (inferInstance : QuasiCompact ρY)
  let graph : X ⟶ XY := pullback.lift (𝟙 X) (f ≫ j₀) (by rw [Category.id_comp, Category.assoc, hj₀, hf])
  have hgraph_cl : IsClosedImmersion graph := by
    have : IsSeparated p₁ :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback π ρY).flip
        (inferInstance : IsSeparated ρY)
    have : IsClosedImmersion (graph ≫ p₁) := by
      rw [pullback.lift_fst]
      infer_instance
    exact IsClosedImmersion.of_comp graph p₁
  let hXY_to_Z : XY ⟶ Z :=
    pullback.lift (p₁ ≫ j₀) p₂ (by rw [Category.assoc, hj₀, pullback.condition])
  have hXY_Z_open : IsOpenImmersion hXY_to_Z := by
    have sq : IsPullback hXY_to_Z p₁ fstZ j₀ := by
      refine ⟨⟨pullback.lift_fst _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s => pullback.lift s.snd (s.fst ≫ sndZ) (by
          rw [Category.assoc, ← hj₀, ← Category.assoc, ← s.condition, Category.assoc,
            pullback.condition]))
        (fun s => by
          apply pullback.hom_ext
          · change (pullback.lift s.snd (s.fst ≫ sndZ) _ ≫ hXY_to_Z) ≫ fstZ = s.fst ≫ fstZ
            rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, s.condition]
          · change (pullback.lift s.snd (s.fst ≫ sndZ) _ ≫ hXY_to_Z) ≫ sndZ = s.fst ≫ sndZ
            rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
        (fun s => pullback.lift_fst _ _ _)
        (fun s m hm1 hm2 => by
          apply pullback.hom_ext
          · rw [hm2]; exact (pullback.lift_fst _ _ _).symm
          · have hms : (m ≫ hXY_to_Z) ≫ sndZ = s.fst ≫ sndZ := by rw [hm1]
            rw [Category.assoc, pullback.lift_snd] at hms
            rw [hms, pullback.lift_snd])⟩⟩
    exact MorphismProperty.of_isPullback sq.flip inferInstance
  have hg_fac : graph ≫ hXY_to_Z = gZ := by
    apply pullback.hom_ext
    · dsimp only [hXY_to_Z, fstZ]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp, hg_fst]
    · dsimp only [hXY_to_Z, sndZ]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hg_snd]
  have hg_imm : IsImmersion gZ := by
    rw [← hg_fac]
    have : IsImmersion graph := inferInstance
    have : IsImmersion hXY_to_Z := inferInstance
    exact IsImmersion.comp graph hXY_to_Z
  have hg_qc : QuasiCompact gZ := by
    rw [← hg_fac]
    have : QuasiCompact (graph ≫ p₁) := by
      rw [pullback.lift_fst]
      infer_instance
    have : QuasiCompact graph := QuasiCompact.of_comp graph p₁
    have : QuasiCompact (graph ≫ hXY_to_Z) := inferInstance
    exact this
  have hto_open : IsOpenImmersion gZ.toImage := inferInstance
  have hsndZ_proj : IsProjective sndZ :=
    IsProjective.of_isPullback (IsPullback.of_hasPullback ρY ρY) hprojY
  have hZ_proj : IsProjective (sndZ ≫ ρY) := IsProjective.comp sndZ ρY
  let Γ : Scheme.{0} := Scheme.Hom.image gZ
  let ιΓ : Γ ⟶ Z := gZ.imageι
  let ρΓ : Γ ⟶ Sp K := ιΓ ≫ sndZ ≫ ρY
  have hΓ_int : AlgebraicGeometry.IsIntegral Γ := isIntegral_image gZ
  have : IsProjective ιΓ := IsProjective.of_isClosedImmersion ιΓ
  have hΓ_proj : IsProjective ρΓ := IsProjective.comp ιΓ (sndZ ≫ ρY)
  have := hΓ_proj.isProper
  let pr₁ : Γ ⟶ Y := ιΓ ≫ fstZ
  let pr₂ : Γ ⟶ Y := ιΓ ≫ sndZ
  have hpr_eq : pr₁ ≫ ρY = pr₂ ≫ ρY := by
    dsimp [pr₁, pr₂, fstZ, sndZ]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hpr₁_proj : IsProjective pr₁ := by
    have : IsProjective (pr₁ ≫ ρY) := hpr_eq.symm ▸ hΓ_proj
    exact IsProjective.of_comp pr₁ ρY
  have hpr₂_proj : IsProjective pr₂ := IsProjective.comp ιΓ sndZ
  have hpr₁_birat : Birat pr₁ :=
    Birat.of_dominant_section (i := gZ.toImage) (j := j₀)
      (by dsimp [pr₁, ιΓ]; rw [← hg_fst, Scheme.Hom.toImage_imageι_assoc])
  have hpr₂_birat : Birat pr₂ := by
    have hto_comp : gZ.toImage ≫ pr₂ = f ≫ j₀ := by
      dsimp [pr₂, ιΓ]
      rw [Scheme.Hom.toImage_imageι_assoc, hg_snd]
    obtain ⟨U, iU, _, _, hU_iso, hU_dom⟩ := hb
    have hdom_Γ : IsDominant gZ.toImage := ⟨gZ.toImage.denseRange⟩
    have hdom_iU_g : IsDominant (iU ≫ gZ.toImage) := by
      rw [isDominant_iff]
      change Dense (Set.range ⇑(iU ≫ gZ.toImage))
      rw [dense_iff_inter_open]
      intro V hV hVne
      obtain ⟨a, haV, ⟨x, rfl⟩⟩ := hdom_Γ.denseRange.inter_open_nonempty V hV hVne
      obtain ⟨b, hbV, ⟨u, rfl⟩⟩ := (inferInstance : IsDominant iU).denseRange.inter_open_nonempty
        (gZ.toImage ⁻¹' V) (hV.preimage gZ.toImage.continuous) ⟨x, haV⟩
      exact ⟨gZ.toImage (iU u), hbV, u, rfl⟩
    have : IsDominant (iU ≫ f) := hU_dom
    have : IsOpenImmersion (iU ≫ f) := hU_iso
    have : IsOpenImmersion (iU ≫ f ≫ j₀) := by
      change IsOpenImmersion ((iU ≫ f) ≫ j₀)
      exact IsOpenImmersion.comp (iU ≫ f) j₀
    exact Birat.of_dominant_section (i := iU ≫ gZ.toImage) (j := iU ≫ f ≫ j₀)
      (by rw [Category.assoc, hto_comp])
  have hdimΓ : topologicalKrullDim Γ = 2 := by
    have := hΓ_int
    have h1 : topologicalKrullDim Γ = topologicalKrullDim Y := by
      obtain ⟨U, iU, _, _, _, _⟩ := hpr₁_birat
      have : Nonempty U := iU.denseRange.nonempty
      have := isIntegral_of_isOpenImmersion iU
      exact (dim_open (pr₁ ≫ ρY) iU).symm.trans (dim_open ρY (iU ≫ pr₁))
    exact h1.trans hdimY2
  obtain ⟨S, r, hr, _⟩ := exists_resolves_projective ρΓ isClosed_empty (Set.empty_ne_univ (α := Γ))
  have := hr.integral
  have hρS_proj : IsProjective (r ≫ ρΓ) := hr.projective
  have hρS_sm : Smooth (r ≫ ρΓ) := hr.snc.smooth
  have hr_birat : Birat r := hr.birat
  have hr_proj : IsProjective r := hr.projective_map
  have := hr.proper_comp
  have := hr_birat.isDominant
  have hdom_g : IsDominant gZ.toImage := ⟨gZ.toImage.denseRange⟩
  have hdimS : topologicalKrullDim S = 2 := by
    obtain ⟨U, iU, _, _, _, _⟩ := hr_birat
    have : Nonempty U := iU.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion iU
    exact (dim_open (r ≫ ρΓ) iU).symm.trans ((dim_open ρΓ (iU ≫ r)).trans hdimΓ)
  have hg_pr₂ : gZ.toImage ≫ pr₂ = f ≫ j₀ := by
    dsimp [pr₂, ιΓ]
    rw [Scheme.Hom.toImage_imageι_assoc, hg_snd]
  exact ⟨S, Γ, Y, hr.integral, hΓ_int, inferInstance, r ≫ ρΓ, hρS_proj, hρS_sm, ρΓ, hΓ_proj,
    ρY, hprojY, gZ.toImage, hto_open, hdom_g, r, hr_proj, hr_birat, pr₂, hpr₂_proj,
    hpr₂_birat, j₀, inferInstance, hdom_j₀, hdimS, hdimΓ, hj₀, hg_pr₂⟩

end GraphResolution

/-! ## Part 3: Lifting one-step contracted curves along algebraic base change and resolution -/

section CurveLifting

/-- A closed surjective continuous map between schemes does not decrease point height. -/
private theorem height_le_of_closed_surjective {X Y : Scheme.{0}}
    {p : X ⟶ Y} (hp_cl : IsClosedMap p) (y : X) :
    Order.height (p y) ≤ Order.height y := by
  suffices ∀ n : ℕ, ∀ y : X, (n : ℕ∞) ≤ Order.height (p y) → (n : ℕ∞) ≤ Order.height y by
    rw [Order.height_le_iff]
    intro c hc
    have hle : (c.length : ℕ∞) ≤ Order.height (p y) :=
      le_iSup₂ (f := fun (c : LTSeries Y) _ => (c.length : ℕ∞)) c hc
    exact this c.length y hle
  intro n
  induction n with
  | zero => intro _ _; exact bot_le
  | succ n ih =>
    intro y hnp
    have hlt : (n : ℕ∞) < Order.height (p y) := by
      have h1 : ((n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)) := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
      exact lt_of_lt_of_le h1 hnp
    have hlt' : ∃ x' < p y, (n : ℕ∞) < Order.height x' + 1 := by
      by_contra h
      push Not at h
      exact not_le_of_gt hlt (by
        rw [Order.height_eq_iSup_lt_height]
        exact iSup₂_le fun x' hx' => h x' hx')
    obtain ⟨x', hx', hnx'⟩ := hlt'
    have hnx'_le : (n : ℕ∞) ≤ Order.height x' := by
      have haux : ∀ (k : ℕ) (a : ℕ∞), (k : ℕ∞) < a + 1 → (k : ℕ∞) ≤ a := by
        intro k a h1
        by_cases htop : a = ⊤
        · rw [htop]; exact le_top
        · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
          rw [← hm] at h1 ⊢
          have h2 : (k : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by
            rw [Nat.cast_add, Nat.cast_one]; exact h1
          exact WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp h2))
      exact haux n (Order.height x') hnx'
    have hx'cl : x' ∈ closure ({p y} : Set Y) :=
      (specializes_iff_mem_closure (x := p y) (y := x')).mp hx'.le
    obtain ⟨z, hz_cl, hpz⟩ :
        ∃ z ∈ closure ({y} : Set X), p z = x' := by
      have hcl_im : IsClosed (p '' closure ({y} : Set X)) := hp_cl _ isClosed_closure
      have hsub : closure ({p y} : Set Y) ⊆ p '' closure ({y} : Set X) :=
        hcl_im.closure_subset_iff.mpr (singleton_subset_iff.mpr ⟨y, subset_closure rfl, rfl⟩)
      exact hsub hx'cl
    have hzy_le : z ≤ y := specializes_iff_mem_closure.mpr hz_cl
    have hzy : z < y := lt_of_le_not_ge hzy_le fun h =>
      hx'.ne (by rw [← hpz]; exact congrArg p (Specializes.antisymm h (specializes_iff_mem_closure.mpr hz_cl)).eq)
    have hnz : (n : ℕ∞) ≤ Order.height z :=
      ih z (show (n : ℕ∞) ≤ Order.height (p z) by rw [hpz]; exact hnx'_le)
    have hstep : Order.height z + 1 ≤ Order.height y := Order.height_add_one_le hzy
    have hcast : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
    rw [hcast]
    exact (add_le_add hnz le_rfl).trans hstep

private theorem infinite_maximalSpectrum_of_jacobson_domain (B : Type) [CommRing B]
    [IsDomain B] [IsJacobsonRing B] (hB_nf : ¬ IsField B) :
    Infinite (MaximalSpectrum B) := by
  rw [← Set.infinite_univ_iff]
  intro hfin
  classical
  have hTfin : (Set.univ : Set (MaximalSpectrum B)).Finite := hfin
  by_cases hTe : (Set.univ : Set (MaximalSpectrum B)).Nonempty
  · have hne_bot : ∀ m : MaximalSpectrum B, m.asIdeal ≠ ⊥ := by
      intro m hbot
      apply hB_nf
      refine ⟨exists_pair_ne B, mul_comm, fun {x} hx => ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; exact (hx rfl).elim
      · have hle : m.asIdeal ≤ Ideal.span {x} := by
          rw [hbot]; exact bot_le
        have htop : Ideal.span {x} = ⊤ := by
          by_contra hne
          exact hx0 (Ideal.span_singleton_eq_bot.mp (m.isMaximal.eq_of_le hne hle ▸ hbot))
        have h1 : (1 : B) ∈ Ideal.span {x} := htop ▸ Submodule.mem_top
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h1
        exact ⟨y, hy.symm⟩
    choose g hg_mem hg_ne using fun m : (Set.univ : Set (MaximalSpectrum B)) =>
      Submodule.exists_mem_ne_zero_of_ne_bot (hne_bot m.1)
    let a : B := ∏ m ∈ hTfin.toFinset.attach, g ⟨m.1, hTfin.mem_toFinset.mp m.2⟩
    have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hg_ne _
    have ha_in : ∀ m ∈ (Set.univ : Set (MaximalSpectrum B)), a ∈ m.asIdeal := by
      intro m hmT
      have hm_fin : m ∈ hTfin.toFinset := hTfin.mem_toFinset.mpr hmT
      let fAtt : {x // x ∈ hTfin.toFinset} → B := fun m' => g ⟨m'.1, hTfin.mem_toFinset.mp m'.2⟩
      have hprod : a = fAtt ⟨m, hm_fin⟩ *
          ∏ m' ∈ hTfin.toFinset.attach.erase ⟨m, hm_fin⟩, fAtt m' :=
        (Finset.mul_prod_erase hTfin.toFinset.attach fAtt (Finset.mem_attach _ ⟨m, hm_fin⟩)).symm
      rw [hprod]
      exact Ideal.mul_mem_right _ _ (hg_mem ⟨m, hmT⟩)
    have hrad0 : (⊥ : Ideal B).radical = ⊥ := le_antisymm
      (fun x hx => by
        obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hx
        have hk0 : x ^ k = 0 := Ideal.mem_bot.mp hk
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [pow_zero] at hk0; exact (one_ne_zero hk0).elim
        · exact (pow_eq_zero_iff hkpos.ne').mp hk0)
      (fun x hx => Ideal.mem_radical_iff.mpr ⟨1, by rw [pow_one]; exact hx⟩)
    have hjac : (⊥ : Ideal B).jacobson = Ring.jacobson B := by
      rw [Ring.jacobson_eq_sInf_isMaximal B, Ideal.jacobson]
      refine le_antisymm
        (le_sInf fun J hJ => sInf_le (show J ∈ {J : Ideal B | ⊥ ≤ J ∧ J.IsMaximal} from ⟨bot_le, hJ⟩))
        (le_sInf fun J ⟨_, hJ⟩ => sInf_le (show J ∈ {J : Ideal B | J.IsMaximal} from hJ))
    have hrad : (⊥ : Ideal B).radical = Ring.jacobson B :=
      (Ideal.radical_eq_jacobson ⊥).trans hjac
    rw [hrad0] at hrad
    have ha_not : a ∉ Ring.jacobson B := by
      rw [← hrad]; exact ha0
    rw [Ring.jacobson_eq_sInf_isMaximal B, Ideal.mem_sInf] at ha_not
    push Not at ha_not
    obtain ⟨J, hJmax, haJ⟩ := ha_not
    exact haJ (ha_in ⟨J, hJmax⟩ (Set.mem_univ _))
  · rw [Set.not_nonempty_iff_eq_empty] at hTe
    obtain ⟨J, hJmax⟩ := Ideal.exists_maximal B
    have hm_in : (⟨J, hJmax⟩ : MaximalSpectrum B) ∈ (Set.univ : Set (MaximalSpectrum B)) :=
      Set.mem_univ _
    rw [hTe] at hm_in
    exact hm_in

set_option maxHeartbeats 400000 in
/-- For a proper birational morphism between 2-dimensional integral schemes locally
of finite type over a field `K`, every height-1 point in the target is hit by a
height-1 point in the source whose closure maps into the target curve. -/
private theorem exists_height_one_map_le {K : Type} [Field K] {S Γ : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral Γ]
    [IsNoetherian S] [IsNoetherian Γ]
    (ρΓ : Γ ⟶ Sp K) [LocallyOfFiniteType ρΓ] [IsSeparated ρΓ]
    (hdimS : topologicalKrullDim S = 2) (hdimΓ : topologicalKrullDim Γ = 2)
    (r : S ⟶ Γ) [IsProper r] (hr : Birat r)
    {cΓ : Γ} (hcΓ : Order.height cΓ = 1) :
    ∃ dS : S, Order.height dS = 1 ∧ r '' closure ({dS} : Set S) ⊆ closure ({cΓ} : Set Γ) := by
  have := hr.isDominant
  have : AlgebraicGeometry.Surjective r := hr.surjective
  by_contra hnone
  push Not at hnone
  let F : Set S := r ⁻¹' closure ({cΓ} : Set Γ)
  have hFcl : IsClosed F := (isClosed_closure (s := {cΓ})).preimage r.continuous
  have hF_sub : ∀ t ∈ F, r '' closure ({t} : Set S) ⊆ closure ({cΓ} : Set Γ) := fun t ht => by
    have h1 : closure ({t} : Set S) ⊆ F := closure_minimal (singleton_subset_iff.mpr ht) hFcl
    exact (Set.image_mono h1).trans (Set.image_preimage_subset r _)
  have hgenS : Order.height (genericPoint S) = 2 :=
    WithBot.coe_injective
      ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans hdimS)
  have hgenΓ : Order.height (genericPoint Γ) = 2 :=
    WithBot.coe_injective
      ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans hdimΓ)
  have hF_cl_pt : ∀ t ∈ F, IsClosed ({t} : Set S) := by
    intro t ht
    by_contra hnc
    by_cases htg : t = genericPoint S
    · subst htg
      have hrgen : r (genericPoint S) = genericPoint Γ := r.genericPoint_map
      have hmem : genericPoint Γ ∈ closure ({cΓ} : Set Γ) := by
        rw [← hrgen]
        exact hF_sub _ ht ⟨genericPoint S, subset_closure rfl, rfl⟩
      have hne : cΓ ≠ genericPoint Γ := fun heq =>
        (by decide : (1 : ℕ∞) ≠ 2) (hcΓ.symm.trans (heq ▸ hgenΓ))
      have hcl_univ : closure ({cΓ} : Set Γ) = Set.univ := by
        have h1 : closure ({genericPoint Γ} : Set Γ) ⊆ closure ({cΓ} : Set Γ) :=
          closure_minimal (singleton_subset_iff.mpr hmem) isClosed_closure
        have h2 : closure ({genericPoint Γ} : Set Γ) = Set.univ := by
          ext w
          simp only [Set.mem_univ, iff_true]
          exact specializes_iff_mem_closure.mp (genericPoint_specializes w)
        rw [h2] at h1
        exact top_unique h1
      have hcg_eq : cΓ = genericPoint Γ :=
        ((show cΓ ⤳ genericPoint Γ from specializes_iff_mem_closure.mpr hmem).antisymm
          (genericPoint_specializes cΓ)).eq
      exact hne hcg_eq
    · exact hnone t (height_eq_one_of_not_isClosed hdimS hnc htg) (hF_sub t ht)
  have hF_disj : DiscreteTopology F := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨s', hs'⟩
    let Zcl : Closeds S := ⟨closure (F \ {s'}), isClosed_closure⟩
    have hZsub : (Zcl : Set S) ⊆ F := by
      rw [← hFcl.closure_eq]
      exact closure_mono Set.sdiff_subset
    have hs'_not : s' ∉ (Zcl : Set S) := by
      intro hs'Z
      have hs'_cl : s' ∈ closure ((Zcl : Set S) \ {s'}) := by
        have heq : closure ((Zcl : Set S) \ {s'}) = closure (F \ {s'}) := by
          apply Subset.antisymm
          · exact closure_minimal (fun w hw => hw.1) isClosed_closure
          · exact closure_mono fun w hw => ⟨subset_closure hw, hw.2⟩
        rw [heq]
        exact hs'Z
      obtain ⟨T, hTfin, hTcl, hTirr, hTeq⟩ :=
        NoetherianSpace.exists_finite_set_isClosed_irreducible Zcl.isClosed
      have hcl_eq' : closure ((Zcl : Set S) \ {s'}) = ⋃ C ∈ T, closure (C \ {s'}) := by
        apply Subset.antisymm
        · have hdiff : (Zcl : Set S) \ {s'} = ⋃ C ∈ T, C \ {s'} := by
            rw [hTeq]
            ext w
            simp only [Set.mem_sdiff, Set.mem_sUnion, Set.mem_iUnion, Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨C, hC, hwC⟩, hne⟩; exact ⟨C, hC, hwC, hne⟩
            · rintro ⟨C, hC, hwC, hne⟩; exact ⟨⟨C, hC, hwC⟩, hne⟩
          rw [hdiff]
          have hsub_iU : (⋃ C ∈ T, C \ {s'}) ⊆ ⋃ C ∈ T, closure (C \ {s'}) := by
            intro w hw
            obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.mp hw
            exact mem_iUnion₂.mpr ⟨C, hC, subset_closure hwC⟩
          exact (closure_mono hsub_iU).trans
            (hTfin.isClosed_biUnion (fun C _ => isClosed_closure)).closure_eq.le
        · exact iUnion₂_subset fun C hC =>
            closure_mono (Set.sdiff_subset_sdiff (hTeq ▸ Set.subset_sUnion_of_mem hC) Subset.rfl)
      rw [hcl_eq', Set.mem_iUnion₂] at hs'_cl
      obtain ⟨C, hCT, hs'C⟩ := hs'_cl
      have hC_sub : C ⊆ F := (hTeq ▸ Set.subset_sUnion_of_mem hCT).trans hZsub
      obtain ⟨y, hyC, hys'⟩ : ∃ y ∈ C, y ≠ s' := by
        by_contra hall
        push Not at hall
        have hsub : C \ {s'} = ∅ := by
          ext w
          simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hwC hne; exact hne (hall w hwC)
        rw [hsub, closure_empty] at hs'C
        exact hs'C
      let dS : S := (hTirr C hCT).genericPoint
      have hdS_eq : closure ({dS} : Set S) = C :=
        (hTirr C hCT).closure_genericPoint (hTcl C hCT)
      have hdSC : dS ∈ C := ((hTirr C hCT).isGenericPoint_genericPoint (hTcl C hCT)).mem
      have hdSF : dS ∈ F := hC_sub hdSC
      have hdS_nc : ¬ IsClosed ({dS} : Set S) := by
        intro hcl
        have hs'in : s' ∈ closure ({dS} : Set S) := by
          rw [hdS_eq]; exact (hTcl C hCT).closure_eq ▸ closure_mono Set.sdiff_subset hs'C
        have hyin : y ∈ closure ({dS} : Set S) := by
          rw [hdS_eq]; exact hyC
        have h1 : s' = dS := mem_singleton_iff.mp (hcl.closure_eq ▸ hs'in)
        have h2 : y = dS := mem_singleton_iff.mp (hcl.closure_eq ▸ hyin)
        exact hys' (h2.trans h1.symm)
      exact hdS_nc (hF_cl_pt dS hdSF)
    have heq : ({⟨s', hs'⟩} : Set F) = Subtype.val ⁻¹' (Zcl : Set S)ᶜ := by
      ext ⟨w, hw⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_compl_iff]
      constructor
      · intro h
        have hweq : w = s' := congrArg Subtype.val h
        subst hweq
        exact hs'_not
      · intro h
        by_contra hne
        exact h (subset_closure (show w ∈ F \ {s'} from ⟨hw, fun hweq => hne (Subtype.ext hweq)⟩))
    rw [heq]
    exact (Zcl.isClosed.isOpen_compl).preimage continuous_subtype_val
  have hF_fin : F.Finite := by
    have : CompactSpace F := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact F)
    have : Finite F := finite_of_compact_of_discrete
    exact Set.toFinite F
  have hcl_fin : (closure ({cΓ} : Set Γ)).Finite := by
    have himg : closure ({cΓ} : Set Γ) = r '' F := by
      apply Subset.antisymm
      · intro y hy
        obtain ⟨s, rfl⟩ := r.surjective y
        exact ⟨s, hy, rfl⟩
      · exact Set.image_subset_iff.mpr Subset.rfl
    rw [himg]
    exact hF_fin.image r
  obtain ⟨U, hU, hcΓU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⟨Set.univ, isOpen_univ⟩) (by trivial)
  let R := Γ(Γ, U)
  have : Nonempty U := ⟨⟨cΓ, hcΓU⟩⟩
  have hU_dom : AlgebraicGeometry.IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have : IsAffine U := hU
  have : AlgebraicGeometry.IsIntegral (Spec R) :=
    isIntegral_of_isOpenImmersion hU.isoSpec.inv
  have hR_dom : IsDomain R := (affine_isIntegral_iff R).mp inferInstance
  let fK : Spec R ⟶ Sp K := hU.isoSpec.inv ≫ U.ι ≫ ρΓ
  have hfK_lft : LocallyOfFiniteType fK := inferInstance
  have hφ_top_ft : fK.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp hfK_lft
  let φHom : CommRingCat.of K ⟶ R :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ fK.appTop ≫ (Scheme.ΓSpecIso R).hom
  let φ : K →+* R := φHom.hom
  have hft_of_iso : ∀ {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B),
      e.toRingHom.FiniteType := fun e =>
    RingHom.FiniteType.of_surjective e.toRingHom e.surjective
  have hφ_ft : φ.FiniteType :=
    RingHom.FiniteType.comp
      (RingHom.FiniteType.comp
        (hft_of_iso (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv)
        hφ_top_ft)
      (hft_of_iso (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv)
  have hSpec_inv_K : Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv =
      (Spec (CommRingCat.of K)).isoSpec.inv := by
    rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom)]
    rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, ← Scheme.isoSpec_Spec_hom, Iso.inv_hom_id]
  have hSpec_φ : Spec.map φHom = fK := by
    change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ fK.appTop ≫ (Scheme.ΓSpecIso R).hom) = fK
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_hom R]
    change ((Spec R).toSpecΓ ≫ Spec.map fK.appTop) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv = fK
    rw [← Scheme.toSpecΓ_naturality fK, Category.assoc, hSpec_inv_K]
    change fK ≫ (Spec (CommRingCat.of K)).isoSpec.hom ≫ (Spec (CommRingCat.of K)).isoSpec.inv = fK
    rw [Iso.hom_inv_id, Category.comp_id]
  let P : PrimeSpectrum R := hU.primeIdealOf ⟨cΓ, hcΓU⟩
  have hP_not_max : ¬ P.asIdeal.IsMaximal := by
    intro hPmax
    let L := R ⧸ P.asIdeal
    let _ : Field L := Ideal.Quotient.field P.asIdeal
    have hq_ft : ((Ideal.Quotient.mk P.asIdeal).comp φ).FiniteType :=
      RingHom.FiniteType.comp
        (RingHom.FiniteType.of_surjective (Ideal.Quotient.mk P.asIdeal) Ideal.Quotient.mk_surjective)
        hφ_ft
    let _ : Algebra K L := ((Ideal.Quotient.mk P.asIdeal).comp φ).toAlgebra
    have : Algebra.FiniteType K L := hq_ft
    classical
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := L)
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let fMvAlg : MvPolynomial (Fin s.card) K →ₐ[K] L :=
      MvPolynomial.aeval (fun i => (e i).1 : Fin s.card → L)
    let fMv : MvPolynomial (Fin s.card) K →+* L := fMvAlg.toRingHom
    have hfMv_surj : Function.Surjective fMv := by
      have hle : Algebra.adjoin K (s : Set L) ≤ fMvAlg.range := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        exact ⟨MvPolynomial.X (e.symm ⟨y, hy⟩), by simp [fMvAlg]⟩
      have htop : fMvAlg.range = ⊤ := top_unique (hs ▸ hle)
      intro y
      have hy : y ∈ fMvAlg.range := htop ▸ Algebra.mem_top
      exact hy
    have hint : (algebraMap K L).IsIntegral := by
      have h1 := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
        (R := K) (σ := Fin s.card) fMv hfMv_surj
      have h2 : fMv.comp MvPolynomial.C = algebraMap K L := by
        ext x; simp [fMv, fMvAlg]
      rwa [h2] at h1
    have hfin : (algebraMap K L).Finite := RingHom.IsIntegral.to_finite hint hq_ft
    have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
      (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr hfin
    have hcomp : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) ≫ fK =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [← hSpec_φ, ← Spec.map_comp]
      congr 1
    have : IsFinite (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) ≫ fK) := by
      rw [hcomp]; infer_instance
    have : IsProper (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) ≫ fK) := inferInstance
    have hιP_over : IsProper
        ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) ≫ hU.isoSpec.inv ≫ U.ι) ≫ ρΓ) := by
      change IsProper (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) ≫ fK)
      infer_instance
    have : IsProper (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) ≫ hU.isoSpec.inv ≫ U.ι) :=
      IsProper.of_comp _ ρΓ
    let ιP : Spec (CommRingCat.of L) ⟶ Γ :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) ≫ hU.isoSpec.inv ≫ U.ι
    have hιP_rng : Set.range ⇑ιP = {cΓ} := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        have hp : p = genericPoint (Spec (CommRingCat.of L)) := Subsingleton.elim _ _
        subst hp
        change U.ι (hU.isoSpec.inv (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L))))) = cΓ
        have h1 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L))) = P := by
          have hle : P.asIdeal ≤ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L)))).asIdeal := fun x hx => by
            change Ideal.Quotient.mk P.asIdeal x ∈ (genericPoint (Spec (CommRingCat.of L))).asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
            exact Submodule.zero_mem _
          have hne : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L)))).asIdeal ≠ ⊤ := by
            intro htop
            have hmem : (1 : R) ∈ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L)))).asIdeal := by
              rw [htop]; exact Submodule.mem_top
            have h0 : Ideal.Quotient.mk P.asIdeal 1 ∈ (genericPoint (Spec (CommRingCat.of L))).asIdeal := hmem
            rw [map_one] at h0
            exact (genericPoint (Spec (CommRingCat.of L))).isPrime.ne_top
              (Ideal.eq_top_of_isUnit_mem _ h0 isUnit_one)
          exact PrimeSpectrum.ext (hPmax.eq_of_le hne hle).symm
        rw [h1]
        exact hU.fromSpec_primeIdealOf ⟨cΓ, hcΓU⟩
      · intro hz
        rw [mem_singleton_iff.mp hz]
        refine ⟨genericPoint (Spec (CommRingCat.of L)), ?_⟩
        change U.ι (hU.isoSpec.inv (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L))))) = cΓ
        have h1 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L))) = P := by
          have hle : P.asIdeal ≤ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L)))).asIdeal := fun x hx => by
            change Ideal.Quotient.mk P.asIdeal x ∈ (genericPoint (Spec (CommRingCat.of L))).asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
            exact Submodule.zero_mem _
          have hne : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L)))).asIdeal ≠ ⊤ := by
            intro htop
            have hmem : (1 : R) ∈ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P.asIdeal)) (genericPoint (Spec (CommRingCat.of L)))).asIdeal := by
              rw [htop]; exact Submodule.mem_top
            have h0 : Ideal.Quotient.mk P.asIdeal 1 ∈ (genericPoint (Spec (CommRingCat.of L))).asIdeal := hmem
            rw [map_one] at h0
            exact (genericPoint (Spec (CommRingCat.of L))).isPrime.ne_top
              (Ideal.eq_top_of_isUnit_mem _ h0 isUnit_one)
          exact PrimeSpectrum.ext (hPmax.eq_of_le hne hle).symm
        rw [h1]
        exact hU.fromSpec_primeIdealOf ⟨cΓ, hcΓU⟩
    have hcl_cΓ : IsClosed ({cΓ} : Set Γ) := by
      rw [← hιP_rng]
      exact ιP.isClosedMap.isClosed_range
    have h0 : Order.height cΓ = 0 := (height_eq_zero_iff_isClosed cΓ).mpr hcl_cΓ
    exact (by decide : (1 : ℕ∞) ≠ 0) (hcΓ.symm.trans h0)
  let A := R ⧸ P.asIdeal
  have hA_dom : IsDomain A := Ideal.Quotient.isDomain P.asIdeal
  have hA_not_field : ¬ IsField A := fun hfld =>
    hP_not_max ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P.asIdeal).mpr hfld)
  have hq_ftA : ((Ideal.Quotient.mk P.asIdeal).comp φ).FiniteType :=
    RingHom.FiniteType.comp
      (RingHom.FiniteType.of_surjective (Ideal.Quotient.mk P.asIdeal) Ideal.Quotient.mk_surjective)
      hφ_ft
  let _ : Algebra K A := ((Ideal.Quotient.mk P.asIdeal).comp φ).toAlgebra
  have : Algebra.FiniteType K A := hq_ftA
  have hA_jac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K) (B := A)
  have hMax_inf : Infinite (MaximalSpectrum A) :=
    infinite_maximalSpectrum_of_jacobson_domain A hA_not_field
  let embed : MaximalSpectrum A → Γ := fun m =>
    U.ι (hU.isoSpec.inv (PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal) m.toPrimeSpectrum))
  have hembed_inj : Function.Injective embed := by
    intro m₁ m₂ heq
    have h1 : PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal) m₁.toPrimeSpectrum =
        PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal) m₂.toPrimeSpectrum :=
      hU.isoSpec.inv.isEmbedding.injective (U.ι.isEmbedding.injective heq)
    apply MaximalSpectrum.toPrimeSpectrum_injective
    apply PrimeSpectrum.ext
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmem : r ∈ (PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal) m₁.toPrimeSpectrum).asIdeal ↔
        r ∈ (PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal) m₂.toPrimeSpectrum).asIdeal := by
      rw [h1]
    exact hmem
  have hembed_sub : Set.range embed ⊆ closure ({cΓ} : Set Γ) := by
    rintro _ ⟨m, rfl⟩
    have hPQ : P ≤ PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal) m.toPrimeSpectrum := by
      intro x hx
      change Ideal.Quotient.mk P.asIdeal x ∈ m.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact m.asIdeal.zero_mem
    have hspec : P ⤳ PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal) m.toPrimeSpectrum :=
      (PrimeSpectrum.le_iff_specializes P _).mp hPQ
    have h1 := hspec.map (hU.isoSpec.inv ≫ U.ι).continuous
    have hPeq : (hU.isoSpec.inv ≫ U.ι) P = cΓ := hU.fromSpec_primeIdealOf ⟨cΓ, hcΓU⟩
    rw [hPeq] at h1
    exact specializes_iff_mem_closure.mp h1
  have hfin_pre : (Set.univ : Set (MaximalSpectrum A)).Finite := by
    rw [← Set.preimage_range embed]
    exact (hcl_fin.subset hembed_sub).preimage hembed_inj.injOn
  exact hMax_inf.not_finite (Set.finite_univ_iff.mp hfin_pre)

/-- Lift `n` one-step contracted curves with pairwise distinct closed images to
the base change `X' = X ×_K Kbar` over `K = AlgebraicClosure t.K`. -/
theorem exists_lifted_oneStep_contracted (t : ArithmeticCandidate)
    (hb : Birat t.r.c.f) (hinf : (oneStepContracted t.r.c.f).Infinite) (n : ℕ) :
    let K := AlgebraicClosure t.K
    let jK : Sp K ⟶ Sp t.K := Sp.map (algebraMap t.K K)
    let X' := pullback t.r.c.π jK
    let f' : X' ⟶ X' := Extension.baseMap t.r.c.π t.r.c.f t.r.c.over jK
    ∃ c : Fin n → X',
      (∀ i, Order.height (c i) = 1) ∧
      (∀ i, IsClosed {f' (c i)}) ∧
      (∀ i, f' '' closure {c i} = {f' (c i)}) ∧
      (∀ i j, i ≠ j → f' (c i) ≠ f' (c j)) := by
  intro K jK X' f'
  let pX : X' ⟶ t.r.c.X := pullback.fst t.r.c.π jK
  have := t.geometric
  have := IsQuasiProjective.locallyOfFiniteType t.r.c.π
  have hX'int : AlgebraicGeometry.IsIntegral X' :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback t.r.c.π jK)
  have hπ'_qp : IsQuasiProjective (pullback.snd t.r.c.π jK) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t.r.c.π jK) inferInstance
  have : LocallyOfFiniteType (pullback.snd t.r.c.π jK) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t.r.c.π jK) inferInstance
  have : AlgebraicGeometry.IsIntegral X' := hX'int
  have : IsIntegralHom jK :=
    IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral t.K K))
  have : IsIntegralHom pX := inferInstance
  have : AlgebraicGeometry.Surjective jK :=
    AlgebraicGeometry.Surjective.mk fun y => ⟨genericPoint (Sp K), Subsingleton.elim _ _⟩
  have : AlgebraicGeometry.Surjective pX :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t.r.c.π jK).flip inferInstance
  have : IsDominant pX := ⟨pX.surjective.denseRange⟩
  have hdimX' : topologicalKrullDim X' = 2 := by
    apply le_antisymm
    · exact (DML.IntegralFibers.dim_le pX).trans t.r.c.dim.le
    · have h1 : topologicalKrullDim X' = Order.krullDim X' := Scheme.topologicalKrullDim_eq X'
      have h2 : topologicalKrullDim t.r.c.X = Order.krullDim t.r.c.X :=
        Scheme.topologicalKrullDim_eq t.r.c.X
      rw [h1, Order.krullDim_eq_iSup_height, le_iSup_iff]
      intro b hb
      rw [← t.r.c.dim, h2, Order.krullDim_eq_iSup_height]
      refine iSup_le fun x => ?_
      obtain ⟨y, rfl⟩ := pX.surjective x
      exact (WithBot.coe_le_coe.mpr (height_le_of_closed_surjective pX.isClosedMap y)).trans (hb y)
  have hgen_pX : pX (genericPoint X') = genericPoint t.r.c.X := pX.genericPoint_map
  have hsq : IsPullback pX f' t.r.c.f pX := Extension.square t.r.c.π t.r.c.f t.r.c.over jK
  have hf'_comm : f' ≫ pX = pX ≫ t.r.c.f := hsq.w.symm
  obtain ⟨c0, hc0_mem, hc0_ht, hc0_img, hc0_cl, hc0_ne⟩ :=
    exists_distinct_oneStep_contracted t hb hinf n
  have hgen2 : Order.height (genericPoint t.r.c.X) = 2 :=
    WithBot.coe_injective
      ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans t.r.c.dim)
  have hc0_ne_gen : ∀ i : Fin n, c0 i ≠ genericPoint t.r.c.X := fun i hg => by
    have h0 : Order.height (c0 i) = 2 := hg ▸ hgen2
    exact (by decide : (2 : ℕ∞) ≠ 1) (h0.symm.trans (hc0_ht i))
  have hex_lift : ∀ i : Fin n, ∃ x : X', pX x = c0 i := fun i => pX.surjective (c0 i)
  choose c' hc' using hex_lift
  have hc'_nc : ∀ i : Fin n, ¬ IsClosed {c' i} := fun i hcl => by
    have himg : pX '' closure ({c' i} : Set X') = {c0 i} := by
      rw [hcl.closure_eq, Set.image_singleton, hc' i]
    exact (hc0_mem i).1 (himg ▸ pX.isClosedMap _ isClosed_closure)
  have hc'_ne_gen : ∀ i : Fin n, c' i ≠ genericPoint X' := fun i hg =>
    hc0_ne_gen i (by rw [← hc' i, hg, hgen_pX])
  have hc'_ht : ∀ i : Fin n, Order.height (c' i) = 1 := fun i => by
    have := qp_noetherian (pullback.snd t.r.c.π jK)
    exact height_eq_one_of_not_isClosed hdimX' (hc'_nc i) (hc'_ne_gen i)
  have hf'_cl : ∀ i : Fin n, IsClosed {f' (c' i)} := fun i =>
    DML.IntegralFibers.reflects_closed pX (f' (c' i)) (by
      rw [← Scheme.Hom.comp_apply, hf'_comm, Scheme.Hom.comp_apply, hc' i]
      exact hc0_cl i)
  refine ⟨c', hc'_ht, hf'_cl, fun i => ?_, fun i j hij heq => ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hsub : closure ({c' i} : Set X') ⊆ f' ⁻¹' {f' (c' i)} :=
        ((hf'_cl i).preimage f'.continuous).closure_subset_iff.mpr (singleton_subset_iff.mpr rfl)
      exact mem_singleton_iff.mpr (hsub hw)
    · rintro _ rfl
      exact ⟨c' i, subset_closure rfl, rfl⟩
  · apply hc0_ne i j hij
    rw [← hc' i, ← hc' j, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hf'_comm]
    change pX (f' (c' i)) = pX (f' (c' j))
    rw [heq]

end CurveLifting

/-! ## Part 4: Finiteness of one-step contractions and Theorem 1.2 -/

section FinitenessAndTheorem

set_option maxHeartbeats 400000 in
/-- On any arithmetic candidate with a birational self-map, only finitely many
irreducible curves are contracted in one step to a closed point with Zariski-dense
forward orbit. -/
theorem ArithmeticCandidate.finite_oneStepContracted (t : ArithmeticCandidate)
    (hb : Birat t.r.c.f) : (oneStepContracted t.r.c.f).Finite := by
  by_contra hinf
  have hinf' : (oneStepContracted t.r.c.f).Infinite := Set.not_finite.mp hinf
  let K := AlgebraicClosure t.K
  let jK : Sp K ⟶ Sp t.K := Sp.map (algebraMap t.K K)
  let X' := pullback t.r.c.π jK
  let pX : X' ⟶ t.r.c.X := pullback.fst t.r.c.π jK
  let π' : X' ⟶ Sp K := pullback.snd t.r.c.π jK
  let f' : X' ⟶ X' := Extension.baseMap t.r.c.π t.r.c.f t.r.c.over jK
  have := t.geometric
  have := IsQuasiProjective.locallyOfFiniteType t.r.c.π
  have hX'int : AlgebraicGeometry.IsIntegral X' :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback t.r.c.π jK)
  have hπ'_qp : IsQuasiProjective π' :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t.r.c.π jK) inferInstance
  have : LocallyOfFiniteType π' :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t.r.c.π jK) inferInstance
  have : AlgebraicGeometry.IsIntegral X' := hX'int
  have : IsIntegralHom jK :=
    IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral t.K K))
  have : IsIntegralHom pX := inferInstance
  have : AlgebraicGeometry.Surjective jK :=
    AlgebraicGeometry.Surjective.mk fun y => ⟨genericPoint (Sp K), Subsingleton.elim _ _⟩
  have : AlgebraicGeometry.Surjective pX :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t.r.c.π jK).flip inferInstance
  have : IsDominant pX := ⟨pX.surjective.denseRange⟩
  have hdimX' : topologicalKrullDim X' = 2 := by
    apply le_antisymm
    · exact (DML.IntegralFibers.dim_le pX).trans t.r.c.dim.le
    · have h1 : topologicalKrullDim X' = Order.krullDim X' := Scheme.topologicalKrullDim_eq X'
      have h2 : topologicalKrullDim t.r.c.X = Order.krullDim t.r.c.X :=
        Scheme.topologicalKrullDim_eq t.r.c.X
      rw [h1, Order.krullDim_eq_iSup_height, le_iSup_iff]
      intro b hb
      rw [← t.r.c.dim, h2, Order.krullDim_eq_iSup_height]
      refine iSup_le fun x => ?_
      obtain ⟨y, rfl⟩ := pX.surjective x
      exact (WithBot.coe_le_coe.mpr (height_le_of_closed_surjective pX.isClosedMap y)).trans (hb y)
  have hf'_over : f' ≫ π' = π' := Extension.over t.r.c.π t.r.c.f t.r.c.over jK
  have hb' : Birat f' :=
    BiratReduction.birat_base_change (Extension.square t.r.c.π t.r.c.f t.r.c.over jK) hb
  obtain ⟨S, Γ, Y, hSint, hΓint, hYint, ρS, hρS_proj, hρS_sm, ρΓ, hρΓ_proj, ρY, hρY_proj,
    g, hg_open, hg_qc, r, hr_proj, hr_birat, pr₂, hpr₂_proj, hpr₂_birat,
    j₀, hj₀_open, hj₀_dom, hdimS, hdimΓ, hj₀_over, hg_pr₂⟩ :=
    exists_smooth_projective_model π' hdimX' f' hf'_over hb'
  have : AlgebraicGeometry.IsIntegral S := hSint
  have : AlgebraicGeometry.IsIntegral Γ := hΓint
  have : AlgebraicGeometry.IsIntegral Y := hYint
  have : IsProjective ρS := hρS_proj
  have : Smooth ρS := hρS_sm
  have : IsProjective ρΓ := hρΓ_proj
  have : IsQuasiProjective ρΓ := IsProjective.isQuasiProjective ρΓ
  have : IsSeparated ρΓ := IsQuasiProjective.isSeparated ρΓ
  have : IsProjective ρY := hρY_proj
  have := IsProjective.isProper ρS
  have := IsProjective.isProper ρΓ
  have := IsProjective.isProper ρY
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace ρY
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated ρY
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace ρS
  have : CompactSpace Γ := QuasiCompact.compactSpace_of_compactSpace ρΓ
  have : AlgebraicGeometry.IsNoetherian S :=
    @AlgebraicGeometry.IsNoetherian.mk S (LocallyOfFiniteType.isLocallyNoetherian ρS) inferInstance
  have : AlgebraicGeometry.IsNoetherian Γ :=
    @AlgebraicGeometry.IsNoetherian.mk Γ (LocallyOfFiniteType.isLocallyNoetherian ρΓ) inferInstance
  have : IsProjective r := hr_proj
  have := IsProjective.isProper r
  let b₂ : S ⟶ Y := r ≫ pr₂
  have hb₂_proj : IsProjective b₂ := IsProjective.comp r pr₂
  have hb₂_birat : Birat b₂ := hr_birat.comp hpr₂_birat
  have := IsProjective.isProper b₂
  have : IsDominant b₂ := hb₂_birat.isDominant
  have : FiniteDimensional ℝ (NOne S) := nOne_finite ρS
  let n : ℕ := Module.finrank ℝ (NOne S) + 1
  obtain ⟨c, hc_ht, hc_cl, hc_img, hc_ne⟩ :=
    exists_lifted_oneStep_contracted t hb hinf' n
  let cΓ : Fin n → Γ := fun i => g (c i)
  have hcΓ_ht : ∀ i : Fin n, Order.height (cΓ i) = 1 := fun i =>
    (Scheme.Hom.height_eq_of_isOpenImmersion ρΓ g (c i)).trans (hc_ht i)
  have hpr₂_sub : ∀ i : Fin n, pr₂ '' closure ({cΓ i} : Set Γ) ⊆ {j₀ (f' (c i))} := fun i => by
    let q₀ : Sp K ⟶ X' := pointOfClosedPoint π' (f' (c i)) (hc_cl i)
    have hq₀_cl : IsClosedImmersion (q₀ ≫ j₀) :=
      isClosedImmersion_of_comp_eq_id ρY (q₀ ≫ j₀) (by rw [Category.assoc, hj₀_over, pointOfClosedPoint_comp])
    have hq₀_rng : Set.range (⇑(q₀ ≫ j₀)) = {j₀ (f' (c i))} :=
      Set.range_eq_singleton fun p => by
        rw [Scheme.Hom.comp_apply, Subsingleton.elim p (genericPoint (Sp K))]
        exact congrArg j₀ (pointOfClosedPoint_apply π' (f' (c i)) (hc_cl i) _)
    have hcl_Y : IsClosed ({j₀ (f' (c i))} : Set Y) := by
      rw [← hq₀_rng]
      exact (q₀ ≫ j₀).isClosedEmbedding.isClosed_range
    have hsub : closure ({cΓ i} : Set Γ) ⊆ pr₂ ⁻¹' {j₀ (f' (c i))} :=
      (hcl_Y.preimage pr₂.continuous).closure_subset_iff.mpr
        (singleton_subset_iff.mpr (by
          change pr₂ (g (c i)) = j₀ (f' (c i))
          rw [← Scheme.Hom.comp_apply, hg_pr₂, Scheme.Hom.comp_apply]))
    exact Set.image_subset_iff.mpr hsub
  choose dS hdS_ht hdS_sub using fun i : Fin n =>
    exists_height_one_map_le ρΓ hdimS hdimΓ r hr_birat (hcΓ_ht i)
  have hb₂_sub : ∀ i : Fin n, b₂ '' closure ({dS i} : Set S) ⊆ {j₀ (f' (c i))} := fun i => by
    calc b₂ '' closure ({dS i} : Set S)
        = pr₂ '' (r '' closure ({dS i} : Set S)) := by
          change (pr₂ ∘ r) '' closure ({dS i} : Set S) = _; rw [Set.image_comp]
      _ ⊆ pr₂ '' closure ({cΓ i} : Set Γ) := Set.image_mono (hdS_sub i)
      _ ⊆ {j₀ (f' (c i))} := hpr₂_sub i
  have hb₂_pt : ∀ i : Fin n, b₂ (dS i) = j₀ (f' (c i)) := fun i => by
    obtain ⟨s, hs⟩ := hr_birat.surjective.surj (cΓ i)
    have h1 : r (dS i) ∈ closure ({cΓ i} : Set Γ) := hdS_sub i ⟨dS i, subset_closure rfl, rfl⟩
    have h2 : pr₂ (r (dS i)) = j₀ (f' (c i)) :=
      mem_singleton_iff.mp (hpr₂_sub i ⟨r (dS i), h1, rfl⟩)
    exact h2
  have hdS_disj : ∀ i k : Fin n, i ≠ k → Disjoint (closure {dS i}) (closure {dS k}) := by
    intro i k hij
    rw [Set.disjoint_left]
    intro w hwi hwk
    have h1 : b₂ w = j₀ (f' (c i)) :=
      mem_singleton_iff.mp (hb₂_sub i ⟨w, hwi, rfl⟩)
    have h2 : b₂ w = j₀ (f' (c k)) :=
      mem_singleton_iff.mp (hb₂_sub k ⟨w, hwk, rfl⟩)
    exact hc_ne i k hij (j₀.isEmbedding.injective (h1.symm.trans h2))
  obtain ⟨A, hA⟩ := IsProjective.exists_isVeryAmple ρY
  let H : S.Line := b₂.lineMap A
  have hH_big : Big H := Big.pull_birat (ample_of_very hA).big hb₂_birat
  have hH_nef : ∀ z : S, Order.height z = 1 → 0 ≤ weight H z :=
    fun z hz => weight_nonneg_of_globallyGenerated' ρS (hA.globallyGenerated.pull b₂) hz
  have hH_orth : ∀ i : Fin n, intersection ρS hdimS H (primeLine (dS i)) = 0 := by
    intro i
    rw [intersection_comm, intersection_prime ρS hdimS (hdS_ht i) H]
    refine weight_contracted ρS (hdS_ht i) ρY b₂ A fun z w => ?_
    have hz_mem : b₂ (incl (dS i) z) = b₂ (dS i) := by
      rw [hb₂_pt i]
      exact mem_singleton_iff.mp
        (hb₂_sub i ⟨incl (dS i) z, (locus_range (dS i)).le (mem_range_self z), rfl⟩)
    have hw_mem : b₂ (incl (dS i) w) = b₂ (dS i) := by
      rw [hb₂_pt i]
      exact mem_singleton_iff.mp
        (hb₂_sub i ⟨incl (dS i) w, (locus_range (dS i)).le (mem_range_self w), rfl⟩)
    exact hz_mem.trans hw_mem.symm
  have hdS_neg : ∀ i : Fin n,
      intersection ρS hdimS (primeLine (dS i)) (primeLine (dS i)) < 0 := fun i =>
    self_intersection_neg_of_big_nef_orth ρS hdimS hH_big hH_nef (hdS_ht i) (hH_orth i)
  have hle : n ≤ Module.finrank ℝ (NOne S) :=
    finrank_lt_of_disjoint_negative ρS hdimS dS hdS_ht hdS_disj hdS_neg
  exact Nat.not_succ_le_self (Module.finrank ℝ (NOne S)) hle

/-- Paper Theorem 1.2 (scheme form), conditional on the one-step contraction
reduction `(oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite`. -/
theorem birational_surface_theorem_of_oneStep_reduction
    (hred : ∀ t : ArithmeticCandidate, Birat t.r.c.f →
      (oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    SchemeDML f :=
  birational_surface_iff.mpr
    (fun t hbir _ _ _ =>
      t.infinite_contractions hbir (hred t hbir (t.finite_oneStepContracted hbir)))
    K π (by exact_mod_cast hdim.le) f hf hb

/-- Paper Theorem 1.2 (field form), conditional on the one-step contraction
reduction `(oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite`. -/
theorem birational_field_theorem_of_oneStep_reduction
    (hred : ∀ t : ArithmeticCandidate, Birat t.r.c.f →
      (oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf :=
  birational_field_iff.mpr
    (fun t hbir _ _ _ =>
      t.infinite_contractions hbir (hred t hbir (t.finite_oneStepContracted hbir)))
    K π hdim f hf hb

end FinitenessAndTheorem

end DML
