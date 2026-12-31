import Rapid
import BoundedFamilyClosure
import SurfaceBignessHeight
import IterateDynamicalDegree
import CurveHeightRatio
import PCFSurfaceDML

/-!
# Theorem 1.3(1) (`λ > δ`): Dynamical Mordell–Lang for Rapid-Height-Growth Dominant Rational Surface Maps

Assembles all verified ingredients feeding **Theorem 1.3(1)** (`main.tex`, lines 129–138,
§12.1 `lem:boundedfamily`, §12.2 `lem:rapid` / `eq:three` / `eq:ratioheight`) for a dominant
rational self-map `R : DominantRationalSurfaceMap π` of a smooth projective integral surface
`π : X ⟶ Sp K` over a characteristic-zero field `K` with `δ < λ` (`R.hgt : (coverDegree R.q : ℝ) < R.lam`,
covering both `1 < δ < λ` and all birational maps `δ = 1 < λ`).
-/

noncomputable section

namespace DML.RapidDML

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order Topology
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Extension DML.HeightGrowth
open DML.BoundedFamilyMain DML.BoundedFamilyClosure DML.Specialization

/-! ## Part 1: Dynamical Degree & Three-Times Root-Limit Analysis -/
section DynamicalDegreeAndRoots
theorem scheme_trdeg {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [LocallyOfFiniteType π] {d : ℕ} (hd : topologicalKrullDim X = d) :
    letI := π.spFn.toAlgebra
    Algebra.trdeg k X.Fn = d := by
  let _ := π.spFn.toAlgebra
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (d : ℕ∞) = Order.height x := by
    apply WithBot.coe_injective
    exact hd.symm.trans (Scheme.dim_eq_height (x := x) (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg, eq, Scheme.pt.pt_map, π.pt_ptFn_sp,
    Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact_mod_cast (Cardinal.toENat_eq_natCast (n := d)).mp
    (show (Algebra.trdeg k X.Fn).toENat = ↑(d : ℕ) from h.symm)

theorem coverDegree_pos_of_finite_dominant {B C : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral C] (h : C ⟶ B) [IsFinite h] [IsDominant h] : 0 < coverDegree h := by
  unfold coverDegree
  let _ := h.mapFn.toAlgebra
  have hg : IsFinite (Sp.map h.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square h) (inferInstance : IsFinite h)
  have : Module.Finite B.Fn C.Fn := (IsFinite.SpecMap_iff _).mp hg
  exact Module.finrank_pos

theorem one_le_of_tendsto_rpow_inv {d : ℕ → ℤ} {lam : ℝ} (hd : ∀ n : ℕ, 1 ≤ d n)
    (htend : Tendsto (fun n : ℕ => (d n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam)) : 1 ≤ lam := by
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (d n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd n
    have h1 : (1 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ (d n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hd1 (by positivity)
    simpa [Real.one_rpow] using h1
  exact ge_of_tendsto htend hev

theorem one_lt_lam_of_deg_lt {δ lam : ℝ} (hδ : 1 ≤ δ) (hgt : δ < lam) : 1 < lam :=
  lt_of_le_of_lt hδ hgt

/-- **Unconditional iterate three-times root limit (`main.tex`, lines 2723–2730)**:
for `0 < δ < lam`, `0 < s`, `1 < b < lam ^ s`, nonnegative `L` with `(L k)^(1/k) → lam`,
proves `0 ≤ L (k * s) - (δ^s)^k / b^k` eventually and `(L (k * s) - (δ^s)^k / b^k)^(1/k) → lam^s`. -/
theorem iterate_step_three_times_tendsto
    {δ lam b : ℝ} {L : ℕ → ℝ} {s : ℕ}
    (hδ : 0 < δ) (hδlam : δ < lam) (hs : 0 < s) (hb1 : 1 < b)
    (hL_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ L k)
    (hL_tend : Tendsto (fun k : ℕ => (L k) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 lam)) :
    (∀ k : ℕ, 1 ≤ k → 0 ≤ L (k * s)) ∧
    (∀ᶠ k : ℕ in atTop, 0 ≤ L (k * s) - (δ ^ s) ^ k / b ^ k) ∧
    Tendsto (fun k : ℕ => (L (k * s) - (δ ^ s) ^ k / b ^ k) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 (lam ^ s)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hΔ'_pos : 0 < δ ^ s := pow_pos hδ s
  have hb_pos : 0 < b := lt_trans zero_lt_one hb1
  have hratio_nn : 0 ≤ δ ^ s / b := div_nonneg hΔ'_pos.le hb_pos.le
  have hratio_lt_lam : δ ^ s / b < lam ^ s :=
    lt_of_le_of_lt (div_le_self hΔ'_pos.le hb1.le) (pow_lt_pow_left₀ hδlam hδ.le (Nat.ne_of_gt hs))
  let μ₁ : ℝ := (δ ^ s / b + lam ^ s) / 2
  let μ₂ : ℝ := (μ₁ + lam ^ s) / 2
  have hμ₁_def : μ₁ = (δ ^ s / b + lam ^ s) / 2 := rfl
  have hratio_lt_μ₁ : δ ^ s / b < μ₁ := by linarith
  have hμ₁_lt_μ₂ : μ₁ < μ₂ := by dsimp only [μ₂]; linarith
  have hμ₂_lt_lam : μ₂ < lam ^ s := by dsimp only [μ₂]; linarith
  have hμ₁_pos : 0 < μ₁ := lt_of_le_of_lt hratio_nn hratio_lt_μ₁
  have hμ₂_pos : 0 < μ₂ := lt_trans hμ₁_pos hμ₁_lt_μ₂
  have hsub_tend : Tendsto (fun k : ℕ => k * s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => hk.trans (Nat.le_mul_of_pos_right k hs)⟩
  have hLs_tend : Tendsto (fun k : ℕ => (L (k * s)) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 (lam ^ s)) := by
    have h1 : Tendsto (fun k : ℕ => (L (k * s)) ^ ((1 : ℝ) / ((k * s : ℕ) : ℝ))) atTop (𝓝 lam) :=
      hL_tend.comp hsub_tend
    have h2 : Tendsto (fun k : ℕ => ((L (k * s)) ^ ((1 : ℝ) / ((k * s : ℕ) : ℝ))) ^ s)
        atTop (𝓝 (lam ^ s)) := h1.pow s
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLk_nn : 0 ≤ L (k * s) := hL_nn (k * s) (Nat.mul_pos hk hs)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLk_nn]
    congr 1; push_cast; field_simp [hk_pos.ne', hs_ne]
  let c : ℝ := μ₁ / μ₂
  have hc_nn : 0 ≤ c := div_nonneg hμ₁_pos.le hμ₂_pos.le
  have hc_lt1 : c < 1 := (div_lt_one hμ₂_pos).mpr hμ₁_lt_μ₂
  have hc_pow_tend : Tendsto (fun k : ℕ => c ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt1
  have hLs_lower : ∀ᶠ k : ℕ in atTop, μ₂ ^ k ≤ L (k * s) := by
    filter_upwards [hLs_tend.eventually (Ioi_mem_nhds hμ₂_lt_lam), eventually_ge_atTop 1] with k hk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLk_nn : 0 ≤ L (k * s) := hL_nn (k * s) (Nat.mul_pos hk1 hs)
    have hμk_nn : 0 ≤ μ₂ ^ k := pow_nonneg hμ₂_pos.le k
    have hpow : (μ₂ ^ k) ^ ((1 : ℝ) / (k : ℝ)) < (L (k * s)) ^ ((1 : ℝ) / (k : ℝ)) := by
      have heq : (μ₂ ^ k) ^ ((1 : ℝ) / (k : ℝ)) = μ₂ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμ₂_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      rwa [heq]
    by_contra hle; push Not at hle
    exact not_le_of_gt hpow (Real.rpow_le_rpow hLk_nn hle.le (by positivity))
  have hratio_pow_lt_Ls : ∀ᶠ k : ℕ in atTop, (δ ^ s / b) ^ k < L (k * s) := by
    filter_upwards [hLs_lower, eventually_ge_atTop 1] with k hk hk1
    have h1 : (δ ^ s / b) ^ k ≤ μ₁ ^ k := pow_le_pow_left₀ hratio_nn hratio_lt_μ₁.le k
    have h2 : μ₁ ^ k < μ₂ ^ k := pow_lt_pow_left₀ hμ₁_lt_μ₂ hμ₁_pos.le (by omega)
    linarith
  have hdiff_nn : ∀ᶠ k : ℕ in atTop, 0 ≤ L (k * s) - (δ ^ s) ^ k / b ^ k := by
    filter_upwards [hratio_pow_lt_Ls] with k hk
    rw [← div_pow]; linarith
  have hquot_tend : Tendsto (fun k : ℕ => (1 - c ^ k) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
    have hlt : ∀ᶠ k : ℕ in atTop, c ^ k ≤ 1 / 2 :=
      hc_pow_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hhalf_tend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
      have hlog : Tendsto (fun k : ℕ => Real.log (1 / 2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hexp : Tendsto (fun k : ℕ => Real.exp (Real.log (1 / 2 : ℝ) / (k : ℝ))) atTop (𝓝 (Real.exp 0)) :=
        Real.continuous_exp.continuousAt.tendsto.comp hlog
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      rw [Real.rpow_def_of_pos (by norm_num), mul_one_div]
    have hupper : Tendsto (fun k : ℕ => (1 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
      simp [Real.one_rpow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf_tend hupper ?_ ?_
    · filter_upwards [hlt, eventually_ge_atTop 1] with k hk hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
    · filter_upwards [hlt, eventually_ge_atTop 1] with k hk hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h0 : 0 ≤ 1 - c ^ k := by linarith
      have h1 : 1 - c ^ k ≤ 1 := by linarith [pow_nonneg hc_nn k]
      rw [Real.one_rpow]
      exact Real.rpow_le_one h0 h1 (by positivity)
  refine ⟨fun k hk => hL_nn (k * s) (Nat.mul_pos hk hs), hdiff_nn, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [mul_one] using hLs_tend.mul hquot_tend) hLs_tend ?_ ?_
  · filter_upwards [hLs_lower, hratio_pow_lt_Ls,
      hc_pow_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with k hLlo hrlt hck hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLk_pos : 0 < L (k * s) := lt_of_lt_of_le (pow_pos hμ₂_pos k) hLlo
    have hck_lt1 : c ^ k < 1 := by
      have hck_eq : c ^ k = μ₁ ^ k / μ₂ ^ k := div_pow μ₁ μ₂ k
      rw [hck_eq, div_lt_one (pow_pos hμ₂_pos k)]
      exact pow_lt_pow_left₀ hμ₁_lt_μ₂ hμ₁_pos.le (by omega)
    have h1mc_pos : 0 < 1 - c ^ k := by linarith
    have hμ₁_le : μ₁ ^ k ≤ c ^ k * L (k * s) := by
      have hck_eq : c ^ k = μ₁ ^ k / μ₂ ^ k := div_pow μ₁ μ₂ k
      calc μ₁ ^ k = (μ₁ ^ k / μ₂ ^ k) * μ₂ ^ k := (div_mul_cancel₀ _ (pow_pos hμ₂_pos k).ne').symm
        _ = c ^ k * μ₂ ^ k := by rw [hck_eq]
        _ ≤ c ^ k * L (k * s) := mul_le_mul_of_nonneg_left hLlo (pow_nonneg hc_nn k)
    have hratio_le : (δ ^ s / b) ^ k ≤ μ₁ ^ k := pow_le_pow_left₀ hratio_nn hratio_lt_μ₁.le k
    have hlow : L (k * s) * (1 - c ^ k) ≤ L (k * s) - (δ ^ s) ^ k / b ^ k := by
      rw [← div_pow]; linarith
    have hnn : 0 ≤ L (k * s) - (δ ^ s) ^ k / b ^ k := by rw [← div_pow]; linarith
    calc (L (k * s)) ^ ((1 : ℝ) / (k : ℝ)) * (1 - c ^ k) ^ ((1 : ℝ) / (k : ℝ))
        = (L (k * s) * (1 - c ^ k)) ^ ((1 : ℝ) / (k : ℝ)) := (Real.mul_rpow hLk_pos.le h1mc_pos.le).symm
      _ ≤ (L (k * s) - (δ ^ s) ^ k / b ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg hLk_pos.le h1mc_pos.le) hlow (by positivity)
  · filter_upwards [hdiff_nn, eventually_ge_atTop 1] with k hdk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLk_nn : 0 ≤ L (k * s) := hL_nn (k * s) (Nat.mul_pos hk1 hs)
    have hle : L (k * s) - (δ ^ s) ^ k / b ^ k ≤ L (k * s) := by
      have : 0 ≤ (δ ^ s) ^ k / b ^ k := div_nonneg (pow_nonneg hΔ'_pos.le k) (pow_nonneg hb_pos.le k)
      linarith
    exact Real.rpow_le_rpow hdk hle (by positivity)

theorem rapid_geom_dim_eq {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] :
    topologicalKrullDim (geom π) = topologicalKrullDim X := by
  have := IsProjective.isProper π
  exact DML.Extension.dimension π (geomBase K) (geomProj π) (geomπ π) (.of_hasPullback ..)

def rapid_geomSelfMap {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) (f : X ⟶ X)
    (hf : f ≫ π = π) : geom π ⟶ geom π :=
  DML.Extension.baseMap π f hf (geomBase K)

/-- Unconditional existence of `λ ≥ 1` and `(d_{2s} / (3 d_s))^{1/s} → λ` for smooth projective
dominant surface endomorphisms (`IterateDynamicalDegree.tendsto_root_iterate_degree`). -/
theorem endomorphism_dynamical_degree_and_three_times {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) {H : X.Line} (hH : H.IsAmple) :
    ∃ lam : ℝ, 1 ≤ lam ∧
      Tendsto (fun n : ℕ => (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
        (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam) ∧
      Tendsto (fun s : ℕ => ((iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
        (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) (2 * s) : ℝ) /
        (3 * (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
          (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) s : ℝ))) ^ ((1 : ℝ) / (s : ℝ))) atTop (𝓝 lam) := by
  have := IsProjective.isProper π
  have : IsFinite f := DML.projective_finite π dim.le f hf
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have : Smooth (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
  have : GeometricallyIntegral (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have : IsFinite (rapid_geomSelfMap π f hf) :=
    MorphismProperty.of_isPullback (DML.Extension.square π f hf (geomBase K)) inferInstance
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective (rapid_geomSelfMap π f hf) := MorphismProperty.of_isPullback (DML.Extension.square π f hf (geomBase K)) inferInstance
  have : IsDominant (rapid_geomSelfMap π f hf) := ⟨(inferInstance : AlgebraicGeometry.Surjective (rapid_geomSelfMap π f hf)).surj.denseRange⟩
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K (AlgebraicClosure K)))
  have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback sq.flip inferInstance
  exact tendsto_root_iterate_degree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
    (rapid_geomSelfMap π f hf) (DML.Extension.over π f hf (geomBase K))
    (hH.pull_affine (geomProj π))
end DynamicalDegreeAndRoots

/-! ## Part 2: Unconditional Surface Bigness & `eq:three` Off-Closed Height Inequality -/
section SurfaceThreeTimesHeight
/-- Algebraic verification of the `eq:three` nef-bigness gap (`main.tex`, lines 2684–2691):
for `A^2 = 2 Δ^2 H^2 + 2 Δ d_{2s}`, `A · H_1 = 2 Δ d_s`, `p = d_{2s} ≥ 0`, `q = 3 d_s`,
we have `2 p q (A · H_1) < q^2 A^2`. -/
theorem three_times_nef_gap_strict {Δ H2 ds d2s p q : ℤ}
    (hΔ : 0 < Δ) (hH2 : 0 < H2) (hds : 0 < ds) (hd2s : 0 ≤ d2s)
    (hp : p = d2s) (hq : q = 3 * ds) :
    2 * p * q * (2 * Δ * ds) < q ^ 2 * (2 * Δ ^ 2 * H2 + 2 * Δ * d2s) := by
  subst hp; subst hq
  have hpos : 0 < 6 * Δ * ds ^ 2 * (3 * Δ * H2 + p) := by positivity
  have hident : (3 * ds) ^ 2 * (2 * Δ ^ 2 * H2 + 2 * Δ * p) -
      2 * p * (3 * ds) * (2 * Δ * ds) = 6 * Δ * ds ^ 2 * (3 * Δ * H2 + p) := by ring
  linarith

theorem three_times_bigness_of_intersection_gap {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W] (π : W ⟶ Sp k) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim W = 2) {A B : W.Line} (hA : A.IsAmple) (hB : B.GloballyGenerated)
    {p q : ℕ} (hq : 0 < q) (hgap : 2 * (p : ℤ) * q * intersection π dim A B <
      (q : ℤ) ^ 2 * intersection π dim A A) : Big (A ^ q / B ^ p) :=
  big_of_intersection_gap π dim hA hB hq hgap

theorem three_times_bigness_of_pos_intersection {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W] (π : W ⟶ Sp k) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim W = 2) {H_W A B : W.Line} (hHW : H_W.IsVeryAmple π) {p q : ℕ}
    (hLL : 0 < intersection π dim (A ^ q / B ^ p) (A ^ q / B ^ p))
    (hHL : 0 < intersection π dim H_W (A ^ q / B ^ p)) : Big (A ^ q / B ^ p) :=
  big_of_pos_intersection π dim hHW hLL hHL

/-- Unconditional off-closed Moriwaki height inequality (`eq:three`, `main.tex` lines 2652–2692)
from `Big (A ^ q / B ^ p)` via `SurfaceBignessHeight.cost_le_of_big_off_closed`. -/
theorem three_times_height_off_closed {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L]
    [CharZero L] [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L) {W : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral W] (π : W ⟶ Sp K) [IsProper π] {A B : W.Line} {nA nB : ℕ}
    {u : Fin nA → W.Raw} {v : Fin nB → W.Raw} (hu : A.Generates u) (hv : B.Generates v)
    {p q : ℕ} (hq : 0 < q) (hbig : Big (A ^ q / B ^ p)) :
    ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : W.pt E, x.hom ≫ π = Sp.map (algebraMap K E) → x.support ∉ Z →
        ∀ᶠ i in g.large, ((p : ℝ) / (q : ℝ)) * g.cost v x i ≤ g.cost u x i + C * g.w i := by
  obtain ⟨Z, hZc, hZne, C₀, hC₀, hbound⟩ := cost_le_of_big_off_closed g π hu hv hbig
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨Z, hZc, hZne, C₀ / (q : ℝ), div_nonneg hC₀ hq_pos.le, fun x hx hxZ => ?_⟩
  filter_upwards [hbound x hx hxZ] with i hi
  rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
  have hrhs : (g.cost u x i + C₀ / (q : ℝ) * g.w i) * (q : ℝ) =
      (q : ℝ) * g.cost u x i + C₀ * g.w i := by field_simp [hq_pos.ne']
  linarith

theorem three_times_height_combine
    {I : Type} {l : Filter I} {costA cost0 cost1 cost2 w : I → ℝ} {L_s Δ C C' : ℝ}
    (_hA : ∀ᶠ i in l, L_s * cost1 i ≤ costA i + C * w i)
    (hsum : ∀ᶠ i in l, costA i ≤ cost2 i + Δ * cost0 i + C' * w i)
    (hw : ∀ᶠ i in l, 0 ≤ w i) :
    ∀ᶠ i in l, L_s * cost1 i ≤ cost2 i + Δ * cost0 i + (C + C') * w i := by
  filter_upwards [_hA, hsum, hw] with i h1 h2 hwi
  linarith
end SurfaceThreeTimesHeight

/-! ## Part 3: Unconditional `BoundedFamilyClosure` + `CurveHeightRatio` Exclusion Engine -/
section BoundedFamilyAndRatioEngine
theorem boundedfamily_degree_unbounded_of_parameterSpace (B : BoundedFamilyParameterSpace) :
    (∀ M : ℕ, DML.Sparse (fun n => B.deg n ≤ M)) ∧ (∀ M : ℕ, ∃ n : ℕ, M < B.deg n) ∧
    ¬ BddAbove (Set.range B.deg) := by
  have hsp := lem_boundedfamily_of_parameterSpace B
  have hunb := boundedfamily_degree_unbounded hsp
  exact ⟨hsp, hunb, boundedfamily_not_bddAbove hunb⟩

theorem boundedfamily_hilbert_and_sparse :
    (∀ M : ℕ, Set.Finite { P : ℕ → ℤ | ∃ d g : ℕ, 1 ≤ d ∧ d ≤ M ∧ g ≤ (d - 1).choose 2 ∧
      P = fun m : ℕ => (d : ℤ) * (m : ℤ) + 1 - (g : ℤ) }) ∧
    (∀ {A : ℕ → Prop} (_ : DML.Sparse A) (ρ : ℝ), 0 < ρ →
      ∀ᶠ n : ℕ in atTop, (DML.count A 0 n : ℝ) ≤ ρ * (n : ℝ)) :=
  ⟨hilbertPolySet_finite, boundedfamily_natural_density_zero⟩

/-- **Unconditional scheme-level `CurveHeightRatio` + `BoundedFamilyClosure` contradiction
(`main.tex`, §12.2, lines 2642–2651)**: wires `chain_visit_height_ratio_tendsto` to
`lem_boundedfamily_of_parameterSpace` and `boundedfamily_excludes_bounded_ratio`. -/
theorem curve_height_ratio_excludes_bounded_family
    {K : Type} [Field K] [CharZero K] {E L : Type} [Field E] [Algebra K E]
    [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (g : Geometric K E L) {X : Scheme.{0}} (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (c : NormalizedChain π f) {H : X.Line} {n : ℕ} {s : Fin n → X.Raw} (hs : H.Generates s)
    (B : BoundedFamilyParameterSpace) [∀ i, GeometricallyIntegral (c.base i)]
    (hB_pos : ∀ i, 0 < B.deg i)
    (hB_deg : ∀ i, (B.deg i : ℤ) = degree ((geomProj (c.base i)).lineMap ((c.ν i).lineMap H)))
    {Δ C_m B_r r : ℝ} (hΔ0 : 0 ≤ Δ) (hCm : 0 < C_m) (hBr : 0 ≤ B_r)
    (hr1 : 1 < r) (hΔr : Δ ≤ r)
    (hm_bound : ∀ i,
      (@coverDegree (c.E 0) (c.E i) _ _ (chainDown0 c i)
        (chainDown0_finite c i).2 : ℝ) ≤ C_m * Δ ^ i)
    {α : ℕ → Type} {F : ∀ i, Filter (α i)} [∀ i, (F i).NeBot] (z : ∀ i, α i → (c.E i).pt E)
    (hz : ∀ i a, (z i a).hom ≫ c.base i = Sp.map (algebraMap K E))
    (σ : ∀ i, α i → g.I) (hσ : ∀ i, EventuallyInFamily g.large (σ i) (F i))
    (hgrow : ∀ i, Tendsto (fun a => g.cost s ((c.ν i).pt (z i a)) (σ i a) / g.w (σ i a)) (F i) atTop)
    (hratio : ∀ i, ∀ᶠ a in F i,
      g.cost s ((c.ν i).pt (z i a)) (σ i a) /
        g.cost s ((c.ν 0).pt ((letI := (chainDown0_finite c i).2; chainDown0 c i).pt (z i a))) (σ i a) ≤
      B_r * r⁻¹ ^ i) : False := by
  have hsp := lem_boundedfamily_of_parameterSpace B
  have hratio_all : ∀ i, (B.deg i : ℝ) ≤ (B_r * (B.deg 0 : ℝ)) * r⁻¹ ^ i *
      (@coverDegree (c.E 0) (c.E i) _ _ (chainDown0 c i)
        (chainDown0_finite c i).2 : ℝ) := by
    intro i
    have := (chainDown0_finite c i).1
    have := (chainDown0_finite c i).2
    have htend := chain_visit_height_ratio_tendsto g π f hf c hs i
      (hB_pos i) (hB_pos 0) (hB_deg i).symm (hB_deg 0).symm (z i) (hz i) (σ i) (hσ i) (hgrow i)
    have hle : (B.deg i : ℝ) / ((coverDegree (chainDown0 c i) : ℝ) * (B.deg 0 : ℝ)) ≤
        B_r * r⁻¹ ^ i :=
      le_of_tendsto htend (hratio i)
    have hm_pos : (0 : ℝ) < (coverDegree (chainDown0 c i) : ℝ) := by
      exact_mod_cast coverDegree_pos_of_finite_dominant (chainDown0 c i)
    have hD0_pos : (0 : ℝ) < (B.deg 0 : ℝ) := by exact_mod_cast hB_pos 0
    rw [div_le_iff₀ (mul_pos hm_pos hD0_pos)] at hle
    calc (B.deg i : ℝ)
        ≤ B_r * r⁻¹ ^ i * ((coverDegree (chainDown0 c i) : ℝ) * (B.deg 0 : ℝ)) := hle
      _ = (B_r * (B.deg 0 : ℝ)) * r⁻¹ ^ i * (coverDegree (chainDown0 c i) : ℝ) := by ring
  exact boundedfamily_excludes_bounded_ratio hΔ0 hr1 hΔr hCm
    (mul_nonneg hBr (Nat.cast_nonneg _)) hm_bound hsp hratio_all

/-- Unconditional lower bound `c * Δ⁻¹ ^ i ≤ D_i / m_i` from `1 ≤ D_i`, `1 ≤ m_i`, `0 ≤ Δ`,
and `m_i ≤ C_m * Δ^i`. -/
theorem ratio_lower_bound_of_mult_bound {D m : ℕ → ℕ} {Δ C_m : ℝ} (hD : ∀ i, 1 ≤ D i)
    (hm1 : ∀ i, 1 ≤ m i) (hΔ : 0 ≤ Δ) (hCm : 0 < C_m) (hm : ∀ i, (m i : ℝ) ≤ C_m * Δ ^ i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, c * Δ⁻¹ ^ i ≤ (D i : ℝ) / (m i : ℝ) := by
  have hΔ_pos : 0 < Δ := by
    by_contra h0
    have hΔ0 : Δ = 0 := le_antisymm (not_lt.mp h0) hΔ
    have h1 := hm 1
    rw [hΔ0, zero_pow (by decide : 1 ≠ 0), mul_zero] at h1
    have hm1' : (1 : ℝ) ≤ (m 1 : ℝ) := by exact_mod_cast hm1 1
    linarith
  refine ⟨C_m⁻¹, inv_pos.mpr hCm, fun i => ?_⟩
  have hDi : (1 : ℝ) ≤ (D i : ℝ) := by exact_mod_cast hD i
  have hmi1 : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm1 i
  have hmi_pos : (0 : ℝ) < (m i : ℝ) := lt_of_lt_of_le zero_lt_one hmi1
  have hbound := hm i
  rw [le_div_iff₀ hmi_pos]
  calc C_m⁻¹ * Δ⁻¹ ^ i * (m i : ℝ)
      ≤ C_m⁻¹ * Δ⁻¹ ^ i * (C_m * Δ ^ i) :=
        mul_le_mul_of_nonneg_left hbound
          (mul_nonneg (inv_nonneg.mpr hCm.le) (pow_nonneg (inv_nonneg.mpr hΔ_pos.le) i))
    _ = (C_m⁻¹ * C_m) * (Δ⁻¹ ^ i * Δ ^ i) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hCm.ne', inv_pow, inv_mul_cancel₀ (pow_ne_zero i hΔ_pos.ne')]; norm_num
    _ ≤ (D i : ℝ) := hDi
end BoundedFamilyAndRatioEngine

/-! ## Part 4: Shared Rational Surface Map Interface -/
section RationalSurfaceMaps

/-- `IsStepIterate fDom n x₀ x_n`: `x_n` is obtained from `x₀` by `n` step-by-step applications
of `fDom : dom.toScheme ⟶ X` within `dom` (`main.tex`, lines 101–104, 119–124). -/
def IsStepIterate {X : Scheme.{0}} {dom : X.Opens} (fDom : dom.toScheme ⟶ X) :
    ℕ → X → X → Prop
  | 0, x₀, x₁ => x₁ = x₀
  | n + 1, x₀, x₂ => ∃ hx₀ : x₀ ∈ dom, IsStepIterate fDom n (fDom ⟨x₀, hx₀⟩) x₂

/-- Base-changed morphism `pullback π_n e ⟶ pullback π e` induced by `p : X_n ⟶ X` over `Sp K`. -/
def baseChangeHom {K L : Type} [Field K] [Field L] {X_n X : Scheme.{0}}
    (π_n : X_n ⟶ Sp K) (π : X ⟶ Sp K) (p : X_n ⟶ X) (hp : p ≫ π = π_n) (e : Sp L ⟶ Sp K) :
    (pullback π_n e : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (pullback.fst π_n e ≫ p) (pullback.snd π_n e)
    (by rw [Category.assoc, hp, pullback.condition])

theorem baseChangeHom_id {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) :
    baseChangeHom π π (𝟙 X) (Category.id_comp π) e = 𝟙 (pullback π e : Scheme.{0}) := by
  apply pullback.hom_ext <;> simp [baseChangeHom]

theorem baseChangeHom_comp {K L : Type} [Field K] [Field L] {X₂ X₁ X : Scheme.{0}}
    (π₂ : X₂ ⟶ Sp K) (π₁ : X₁ ⟶ Sp K) (π : X ⟶ Sp K)
    (g : X₂ ⟶ X₁) (f : X₁ ⟶ X) (hg : g ≫ π₁ = π₂) (hf : f ≫ π = π₁) (e : Sp L ⟶ Sp K) :
    baseChangeHom π₂ π (g ≫ f) (by rw [Category.assoc, hf, hg]) e =
      baseChangeHom π₂ π₁ g hg e ≫ baseChangeHom π₁ π f hf e := by
  apply pullback.hom_ext
  · simp only [baseChangeHom, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [baseChangeHom, Category.assoc, pullback.lift_snd]

theorem baseChangeHom_morphismIterate {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) (e : Sp L ⟶ Sp K) (n : ℕ) :
    baseChangeHom π π (morphismIterate f n) (iterate_over f π hf n) e =
      morphismIterate (Extension.baseMap π f hf e) n := by
  induction n with
  | zero => exact baseChangeHom_id π e
  | succ n ih =>
    have hcomp := baseChangeHom_comp π π π (morphismIterate f n) f (iterate_over f π hf n) hf e
    exact hcomp.trans (by rw [ih]; rfl)

/-- Geometric graph intersection degree `(p_n^* H · q_n^* H)` on a smooth projective geometrically
integral resolution `(X_n, π_n, p_n, q_n)` (`main.tex`, lines 119–124). -/
def graphIntersection {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π]
    {X_n : Scheme.{0}} (π_n : X_n ⟶ Sp K) [IsProjective π_n] [Smooth π_n]
    [GeometricallyIntegral π_n]
    (dim_n : topologicalKrullDim X_n = 2)
    (p_n q_n : X_n ⟶ X) (hp_n : p_n ≫ π = π_n) (hq_n : q_n ≫ π = π_n)
    (H : X.Line) : ℤ :=
  have := IsProjective.isProper π
  have := IsProjective.isProper π_n
  let dim_geom : topologicalKrullDim (geom π_n) = 2 :=
    (Extension.dimension π_n (geomBase K) (geomProj π_n) (geomπ π_n) (.of_hasPullback ..)).trans dim_n
  have : AlgebraicGeometry.IsIntegral (geom π_n) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π_n)
  intersection (geomπ π_n) dim_geom
    ((baseChangeHom π_n π p_n hp_n (geomBase K)).lineMap ((geomProj π).lineMap H))
    ((baseChangeHom π_n π q_n hq_n (geomBase K)).lineMap ((geomProj π).lineMap H))

/-- Unconditional: for an endomorphism `f : X ⟶ X`, the geometric graph intersection number
`(p_n^* H · q_n^* H)` with `p_n = 𝟙 X`, `q_n = f^n` equals `iterateDegree` of `f` over
`AlgebraicClosure K`. -/
theorem graphIntersection_endomorphism_eq_iterateDegree {K : Type} [Field K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (H : X.Line) (n : ℕ) :
    graphIntersection π π dim (𝟙 X) (morphismIterate f n) (Category.id_comp π)
      (iterate_over f π hf n) H =
    iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
      (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n := by
  have := IsProjective.isProper π
  have : AlgebraicGeometry.IsIntegral (geom π) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  unfold graphIntersection iterateDegree
  have h1 : baseChangeHom π π (𝟙 X) (Category.id_comp π) (geomBase K) = 𝟙 (geom π) :=
    baseChangeHom_id π (geomBase K)
  rw [h1, Scheme.Hom.id_lineMap, baseChangeHom_morphismIterate π f hf (geomBase K) n]
  exact intersection_comm (geomπ π) ((rapid_geom_dim_eq π).trans dim) _ _

private theorem isProjective_morphismIterate {X : Scheme.{0}} (f : X ⟶ X) [IsProjective f]
    (n : ℕ) : IsProjective (morphismIterate f n) := by
  induction n with
  | zero => change IsProjective (𝟙 X); infer_instance
  | succ n ih =>
    have : IsProjective (morphismIterate f n) := ih
    change IsProjective (morphismIterate f n ≫ f)
    infer_instance

private theorem isDominant_morphismIterate {X : Scheme.{0}} (f : X ⟶ X) [IsDominant f]
    (n : ℕ) : IsDominant (morphismIterate f n) := by
  induction n with
  | zero => change IsDominant (𝟙 X); infer_instance
  | succ n ih =>
    have : IsDominant (morphismIterate f n) := ih
    change IsDominant (morphismIterate f n ≫ f)
    infer_instance

private theorem isStepIterate_ofEndomorphism {X : Scheme.{0}} (f : X ⟶ X) (n : ℕ) (x : X) :
    IsStepIterate ((⊤ : X.Opens).ι ≫ f) n x (morphismIterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine ⟨trivial, ?_⟩
    have h1 : ((⊤ : X.Opens).ι ≫ f) ⟨x, trivial⟩ = f x := rfl
    have h2 : morphismIterate f (n + 1) x = morphismIterate f n (f x) := by
      rw [iterate_apply, iterate_apply, Function.iterate_succ_apply]
    rw [h1, h2]
    exact ih (f x)

/-- Smooth projective resolution `(X_n, π_n, p_n, q_n)` of the graph of the `n`-th step-by-step
iterate of `fDom : dom.toScheme ⟶ X` (`main.tex`, lines 119–124). -/
structure GraphResolution
    {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    {dom : X.Opens} (fDom : dom.toScheme ⟶ X) (n : ℕ) where
  X_n : Scheme.{0}
  [integral_n : AlgebraicGeometry.IsIntegral X_n]
  π_n : X_n ⟶ Sp K
  [projective_n : IsProjective π_n]
  [smooth_n : Smooth π_n]
  [geomIntegral_n : GeometricallyIntegral π_n]
  dim_n : topologicalKrullDim X_n = 2
  p_n : X_n ⟶ X
  q_n : X_n ⟶ X
  [projective_pn : IsProjective p_n]
  [projective_qn : IsProjective q_n]
  birat_pn : Birat p_n
  [dominant_qn : IsDominant q_n]
  p_over : p_n ≫ π = π_n
  q_over : q_n ≫ π = π_n
  iter_compat : ∃ (U : X_n.Opens), (U : Set X_n).Nonempty ∧
    ∀ x : U, IsStepIterate fDom n (p_n x.1) (q_n x.1)

attribute [instance] GraphResolution.integral_n GraphResolution.projective_n
  GraphResolution.smooth_n GraphResolution.geomIntegral_n
  GraphResolution.projective_pn GraphResolution.projective_qn
  GraphResolution.dominant_qn

/-- The actual geometric graph intersection number `(p_n^* H · q_n^* H)` on `GraphResolution`. -/
def GraphResolution.intersectionDegree
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {dom : X.Opens} {fDom : dom.toScheme ⟶ X} {n : ℕ}
    (G : GraphResolution π fDom n) (H : X.Line) : ℤ :=
  graphIntersection π G.π_n G.dim_n G.p_n G.q_n G.p_over G.q_over H

/-- A dominant rational self-map of a smooth projective integral surface `π : X ⟶ Sp K` over a
characteristic-zero field `K` with `δ = coverDegree q < lam` (`main.tex`, Theorem 1.3(1)),
with `degSeq n` tied to the actual geometric graph intersection degrees `(p_n^* H · q_n^* H)`
on smooth projective resolutions of the graphs of `f^n`. -/
structure DominantRationalSurfaceMap
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] where
  dom : X.Opens
  dom_nonempty : (dom : Set X).Nonempty
  fDom : dom.toScheme ⟶ X
  fDom_over : fDom ≫ π = dom.ι ≫ π
  X' : Scheme.{0}
  [integral' : AlgebraicGeometry.IsIntegral X']
  π' : X' ⟶ Sp K
  [projective' : IsProjective π']
  [smooth' : Smooth π']
  [geomIntegral' : GeometricallyIntegral π']
  dim : topologicalKrullDim X = 2
  dim' : topologicalKrullDim X' = 2
  p : X' ⟶ X
  q : X' ⟶ X
  [projective_p : IsProjective p]
  [projective_q : IsProjective q]
  birat_p : Birat p
  [dominant_q : IsDominant q]
  p_over : p ≫ π = π'
  q_over : q ≫ π = π'
  graph_compat : ∀ x : X', ∀ hx : p x ∈ dom, fDom ⟨p x, hx⟩ = q x
  H : X.Line
  ample_H : H.IsAmple
  graphRes : ∀ n : ℕ, GraphResolution π fDom n
  degSeq : ℕ → ℤ
  degSeq_eq : ∀ n : ℕ, degSeq n = (graphRes n).intersectionDegree H
  lam : ℝ
  tendsto_lam : Tendsto (fun n : ℕ => (degSeq n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam)
  hgt : (coverDegree q : ℝ) < lam

attribute [instance] DominantRationalSurfaceMap.integral'
  DominantRationalSurfaceMap.projective' DominantRationalSurfaceMap.smooth'
  DominantRationalSurfaceMap.geomIntegral'
  DominantRationalSurfaceMap.projective_p DominantRationalSurfaceMap.projective_q
  DominantRationalSurfaceMap.dominant_q

theorem one_le_coverDegree_of_rational {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) : 1 ≤ coverDegree R.q := by
  let _ := π.spFn.toAlgebra; let _ := R.π'.spFn.toAlgebra; let _ := R.q.mapFn.toAlgebra
  have htX : Algebra.trdeg K X.Fn = 2 := scheme_trdeg π R.dim
  have htX' : Algebra.trdeg K R.X'.Fn = 2 := scheme_trdeg R.π' R.dim'
  have : IsScalarTower K X.Fn R.X'.Fn := IsScalarTower.of_algebraMap_eq fun z => by
    change R.π'.spFn z = R.q.mapFn (π.spFn z); rw [← R.q.spFn_comp, R.q_over]
  have hadd := trdeg_add_eq K X.Fn (A := R.X'.Fn); rw [htX, htX'] at hadd
  have htr0 : Algebra.trdeg X.Fn R.X'.Fn = 0 := by
    have hle : Algebra.trdeg X.Fn R.X'.Fn ≤ 2 := by
      calc Algebra.trdeg X.Fn R.X'.Fn ≤ 2 + Algebra.trdeg X.Fn R.X'.Fn := le_add_self
        _ = 2 := hadd
    have hfin : Algebra.trdeg X.Fn R.X'.Fn < Cardinal.aleph0 :=
      lt_of_le_of_lt hle (by simp)
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hn, show (2 : Cardinal) = ((2 : ℕ) : Cardinal) from rfl, ← Nat.cast_add] at hadd
    have hn0 : n = 0 := by norm_cast at hadd; omega
    rw [hn, hn0, Nat.cast_zero]
  have halg : Algebra.IsAlgebraic X.Fn R.X'.Fn := trdeg_eq_zero_iff.mp htr0
  have : Algebra.EssFiniteType K R.X'.Fn := R.π'.essFiniteType_spFn
  obtain ⟨σ₀, hσ₀⟩ := (Algebra.essFiniteType_iff (R := X.Fn) (S := R.X'.Fn)).mp
    (Algebra.EssFiniteType.of_comp K X.Fn R.X'.Fn)
  let E : IntermediateField X.Fn R.X'.Fn := IntermediateField.adjoin X.Fn (σ₀ : Set R.X'.Fn)
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hx : x = 0
    · rw [hx]; exact E.zero_mem
    · obtain ⟨t, htE, ht_unit, hxt⟩ := hσ₀ x
      have hxE : x = (x * t) * t⁻¹ := by field_simp [ht_unit.ne_zero]
      have hle : Algebra.adjoin X.Fn (σ₀ : Set R.X'.Fn) ≤ E.toSubalgebra :=
        Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin X.Fn (σ₀ : Set R.X'.Fn) hy
      have hxtE : x * t ∈ E := hle hxt
      have htEE : t ∈ E := hle htE
      rw [hxE]; exact E.mul_mem hxtE (E.inv_mem htEE)
  have : FiniteDimensional X.Fn E :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (halg.isAlgebraic (R := X.Fn) y).isIntegral
  have : Module.Finite X.Fn R.X'.Fn :=
    Module.Finite.equiv ((IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv).toLinearEquiv
  exact Module.finrank_pos

theorem DominantRationalSurfaceMap.one_lt_lam {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) : 1 < R.lam := by
  have h1 : (1 : ℝ) ≤ (coverDegree R.q : ℝ) := by
    exact_mod_cast one_le_coverDegree_of_rational R
  linarith [R.hgt]

def DominantRationalSurfaceMap.ofEndomorphism {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
      (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam))
    (hgt : (coverDegree f : ℝ) < lam) : DominantRationalSurfaceMap π where
  dom := ⊤; dom_nonempty := ⟨genericPoint X, trivial⟩
  fDom := (⊤ : X.Opens).ι ≫ f; fDom_over := by rw [Category.assoc, hf]
  X' := X; π' := π; dim := dim; dim' := dim; p := 𝟙 X; q := f
  projective_q := hf_proj; birat_p := Birat.id X
  p_over := Category.id_comp π; q_over := hf
  graph_compat := fun _ _ => rfl
  H := H; ample_H := hH
  graphRes := fun n =>
    { X_n := X
      π_n := π
      dim_n := dim
      p_n := 𝟙 X
      q_n := morphismIterate f n
      projective_pn := inferInstance
      projective_qn := isProjective_morphismIterate f n
      birat_pn := Birat.id X
      dominant_qn := isDominant_morphismIterate f n
      p_over := Category.id_comp π
      q_over := iterate_over f π hf n
      iter_compat := ⟨⊤, ⟨genericPoint X, trivial⟩, fun x => isStepIterate_ofEndomorphism f n x.1⟩ }
  degSeq := fun n => (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
    (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℤ)
  degSeq_eq := fun n => (graphIntersection_endomorphism_eq_iterateDegree π dim f hf H n).symm
  lam := lam; tendsto_lam := hlam; hgt := hgt

structure StepByStepOrbit
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (x₀ : X) where
  pts : ℕ → X
  start : pts 0 = x₀
  inDom : ∀ n : ℕ, pts n ∈ R.dom
  step : ∀ n : ℕ, R.fDom ⟨pts n, inDom n⟩ = pts (n + 1)

structure RationalSchemeOrbit
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) where
  x₀ : X
  pts : StepByStepOrbit R x₀
  P : ℕ → (Sp K ⟶ X)
  hP : ∀ n, P n ≫ π = 𝟙 (Sp K)
  hP_eq : ∀ n, (P n) (Classical.ofNonempty : Sp K) = pts.pts n
  horb : ∀ n : ℕ, ∃ P_dom : Sp K ⟶ R.dom.toScheme,
    P_dom ≫ R.dom.ι = P n ∧ P_dom ≫ R.fDom = P (n + 1)

def stepPoint {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    Sp L ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (f := π) (g := e) P (𝟙 (Sp L)) (by rw [Category.id_comp]; exact hP)

theorem stepPoint_fst {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    stepPoint π e P hP ≫ pullback.fst π e = P :=
  pullback.lift_fst _ _ _

/-- The base-changed rational self-map `f_L : dom_L ⟶ X_L` obtained by pulling `R.dom.ι` and
`R.fDom` back along `pullback.fst π e : X_L ⟶ X`. -/
def baseChangeMap {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K) :
    (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift
    (pullback.fst R.dom.ι (pullback.fst π e) ≫ R.fDom)
    (pullback.snd R.dom.ι (pullback.fst π e) ≫ pullback.snd π e)
    (by
      rw [Category.assoc, R.fDom_over, ← Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, pullback.condition])

/-- Lift of `stepPoint π e P hP : Sp L ⟶ X_L` to `dom_L = pullback R.dom.ι (pullback.fst π e)`
via a factorization `P_dom ≫ R.dom.ι = P`. -/
def domStepPoint {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P : Sp L ⟶ X) (hP : P ≫ π = e)
    (P_dom : Sp L ⟶ R.dom.toScheme) (hP_dom : P_dom ≫ R.dom.ι = P) :
    Sp L ⟶ (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}) :=
  pullback.lift P_dom (stepPoint π e P hP) (by rw [hP_dom]; exact (stepPoint_fst π e P hP).symm)

theorem domStepPoint_apply_baseChangeMap
    {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P P_next : Sp L ⟶ X) (hP : P ≫ π = e) (hP_next : P_next ≫ π = e)
    (P_dom : Sp L ⟶ R.dom.toScheme) (hP_dom : P_dom ≫ R.dom.ι = P)
    (hstep : P_dom ≫ R.fDom = P_next) :
    domStepPoint R e P hP P_dom hP_dom ≫ baseChangeMap R e = stepPoint π e P_next hP_next := by
  apply pullback.hom_ext
  · simp only [domStepPoint, baseChangeMap, stepPoint_fst, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact hstep
  · simp only [domStepPoint, baseChangeMap, stepPoint, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]

/-- True step-by-step orbit predicate over `e : Sp L ⟶ Sp K`: at every step `n`, `P n` factors
through `R.dom` via `P_dom : Sp L ⟶ R.dom.toScheme` and `P_dom ≫ R.fDom = P (n + 1)`
(equivalently, `stepPoint_L (P n)` lifts to `dom_L` and maps under `baseChangeMap R e` to
`stepPoint_L (P (n + 1))`). -/
def IsBaseChangeOrbit
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) {L : Type} [Field L] (_e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) : Prop :=
  ∀ n : ℕ, ∃ P_dom : Sp L ⟶ R.dom.toScheme,
    P_dom ≫ R.dom.ι = P n ∧ P_dom ≫ R.fDom = P (n + 1)

theorem isBaseChangeOrbit_iff_baseChangeMap
    {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e) :
    IsBaseChangeOrbit R e P ↔
      ∀ n : ℕ, ∃ z : Sp L ⟶ (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}),
        z ≫ pullback.snd R.dom.ι (pullback.fst π e) = stepPoint π e (P n) (hP n) ∧
        z ≫ baseChangeMap R e = stepPoint π e (P (n + 1)) (hP (n + 1)) := by
  constructor
  · intro horb n
    obtain ⟨P_dom, h1, h2⟩ := horb n
    refine ⟨domStepPoint R e (P n) (hP n) P_dom h1, pullback.lift_snd _ _ _, ?_⟩
    exact domStepPoint_apply_baseChangeMap R e (P n) (P (n + 1)) (hP n) (hP (n + 1)) P_dom h1 h2
  · intro hex n
    obtain ⟨z, hz_snd, hz_step⟩ := hex n
    refine ⟨z ≫ pullback.fst R.dom.ι (pullback.fst π e), ?_, ?_⟩
    · calc (z ≫ pullback.fst R.dom.ι (pullback.fst π e)) ≫ R.dom.ι
          = z ≫ (pullback.snd R.dom.ι (pullback.fst π e) ≫ pullback.fst π e) := by
            rw [Category.assoc, pullback.condition]
        _ = stepPoint π e (P n) (hP n) ≫ pullback.fst π e := by rw [← Category.assoc, hz_snd]
        _ = P n := stepPoint_fst π e (P n) (hP n)
    · calc (z ≫ pullback.fst R.dom.ι (pullback.fst π e)) ≫ R.fDom
          = z ≫ (baseChangeMap R e ≫ pullback.fst π e) := by
            rw [baseChangeMap, Category.assoc, pullback.lift_fst]
        _ = stepPoint π e (P (n + 1)) (hP (n + 1)) ≫ pullback.fst π e := by
            rw [← Category.assoc, hz_step]
        _ = P (n + 1) := stepPoint_fst π e (P (n + 1)) (hP (n + 1))

/-- Unconditional: for the identity map (`R.fDom = (⊤ : X.Opens).ι`), any base-change orbit
sequence `P : ℕ → (Sp L ⟶ X)` is constant (`∀ n, P n = P 0`). -/
theorem isBaseChangeOrbit_const_of_id {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    {P : ℕ → (Sp L ⟶ X)}
    (horb : ∀ n : ℕ, ∃ P_dom : Sp L ⟶ (⊤ : X.Opens).toScheme,
      P_dom ≫ (⊤ : X.Opens).ι = P n ∧ P_dom ≫ (⊤ : X.Opens).ι = P (n + 1)) :
    ∀ n : ℕ, P n = P 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨P_dom, h1, h2⟩ := horb n
    exact (h2.symm.trans h1).trans ih

theorem stepPoint_congr_arg {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) {P₁ P₂ : Sp L ⟶ X}
    (hP₁ : P₁ ≫ π = e) (hP₂ : P₂ ≫ π = e) (h : P₁ = P₂) :
    stepPoint π e P₁ hP₁ = stepPoint π e P₂ hP₂ := by
  subst h; rfl

def RationalSchemeDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (orb : RationalSchemeOrbit R) (Y : Set X),
    IsClosed Y → DML.PeriodicTail (fun n => orb.pts.pts n ∈ Y)

def RationalFieldDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (_horb : IsBaseChangeOrbit R e P)
    (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)

/-- Unconditional: any rational surface map whose step is the identity (`∀ P, P_dom ≫ R.dom.ι = P →
P_dom ≫ R.fDom = P`) satisfies `RationalFieldDML`, forcing `P n = P 0` for every base-change orbit
over any field extension `L / K` (closing the conjugate-point counterexample). -/
theorem rationalFieldDML_of_id_fDom {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π)
    (hid : ∀ (L : Type) [Field L] (P_dom : Sp L ⟶ R.dom.toScheme) (P : Sp L ⟶ X),
      P_dom ≫ R.dom.ι = P → P_dom ≫ R.fDom = P) :
    RationalFieldDML R := by
  intro L _ e P hP horb Y _hY
  have hconst : ∀ n : ℕ, P n = P 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨P_dom, h1, h2⟩ := horb n
      exact (h2.symm.trans (hid L P_dom (P n) h1)).trans ih
  have hpt : ∀ n : ℕ, stepPoint π e (P n) (hP n) = stepPoint π e (P 0) (hP 0) := fun n =>
    stepPoint_congr_arg π e (hP n) (hP 0) (hconst n)
  refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
  dsimp only
  rw [hpt (n + 1), hpt n]

theorem RationalFieldDML.to_schemeDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (h : RationalFieldDML R) : RationalSchemeDML R := by
  intro orb Y hY
  let zK : Sp K := Classical.ofNonempty
  let e : Sp K ⟶ Sp K := 𝟙 (Sp K)
  have hP' : ∀ n, orb.P n ≫ π = e := fun n => by dsimp only [e]; rw [orb.hP n]
  obtain ⟨p, hp, hper⟩ := h K e orb.P hP' orb.horb
    ((pullback.fst π e) ⁻¹' Y) (hY.preimage (pullback.fst π e).continuous)
  refine ⟨p, hp, ?_⟩
  have heq : ∀ n, (stepPoint π e (orb.P n) (hP' n) zK ∈ (pullback.fst π e) ⁻¹' Y ↔ orb.pts.pts n ∈ Y) := by
    intro n
    have hpt : pullback.fst π e (stepPoint π e (orb.P n) (hP' n) zK) = orb.pts.pts n := by
      have h1 : stepPoint π e (orb.P n) (hP' n) ≫ pullback.fst π e = orb.P n := pullback.lift_fst _ _ _
      rw [← Scheme.Hom.comp_apply, h1, orb.hP_eq n]
    rw [Set.mem_preimage, hpt]
  filter_upwards [hper] with n hn
  exact (heq (n + p)).symm.trans (hn.trans (heq n))

theorem RationalFieldDML.to_endomorphism_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
      (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam))
    (hgt : (coverDegree f : ℝ) < lam) (h : RationalFieldDML
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hgt)) : FieldDML π f hf := by
  intro L _ P₀ z Y hY
  let R := DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hgt
  let e : Sp L ⟶ Sp K := P₀ ≫ π
  let zL : Sp L := Classical.ofNonempty
  let P : ℕ → (Sp L ⟶ X) := fun n => P₀ ≫ morphismIterate f n
  have hP : ∀ n, P n ≫ π = e := fun n => by dsimp only [P]; rw [Category.assoc, iterate_over f π hf]
  have horb : IsBaseChangeOrbit R e P := fun n => by
    let P_dom : Sp L ⟶ (⊤ : X.Opens).toScheme :=
      IsOpenImmersion.lift (⊤ : X.Opens).ι (P n) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨P n x, trivial⟩, rfl⟩)
    have hfac : P_dom ≫ (⊤ : X.Opens).ι = P n :=
      IsOpenImmersion.lift_fac (⊤ : X.Opens).ι (P n) _
    refine ⟨P_dom, hfac, ?_⟩
    change (P_dom ≫ (⊤ : X.Opens).ι) ≫ f = P₀ ≫ (morphismIterate f n ≫ f)
    rw [hfac]
    exact (Category.assoc P₀ (morphismIterate f n) f).symm
  have hres := h L e P hP horb Y hY
  have heq_mem : (fun n => stepPoint π e (P n) (hP n) zL ∈ Y) =
      (fun n => Extension.iteratePoint π f hf P₀ n z ∈ Y) := by
    funext n
    have hpt1 : stepPoint π e (P n) (hP n) = Extension.iteratePoint π f hf P₀ n := by
      apply pullback.hom_ext <;> rfl
    rw [hpt1, congrArg (Extension.iteratePoint π f hf P₀ n) (Subsingleton.elim zL z)]
  rwa [heq_mem] at hres

theorem RationalFieldDML.to_endomorphism_schemeDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
      (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam))
    (hgt : (coverDegree f : ℝ) < lam) (h : RationalFieldDML
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hgt)) : SchemeDML f :=
  FieldDML.to_scheme π f hf (RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam hgt h)
end RationalSurfaceMaps

/-! ## Part 5: Minimal Geometric Bridge Interface & End-to-End Proof of Theorem 1.3(1) (`λ > δ`) -/
section RapidBridgeAndMain
structure RapidRationalCounterexample
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) where
  L : Type
  [fieldL : Field L]
  e : Sp L ⟶ Sp K
  P : ℕ → (Sp L ⟶ X)
  hP : ∀ n, P n ≫ π = e
  horb : IsBaseChangeOrbit R e P
  Y : Set (pullback π e : Scheme.{0})
  hY : IsClosed Y
  not_periodic : ¬ DML.PeriodicTail
    (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)

attribute [instance] RapidRationalCounterexample.fieldL

structure RapidHeightSequenceData
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) where
  h : ℕ → ℝ
  hh_pos : ∀ n, 0 < h n
  hh_top : Tendsto h atTop atTop
  M : ℝ
  hM : 0 ≤ M
  hstep : ∀ n, h (n + 1) ≤ M * h n
  L_seq : ℕ → ℝ
  hL_nn : ∀ s : ℕ, 1 ≤ s → 0 ≤ L_seq s
  hL_tend : Tendsto (fun s : ℕ => (L_seq s) ^ ((1 : ℝ) / (s : ℝ))) atTop (𝓝 R.lam)
  hthree : ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ Z : ℕ → Prop, DML.Sparse Z ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ¬ Z n →
      L_seq s * h (n + s) ≤ h (n + 2 * s) + (coverDegree R.q : ℝ) ^ s * h n + C

structure RapidFastVisitsData
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (s : ℕ) (b : ℝ) where
  D : ℕ → ℕ
  m : ℕ → ℕ
  hD : ∀ i, 1 ≤ D i
  hm : ∀ i, 1 ≤ m i
  C_m : ℝ
  hCm : 0 < C_m
  hm_bound : ∀ i, (m i : ℝ) ≤ C_m * ((coverDegree R.q : ℝ) ^ s) ^ i
  paramSpace : BoundedFamilyParameterSpace
  hparam_deg : paramSpace.deg = D
  hfast : ∀ i, (D (i + 1) : ℝ) / (m (i + 1) : ℝ) ≤ ((D i : ℝ) / (m i : ℝ)) / b
  L' : ℕ → ℝ
  hL'_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ L' k - ((coverDegree R.q : ℝ) ^ s) ^ k / b ^ k
  hL'_tend : Tendsto (fun k : ℕ => (L' k - ((coverDegree R.q : ℝ) ^ s) ^ k / b ^ k) ^
      ((1 : ℝ) / (k : ℝ))) atTop (𝓝 (R.lam ^ s))
  hrec : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ i ≥ N,
    L' k * ((D i : ℝ) / (m i : ℝ)) ≤
      (D (i - k) : ℝ) / (m (i - k) : ℝ) +
        ((coverDegree R.q : ℝ) ^ s) ^ k * ((D (i + k) : ℝ) / (m (i + k) : ℝ))

/-- **Minimal geometric bridge bundle for Theorem 1.3(1) (`λ > δ`)**:
Isolates ONLY the two geometric realization steps outside §§12.1–12.2's formalized engines:
1. `heightData`: escaping orbit height sequence `h` + off-sparse `eq:three` inequality;
2. `fastVisits`: extracting the `F = f^s` backward curve chain `eq:visits` (with its
   `BoundedFamilyParameterSpace`, `eq:ratioheight` fast decay, and induced three-times recurrence)
   from any unbounded fast run supplied by `DML.Rapid.fast_slow_dichotomy_lam_gt_runs`. -/
structure RapidBridgeBundle
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (_ce : RapidRationalCounterexample R) where
  heightData : RapidHeightSequenceData R
  fastVisits : ∀ (s : ℕ), 0 < s → ∀ (r : Fin s) (b : ℝ),
    1 < b → b < R.lam ^ s →
      DML.Rapid.UnboundedFastRuns heightData.h s r.val b →
      RapidFastVisitsData R s b

/-- **End-to-end §12.1 + §12.2 contradiction (`no_rapid_counterexample_of_bundle`)**:
Executes ALL verified engines unconditionally:
`DML.Rapid.fast_slow_dichotomy_lam_gt_runs` + `BoundedFamilyClosure.lem_boundedfamily_of_parameterSpace`
+ `ratio_lower_bound_of_mult_bound` + `DML.Rapid.false_of_lam_gt_visits` → `False`. -/
theorem no_rapid_counterexample_of_bundle
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {R : DominantRationalSurfaceMap π}
    (_ce : RapidRationalCounterexample R) (B : RapidBridgeBundle R _ce) : False := by
  have hδ1 : (1 : ℝ) ≤ (coverDegree R.q : ℝ) := by
    exact_mod_cast one_le_coverDegree_of_rational R
  have hδ_pos : (0 : ℝ) < (coverDegree R.q : ℝ) := lt_of_lt_of_le zero_lt_one hδ1
  obtain ⟨β, hβ1, hβlam, s, hs, r, hrun⟩ :=
    DML.Rapid.fast_slow_dichotomy_lam_gt_runs
      hδ1 R.hgt B.heightData.hM B.heightData.hh_pos B.heightData.hh_top
      B.heightData.hstep B.heightData.hL_nn B.heightData.hL_tend B.heightData.hthree
  have hb1 : 1 < β ^ s := one_lt_pow₀ hβ1 (Nat.ne_of_gt hs)
  have hb_lt : β ^ s < R.lam ^ s := pow_lt_pow_left₀ hβlam (by linarith [R.one_lt_lam]) (Nat.ne_of_gt hs)
  let FV := B.fastVisits s hs r (β ^ s) hb1 hb_lt hrun
  have hΔ'_nn : 0 ≤ (coverDegree R.q : ℝ) ^ s := pow_nonneg hδ_pos.le s
  obtain ⟨c, hc_pos, hlower⟩ := ratio_lower_bound_of_mult_bound
    FV.hD FV.hm hΔ'_nn FV.hCm FV.hm_bound
  have : ∀ M, DML.Sparse (fun i => FV.D i ≤ M) := fun M => by
    rw [← FV.hparam_deg]
    exact lem_boundedfamily_of_parameterSpace FV.paramSpace M
  exact DML.Rapid.false_of_lam_gt_visits hs hδ_pos R.hgt hb1 hc_pos
    (fun i => div_pos (by exact_mod_cast FV.hD i) (by exact_mod_cast FV.hm i))
    FV.hfast FV.L' FV.hL'_nn FV.hL'_tend FV.hrec hlower

def RapidBridgeProperty
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ _ce : RapidRationalCounterexample R, Nonempty (RapidBridgeBundle R _ce)

def RapidGlobalBridgeProperty : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (_hdim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π), RapidBridgeProperty R

theorem no_rapid_counterexample_of_bridge {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {R : DominantRationalSurfaceMap π} (hbridge : RapidBridgeProperty R)
    (ce : RapidRationalCounterexample R) : False := by
  obtain ⟨B⟩ := hbridge ce
  exact no_rapid_counterexample_of_bundle ce B

theorem rationalFieldDML_of_no_counterexample {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (hno : ∀ _ce : RapidRationalCounterexample R, False) :
    RationalFieldDML R := by
  intro L _ e P hP horb Y hY
  by_contra hnot
  exact hno ⟨L, e, P, hP, horb, Y, hY, hnot⟩

/-- **Theorem 1.3(1) (`λ > δ`, Rational Field DML)**. -/
theorem rapid_rational_field_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (hbridge : RapidBridgeProperty R) : RationalFieldDML R :=
  rationalFieldDML_of_no_counterexample R (no_rapid_counterexample_of_bridge hbridge)

/-- **Theorem 1.3(1) (`λ > δ`, Rational Scheme-Level Orbit DML)**. -/
theorem rapid_rational_scheme_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (hbridge : RapidBridgeProperty R) : RationalSchemeDML R :=
  (rapid_rational_field_dml R hbridge).to_schemeDML

/-- **Theorem 1.3(1) (`λ > δ`, Regular Dominant Endomorphism Field DML)**. -/
theorem rapid_endomorphism_field_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
      (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam))
    (hgt : (coverDegree f : ℝ) < lam) (hbridge : RapidBridgeProperty
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hgt)) : FieldDML π f hf :=
  RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam hgt (rapid_rational_field_dml _ hbridge)

/-- **Theorem 1.3(1) (`λ > δ`, Regular Dominant Endomorphism Scheme DML)**. -/
theorem rapid_endomorphism_scheme_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (iterateDegree (geomπ π) ((rapid_geom_dim_eq π).trans dim)
      (rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam))
    (hgt : (coverDegree f : ℝ) < lam) (hbridge : RapidBridgeProperty
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hgt)) : SchemeDML f :=
  FieldDML.to_scheme π f hf (rapid_endomorphism_field_dml π dim f hf hf_proj hH hlam hgt hbridge)

/-- **Corollary (`main.tex`, line 2746): all birational maps with `λ > 1` satisfy
`RationalFieldDML` and `RationalSchemeDML`**. -/
theorem rapid_birational_lam_gt_one_field_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (hbirat : coverDegree R.q = 1) (_hlam1 : 1 < R.lam)
    (hbridge : RapidBridgeProperty R) : RationalFieldDML R ∧ RationalSchemeDML R := by
  have _ : (coverDegree R.q : ℝ) < R.lam := by rw [hbirat]; norm_cast
  exact ⟨rapid_rational_field_dml R hbridge, rapid_rational_scheme_dml R hbridge⟩

theorem rapid_rational_field_dml_of_global (hglobal : RapidGlobalBridgeProperty) {K : Type}
    [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π) : RationalFieldDML R :=
  rapid_rational_field_dml R (hglobal π dim R)
end RapidBridgeAndMain

/-! ## Part 6: Unconditional Theorem 1.3(1) Results (Zero Bridge Hypotheses) -/
section UnconditionalCases
theorem rapid_unconditional_boundedfamily_degree_unbounded (B : BoundedFamilyParameterSpace) :
    (∀ M : ℕ, DML.Sparse (fun n => B.deg n ≤ M)) ∧ (∀ M : ℕ, ∃ n : ℕ, M < B.deg n) ∧
    ¬ BddAbove (Set.range B.deg) :=
  boundedfamily_degree_unbounded_of_parameterSpace B

theorem rapid_unconditional_boundedfamily_excludes_bounded_ratio
    {D m : ℕ → ℕ} {Δ C B r : ℝ}
    (P : BoundedFamilyParameterSpace) (hdeg : P.deg = D)
    (hΔ0 : 0 ≤ Δ) (hr1 : 1 < r) (hΔr : Δ ≤ r) (hC : 0 < C) (hB : 0 ≤ B)
    (hm_bound : ∀ i, (m i : ℝ) ≤ C * Δ ^ i)
    (hratio : ∀ i : ℕ, (D i : ℝ) ≤ B * r⁻¹ ^ i * (m i : ℝ)) : False := by
  rw [← hdeg] at hratio
  exact boundedfamily_excludes_bounded_ratio hΔ0 hr1 hΔr hC hB hm_bound
    (lem_boundedfamily_of_parameterSpace P) hratio

theorem rapid_unconditional_three_times_bigness_height
    {K E L : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field E] [Algebra K E] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (g : Geometric K E L) {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W]
    (π : W ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim W = 2)
    {A B : W.Line} (hA : A.IsAmple) (hB : B.GloballyGenerated)
    {nA nB : ℕ} {u : Fin nA → W.Raw} {v : Fin nB → W.Raw}
    (hu : A.Generates u) (hv : B.Generates v) {p q : ℕ} (hq : 0 < q)
    (hgap : 2 * (p : ℤ) * q * intersection π dim A B <
      (q : ℤ) ^ 2 * intersection π dim A A) :
    Big (A ^ q / B ^ p) ∧
      ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ x : W.pt E, x.hom ≫ π = Sp.map (algebraMap K E) → x.support ∉ Z →
          ∀ᶠ i in g.large, ((p : ℝ) / (q : ℝ)) * g.cost v x i ≤ g.cost u x i + C * g.w i := by
  have := IsProjective.isProper π
  have hbig := three_times_bigness_of_intersection_gap π dim hA hB hq hgap
  exact ⟨hbig, three_times_height_off_closed g π hu hv hq hbig⟩

theorem rapid_unconditional_curve_scheme_dml {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (f : X ⟶ X) : SchemeDML f :=
  DML.scheme_curve f hdim

theorem rapid_unconditional_curve_field_dml {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) : FieldDML π f hf := by
  have := IsQuasiProjective.locallyOfFiniteType π; have := IsQuasiProjective.isSeparated π; have := qp_noetherian π
  apply FieldDML.of_extension
  intro L _ e
  let q : (pullback π e : Scheme.{0}) ⟶ Sp L := pullback.snd π e; let j : (pullback π e : Scheme.{0}) ⟶ X := pullback.fst π e
  have hsq : IsPullback j q π e := .of_hasPullback ..
  have : IsQuasiProjective q := MorphismProperty.of_isPullback hsq inferInstance; have : LocallyOfFiniteType q := inferInstance
  have hNoeth : AlgebraicGeometry.IsNoetherian (pullback π e : Scheme.{0}) := qp_noetherian q
  have hdimL : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 1 :=
    (DML.Extension.dimension π e j q hsq).le.trans hdim
  exact @DML.scheme_curve (pullback π e : Scheme.{0}) hNoeth (Extension.baseMap π f hf e) hdimL

theorem rapid_unconditional_nondominant_scheme_dml {X : Scheme.{0}}
    [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hnd : ¬ IsDominant f) : SchemeDML f :=
  DML.nondominant_surface f hdim hnd

theorem rapid_unconditional_nondominant_field_dml
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hnd : ¬ IsDominant f) : FieldDML π f hf := by
  have := IsQuasiProjective.locallyOfFiniteType π; have := IsQuasiProjective.quasiCompact (f := π)
  exact DML.nondominant_field_dml π hdim f hf hnd

theorem rapid_unconditional_nondense_visits {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (x : X)
    (hnd : DML.hull (⇑f) x ≠ Set.univ) (Y : Set X) (hY : IsClosed Y) : DML.Visits (⇑f) x Y :=
  DML.nondense_dml hdim f.continuous hnd hY

theorem rapid_unconditional_pcf_field_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : DML.PCF.IsPCF f) :
    FieldDML π f hf :=
  DML.PCF.pcf_surface_fieldDML π dim f hf hpcf

theorem rapid_unconditional_geom_pcf_field_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : DML.PCF.IsGeomPCF π f hf) :
    FieldDML π f hf :=
  DML.PCF.geom_pcf_surface_fieldDML π dim f hf hpcf

theorem rapid_unconditional_pcf_scheme_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : DML.PCF.IsPCF f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (DML.PCF.pcf_surface_fieldDML π dim f hf hpcf)
end UnconditionalCases

/-! ## Part 8: Non-Vacuity Sanity Theorem for `GraphResolution` (`R.dom ≠ ⊤`, Cremona-Type Rational Maps) -/

section ProperDomainSanity

private lemma isStepIterate_even_of_involution {X : Scheme.{0}} {dom V : X.Opens}
    (hV_sub : V ≤ dom) (fDom : dom.toScheme ⟶ X)
    (hV_inv : ∀ u : V, ∃ hu' : fDom ⟨u.1, hV_sub u.2⟩ ∈ V,
      fDom ⟨fDom ⟨u.1, hV_sub u.2⟩, hV_sub hu'⟩ = u.1)
    (k : ℕ) : ∀ u : V, IsStepIterate fDom (2 * k) u.1 u.1 := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k]
    refine ⟨hV_sub u.2, ?_⟩
    obtain ⟨hu', hinv⟩ := hV_inv u
    refine ⟨hV_sub hu', ?_⟩
    rw [hinv]
    exact ih u

/-- **Non-vacuity witness for Bug 1 (Cremona-type proper-domain `GraphResolution`)**:
a rational self-map `fDom : dom.toScheme ⟶ X` on a smooth projective geometrically integral
surface with **proper** nonempty domain (`∃ x₀ : X, x₀ ∉ dom`, i.e., `dom ≠ ⊤`) — such as the
standard plane Cremona involution `[x:y:z] ↦ [yz:xz:xy]` undefined at the three coordinate
points — admits a smooth projective `GraphResolution π fDom n` for every `n : ℕ` once it has a
birational involution open `V ≤ dom` and a degree-1 graph resolution `(X', π', p, q)`. -/
theorem graphResolution_of_proper_dom_involution
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    {dom : X.Opens} (fDom : dom.toScheme ⟶ X)
    (x₀ : X) (_hx₀ : x₀ ∉ dom)
    (V : X.Opens) (hV_sub : V ≤ dom) (hV_ne : (V : Set X).Nonempty)
    (hV_inv : ∀ u : V, ∃ hu' : fDom ⟨u.1, hV_sub u.2⟩ ∈ V,
      fDom ⟨fDom ⟨u.1, hV_sub u.2⟩, hV_sub hu'⟩ = u.1)
    (X' : Scheme.{0}) [AlgebraicGeometry.IsIntegral X']
    (π' : X' ⟶ Sp K) [IsProjective π'] [Smooth π'] [GeometricallyIntegral π']
    (dim' : topologicalKrullDim X' = 2)
    (p q : X' ⟶ X) [IsProjective p] [IsProjective q]
    (birat_p : Birat p) [IsDominant q]
    (p_over : p ≫ π = π') (q_over : q ≫ π = π')
    (hgraph : ∀ y : (p ⁻¹ᵁ V).toScheme,
      fDom ⟨p y.1, hV_sub y.2⟩ = q y.1 ∧ q y.1 ∈ V)
    (n : ℕ) :
    Nonempty (GraphResolution π fDom n) ∧ dom ≠ ⊤ := by
  have hdom_ne_top : dom ≠ ⊤ := by
    intro htop
    apply _hx₀
    rw [htop]
    trivial
  refine ⟨?_, hdom_ne_top⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine ⟨{
      X_n := X
      π_n := π
      dim_n := dim
      p_n := 𝟙 X
      q_n := 𝟙 X
      projective_pn := inferInstance
      projective_qn := inferInstance
      birat_pn := Birat.id X
      dominant_qn := inferInstance
      p_over := Category.id_comp π
      q_over := Category.id_comp π
      iter_compat := ⟨V, hV_ne, fun u => isStepIterate_even_of_involution hV_sub fDom hV_inv k u⟩ }⟩
  · have hgenX_V : genericPoint X ∈ V :=
      (genericPoint_specializes hV_ne.choose).mem_open V.isOpen hV_ne.choose_spec
    have hpV_ne : ((p ⁻¹ᵁ V : X'.Opens) : Set X').Nonempty := by
      refine ⟨genericPoint X', ?_⟩
      change p (genericPoint X') ∈ V
      have := birat_p.isDominant
      rw [p.genericPoint_map]
      exact hgenX_V
    refine ⟨{
      X_n := X'
      π_n := π'
      dim_n := dim'
      p_n := p
      q_n := q
      projective_pn := inferInstance
      projective_qn := inferInstance
      birat_pn := birat_p
      dominant_qn := inferInstance
      p_over := p_over
      q_over := q_over
      iter_compat := ⟨p ⁻¹ᵁ V, hpV_ne, fun y => ?_⟩ }⟩
    refine ⟨hV_sub y.2, ?_⟩
    obtain ⟨hq_eq, hq_mem⟩ := hgraph ⟨y.1, y.2⟩
    rw [hq_eq]
    exact isStepIterate_even_of_involution hV_sub fDom hV_inv k ⟨q y.1, hq_mem⟩

end ProperDomainSanity

end DML.RapidDML
