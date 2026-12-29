import ValuationTreeSkew
import AttractionGrowth

/-!
# Local Coordinates, Function-Field Extension of `V₁`, and Root Valuation (§8.2)

This module provides the foundational coordinate and valuation constructions on `(space K).Os z`
for §8.2 (`lem:eigen`):

- `exists_stalk_coords`: realizes `u.coords 0, u.coords 1` inside `(space K).Os z` generating
  `maximalIdeal ((space K).Os z)`, with `embeddingDim ((space K).Os z) = 2`.
- `fixedStalk_injective`: injectivity of `fixedStalk g hfix` for a dominant endomorphism.
- `intScaleTop`, `toAddValuation`, `toAddValuation_apply_stalk`, `toAddValuation_trivialOn`:
  canonical extension of any `v ∈ V₁` to `AddValuation (space K).Fn (WithTop ℝ)` trivial on `Kˣ`.
- `mkRootVal`, `ordRoot_eq_m_adic_order`, `mem_pow_maximalIdeal_iff_ordRoot`: the `(1, 1)`-monomial
  root valuation on `(space K).Os z` coincides identically with the `m_z`-adic order.
-/

noncomputable section

namespace DML.ValuationTree

open AlgebraicGeometry CategoryTheory Set IsLocalRing Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.ProjectivePlane DML.Ramification DML.Eigen
open scoped ENat

attribute [local instance] integral

theorem withTop_map_mono {f : ℝ → ℝ} (hf : Monotone f) {a b : WithTop ℝ} (h : a ≤ b) :
    WithTop.map f a ≤ WithTop.map f b := by
  cases a with
  | top =>
    have hb : b = ⊤ := top_le_iff.mp h
    subst hb
    simp [WithTop.map_top]
  | coe x =>
    cases b with
    | top => simp [WithTop.map_top]
    | coe y =>
      rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
      exact hf (WithTop.coe_le_coe.mp h)

private theorem withTop_coe_sub_real (a b : ℝ) :
    (a : WithTop ℝ) - (b : WithTop ℝ) = ((a - b : ℝ) : WithTop ℝ) := rfl

section StalkCoords

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
private theorem poly_eq_C_add_span (P : Eigen.Poly K) :
    ∃ P₀ P₁ : Eigen.Poly K, P = C (constantCoeff P) + X 0 * P₀ + X 1 * P₁ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a₀, a₁, ha_eq⟩ := ha
    obtain ⟨b₀, b₁, hb_eq⟩ := hb
    have hcc : constantCoeff (a + b) = constantCoeff a + constantCoeff b :=
      map_add constantCoeff a b
    refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
    conv_lhs => rw [ha_eq, hb_eq]
    rw [hcc, map_add]
    ring
  | mul_X a i ha =>
    fin_cases i
    · exact ⟨a, 0, by simp; ring⟩
    · exact ⟨0, a, by simp; ring⟩

/-- Evaluate a 2-variable polynomial in `(space K).Os z` via `(base K).spOs z` at `![x₀, x₁]`. -/
private def evalCoords {z : space K}
    (x₀ x₁ : (space K).Os z) : Eigen.Poly K →+* (space K).Os z :=
  MvPolynomial.eval₂Hom ((base K).spOs z) ![x₀, x₁]

omit [IsAlgClosed K] [CharZero K] in
private theorem evalCoords_C {z : space K}
    (x₀ x₁ : (space K).Os z) (c : K) :
    evalCoords x₀ x₁ (C c) = (base K).spOs z c := by
  simp [evalCoords]

omit [IsAlgClosed K] [CharZero K] in
private theorem evalCoords_X0 {z : space K}
    (x₀ x₁ : (space K).Os z) :
    evalCoords x₀ x₁ (X 0) = x₀ := by
  simp [evalCoords]

omit [IsAlgClosed K] [CharZero K] in
private theorem evalCoords_X1 {z : space K}
    (x₀ x₁ : (space K).Os z) :
    evalCoords x₀ x₁ (X 1) = x₁ := by
  simp [evalCoords, Matrix.cons_val_one]

omit [IsAlgClosed K] [CharZero K] in
private theorem toFn_evalCoords {u : Axes K} {z : space K}
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (P : Eigen.Poly K) :
    (space K).toFn z (evalCoords x₀ x₁ P) = aeval u.coords P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [evalCoords_C, aeval_C, (base K).toFn_spOs z c]
    rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    fin_cases i
    · change (space K).toFn z (evalCoords x₀ x₁ (a * X 0)) = aeval u.coords (a * X 0)
      rw [map_mul, map_mul, map_mul, evalCoords_X0, aeval_X, ha, hx₀]
    · change (space K).toFn z (evalCoords x₀ x₁ (a * X 1)) = aeval u.coords (a * X 1)
      rw [map_mul, map_mul, map_mul, evalCoords_X1, aeval_X, ha, hx₁]

/-- Given centered axes `u` at a closed point `z : space K`, choose local coordinates
`x₀, x₁ : (space K).Os z` mapping to `u.coords 0, u.coords 1`, generating
`maximalIdeal ((space K).Os z)`, with `embeddingDim ((space K).Os z) = 2`. -/
theorem exists_stalk_coords {u : Axes K} {z : space K} (hu : u.Centered z) (hcl : IsClosed {z}) :
    ∃ x₀ x₁ : (space K).Os z,
      (space K).toFn z x₀ = u.coords 0 ∧
      (space K).toFn z x₁ = u.coords 1 ∧
      maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)) ∧
      embeddingDim ((space K).Os z) = 2 := by
  have _ := (base K).isRegularLocalRing z
  have _ := (base K).isDomain_os z
  have he : embeddingDim ((space K).Os z) = 2 := by
    have e := (base K).rdim_eq z
    rw [(rank_two (base K) (surface K)).rdim, height_zero_of_closed hcl,
      zero_add, Scheme.coheight_of_regular] at e
    exact Nat.cast_injective (R := ℕ∞) e.symm
  obtain ⟨x, hx_fn, hx_mem⟩ := Axes.stalk_coordinates hu
  have haeval : ∀ P : Eigen.Poly K, (space K).toFn z (evalCoords (x 0) (x 1) P) = aeval u.coords P :=
    toFn_evalCoords (hx_fn 0) (hx_fn 1)
  refine ⟨x 0, x 1, hx_fn 0, hx_fn 1, ?_, he⟩
  apply le_antisymm
  · intro r hr
    obtain ⟨P, Q, hQ, he_r, hr_unit⟩ := Axes.stalk_fraction hu hcl r
    obtain ⟨σ, _, hσ_c⟩ := exists_stalk_coefficient_retraction (base K) z hcl
    have hσ_m : ∀ y ∈ maximalIdeal ((space K).Os z), σ y = 0 := by
      intro y hy
      by_contra hne
      exact (mem_nonunits_iff.mp hy)
        ((isUnit_map_iff σ y).mp (IsUnit.mk0 (σ y) hne))
    have hσ_eval : ∀ R : Eigen.Poly K, σ (evalCoords (x 0) (x 1) R) = constantCoeff R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => rw [evalCoords_C, constantCoeff_C, hσ_c c]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        fin_cases i
        · change σ (evalCoords (x 0) (x 1) (a * X 0)) = constantCoeff (a * X 0)
          simp only [map_mul, evalCoords_X0, constantCoeff_X, mul_zero,
            hσ_m (x 0) (hx_mem 0)]
        · change σ (evalCoords (x 0) (x 1) (a * X 1)) = constantCoeff (a * X 1)
          simp only [map_mul, evalCoords_X1, constantCoeff_X, mul_zero,
            hσ_m (x 1) (hx_mem 1)]
    have hQ_mem : evalCoords (x 0) (x 1) Q ∉ maximalIdeal ((space K).Os z) := by
      intro hm_Q
      have h0 : constantCoeff Q = 0 := by
        rw [← hσ_eval Q, hσ_m _ hm_Q]
      exact hQ h0
    have hunitQ : IsUnit (evalCoords (x 0) (x 1) Q) := by
      by_contra hnu
      exact hQ_mem ((mem_maximalIdeal _).mpr hnu)
    obtain ⟨v, hv⟩ := hunitQ
    have hP0 : constantCoeff P = 0 := by
      by_contra hne
      exact (mem_nonunits_iff.mp hr) (hr_unit.mpr hne)
    obtain ⟨P₀, P₁, hP_eq⟩ := poly_eq_C_add_span P
    rw [hP0, map_zero, zero_add] at hP_eq
    have hmul : r * (v : (space K).Os z) = evalCoords (x 0) (x 1) P := by
      apply (space K).toFn_injective z
      rw [map_mul, he_r, haeval P]
      have hv_fn : (space K).toFn z (v : (space K).Os z) = aeval u.coords Q := by
        calc (space K).toFn z (v : (space K).Os z)
            = (space K).toFn z (evalCoords (x 0) (x 1) Q) := congrArg _ hv
          _ = aeval u.coords Q := haeval Q
      have hq0 : aeval u.coords Q ≠ 0 := by
        intro h0
        have h1 : (space K).toFn z (v : (space K).Os z) = 0 := by rw [hv_fn, h0]
        exact v.ne_zero ((space K).toFn_injective z (by rw [h1, map_zero]))
      rw [hv_fn, div_mul_cancel₀ _ hq0]
    rw [hP_eq, map_add, map_mul, map_mul, evalCoords_X0, evalCoords_X1] at hmul
    rw [Ideal.mem_span_pair]
    refine ⟨evalCoords (x 0) (x 1) P₀ * (↑v⁻¹ : (space K).Os z),
      evalCoords (x 0) (x 1) P₁ * (↑v⁻¹ : (space K).Os z), ?_⟩
    calc evalCoords (x 0) (x 1) P₀ * (↑v⁻¹ : (space K).Os z) * x 0 +
          evalCoords (x 0) (x 1) P₁ * (↑v⁻¹ : (space K).Os z) * x 1
        = (x 0 * evalCoords (x 0) (x 1) P₀ + x 1 * evalCoords (x 0) (x 1) P₁) *
            (↑v⁻¹ : (space K).Os z) := by ring
      _ = r * (v : (space K).Os z) * (↑v⁻¹ : (space K).Os z) := by rw [hmul]
      _ = r := by rw [mul_assoc, Units.mul_inv, mul_one]
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact hx_mem 0
    · exact hx_mem 1

omit [IsAlgClosed K] [CharZero K] in
/-- Injectivity of `fixedStalk g hfix` for a dominant endomorphism of `space K`. -/
theorem fixedStalk_injective {g : space K ⟶ space K} [IsDominant g] {z : space K} (hfix : g z = z) :
    Function.Injective (fixedStalk g hfix) := by
  intro a b hab
  apply (space K).toFn_injective z
  have h1 : g.mapFn ((space K).toFn z a) = g.mapFn ((space K).toFn z b) := by
    rw [← fixedStalk_toFn g hfix a, ← fixedStalk_toFn g hfix b, hab]
  exact RingHom.injective g.mapFn h1

/-- The `WithTop.map` additive homomorphism `t ↦ WithTop.map (s * ·) (WithTop.map Int.cast t)`. -/
def intScaleTop (s : ℝ) (_hs : 0 < s) : WithTop ℤ →+ WithTop ℝ where
  toFun t := WithTop.map (s * ·) (WithTop.map (Int.cast : ℤ → ℝ) t)
  map_zero' := by simp
  map_add' a b := by
    cases a with
    | top => simp
    | coe x =>
      cases b with
      | top => simp
      | coe y =>
        rw [← WithTop.coe_add]
        change WithTop.map (s * ·) (WithTop.map (Int.cast : ℤ → ℝ) ((x + y : ℤ) : WithTop ℤ)) =
          WithTop.map (s * ·) (WithTop.map (Int.cast : ℤ → ℝ) (x : WithTop ℤ)) +
          WithTop.map (s * ·) (WithTop.map (Int.cast : ℤ → ℝ) (y : WithTop ℤ))
        rw [WithTop.map_coe, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe,
          WithTop.map_coe, WithTop.map_coe, ← WithTop.coe_add, WithTop.coe_inj,
          Int.cast_add, mul_add]

theorem intScaleTop_strictMono {s : ℝ} (hs : 0 < s) : StrictMono (intScaleTop s hs) := by
  intro a b hab
  cases a with
  | top => exact absurd hab (by simp)
  | coe x =>
    cases b with
    | top =>
      change WithTop.map (s * ·) (WithTop.map (Int.cast : ℤ → ℝ) (x : WithTop ℤ)) < ⊤
      rw [WithTop.map_coe, WithTop.map_coe]
      exact WithTop.coe_lt_top _
    | coe y =>
      change WithTop.map (s * ·) (WithTop.map (Int.cast : ℤ → ℝ) (x : WithTop ℤ)) <
        WithTop.map (s * ·) (WithTop.map (Int.cast : ℤ → ℝ) (y : WithTop ℤ))
      rw [WithTop.map_coe, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe, WithTop.coe_lt_coe]
      have hxy : (x : ℝ) < (y : ℝ) := by exact_mod_cast WithTop.coe_lt_coe.mp hab
      exact mul_lt_mul_of_pos_left hxy hs

theorem intScaleTop_nsmul (s : ℝ) (hs : 0 < s) (d : ℕ) (t : WithTop ℤ) :
    intScaleTop s hs (d • t) = d • intScaleTop s hs t := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [succ_nsmul, succ_nsmul, map_add, ih]

private noncomputable def evalFrac {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (a : (space K).Os z) (b : nonZeroDivisors ((space K).Os z)) : WithTop ℝ :=
  WithTop.map (· - (v.1 b.1).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2
    (mem_nonZeroDivisors_iff_ne_zero.mp b.2))) (v.1 a)

omit [IsAlgClosed K] [CharZero K] in
private theorem evalFrac_well {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (a a' : (space K).Os z) (b b' : nonZeroDivisors ((space K).Os z))
    (heq : (space K).toFn z a / (space K).toFn z b.1 = (space K).toFn z a' / (space K).toFn z b'.1) :
    evalFrac v a b = evalFrac v a' b' := by
  have hb0 : (space K).toFn z b.1 ≠ 0 :=
    (map_ne_zero_iff _ ((space K).toFn_injective z)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  have hb'0 : (space K).toFn z b'.1 ≠ 0 :=
    (map_ne_zero_iff _ ((space K).toFn_injective z)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b'.2)
  have hcross : (space K).toFn z (a * b'.1) = (space K).toFn z (a' * b.1) := by
    rw [map_mul, map_mul]
    have h2 := congrArg (· * ((space K).toFn z b.1 * (space K).toFn z b'.1)) heq
    field_simp [hb0, hb'0] at h2
    rw [mul_comm ((space K).toFn z b.1)] at h2
    exact h2
  have hcross_stalk : a * b'.1 = a' * b.1 := (space K).toFn_injective z hcross
  have hmul_eq : v.1 a + v.1 b'.1 = v.1 a' + v.1 b.1 := by
    rw [← v.1.map_mul, ← v.1.map_mul, hcross_stalk]
  unfold evalFrac
  set vb : ℝ := (v.1 b.1).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2 (mem_nonZeroDivisors_iff_ne_zero.mp b.2))
  set vb' : ℝ := (v.1 b'.1).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2 (mem_nonZeroDivisors_iff_ne_zero.mp b'.2))
  have hvb : v.1 b.1 = (vb : WithTop ℝ) := (WithTop.coe_untop _ _).symm
  have hvb' : v.1 b'.1 = (vb' : WithTop ℝ) := (WithTop.coe_untop _ _).symm
  rw [hvb, hvb'] at hmul_eq
  cases ha : v.1 a with
  | top =>
    cases ha' : v.1 a' with
    | top => simp
    | coe ra' =>
      rw [ha, ha', top_add, ← WithTop.coe_add] at hmul_eq
      exact absurd hmul_eq WithTop.top_ne_coe
  | coe ra =>
    cases ha' : v.1 a' with
    | top =>
      rw [ha, ha', top_add, ← WithTop.coe_add] at hmul_eq
      exact absurd hmul_eq.symm WithTop.top_ne_coe
    | coe ra' =>
      rw [ha, ha', ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at hmul_eq
      simp only [WithTop.map_coe, WithTop.coe_inj]
      linarith

omit [IsAlgClosed K] [CharZero K] in
private theorem untop_mul_proper {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (b₁ b₂ : nonZeroDivisors ((space K).Os z))
    (vb₁ vb₂ : ℝ) (hvb₁ : v.1 b₁.1 = (vb₁ : WithTop ℝ)) (hvb₂ : v.1 b₂.1 = (vb₂ : WithTop ℝ)) :
    (v.1 (b₁.1 * b₂.1)).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2
      (mem_nonZeroDivisors_iff_ne_zero.mp (Submonoid.mul_mem _ b₁.2 b₂.2))) = vb₁ + vb₂ := by
  have hmul : v.1 (b₁.1 * b₂.1) = ((vb₁ + vb₂ : ℝ) : WithTop ℝ) := by
    rw [v.1.map_mul, hvb₁, hvb₂, ← WithTop.coe_add]
  have haux : ∀ (x : WithTop ℝ) (hx : x ≠ ⊤), x = ((vb₁ + vb₂ : ℝ) : WithTop ℝ) →
      x.untop hx = vb₁ + vb₂ := by
    rintro _ _ rfl
    exact WithTop.untop_coe _
  exact haux _ _ hmul

omit [IsAlgClosed K] [CharZero K] in
private theorem evalFrac_div {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (a : (space K).Os z) (b : nonZeroDivisors ((space K).Os z)) :
    evalFrac v
      (IsFractionRing.div_surjective (A := (space K).Os z) ((space K).toFn z a / (space K).toFn z b.1)).choose
      ⟨(IsFractionRing.div_surjective (A := (space K).Os z) ((space K).toFn z a / (space K).toFn z b.1)).choose_spec.choose,
        (IsFractionRing.div_surjective (A := (space K).Os z) ((space K).toFn z a / (space K).toFn z b.1)).choose_spec.choose_spec.1⟩ =
      evalFrac v a b := by
  have hq := (IsFractionRing.div_surjective (A := (space K).Os z)
    ((space K).toFn z a / (space K).toFn z b.1)).choose_spec.choose_spec.2
  have hq' : (space K).toFn z
      (IsFractionRing.div_surjective (A := (space K).Os z) ((space K).toFn z a / (space K).toFn z b.1)).choose /
      (space K).toFn z
      (IsFractionRing.div_surjective (A := (space K).Os z) ((space K).toFn z a / (space K).toFn z b.1)).choose_spec.choose =
      (space K).toFn z a / (space K).toFn z b.1 := by
    simpa only [(space K).algebraMap_fn] using hq
  exact evalFrac_well v _ a _ b hq'

private noncomputable def toAddValuationFn {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁) (r : (space K).Fn) : WithTop ℝ :=
  evalFrac v
    (IsFractionRing.div_surjective (A := (space K).Os z) r).choose
    ⟨(IsFractionRing.div_surjective (A := (space K).Os z) r).choose_spec.choose,
      (IsFractionRing.div_surjective (A := (space K).Os z) r).choose_spec.choose_spec.1⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem toAddValuationFn_div {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (a : (space K).Os z) (b : nonZeroDivisors ((space K).Os z)) :
    toAddValuationFn v ((space K).toFn z a / (space K).toFn z b.1) = evalFrac v a b :=
  evalFrac_div v a b

/-- Canonical extension of a proper centered valuation `v ∈ V₁` on `(space K).Os z` to the
function field `(space K).Fn`. -/
def toAddValuation {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁) :
    AddValuation (space K).Fn (WithTop ℝ) :=
  have heval_add : ∀ r₁ r₂ : (space K).Fn,
      min (toAddValuationFn v r₁) (toAddValuationFn v r₂) ≤ toAddValuationFn v (r₁ + r₂) := by
    intro r₁ r₂
    obtain ⟨a₁, b₁, hb₁, he₁⟩ := IsFractionRing.div_surjective (A := (space K).Os z) r₁
    obtain ⟨a₂, b₂, hb₂, he₂⟩ := IsFractionRing.div_surjective (A := (space K).Os z) r₂
    rw [(space K).algebraMap_fn] at he₁ he₂
    let B₁ : nonZeroDivisors ((space K).Os z) := ⟨b₁, hb₁⟩
    let B₂ : nonZeroDivisors ((space K).Os z) := ⟨b₂, hb₂⟩
    let B₁₂ : nonZeroDivisors ((space K).Os z) := ⟨b₁ * b₂, Submonoid.mul_mem _ hb₁ hb₂⟩
    have hsum : r₁ + r₂ = (space K).toFn z (a₁ * b₂ + a₂ * b₁) / (space K).toFn z B₁₂.1 := by
      rw [← he₁, ← he₂, map_mul, map_add, map_mul, map_mul]
      have hb₁0 : (space K).toFn z b₁ ≠ 0 :=
        (map_ne_zero_iff _ ((space K).toFn_injective z)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb₁)
      have hb₂0 : (space K).toFn z b₂ ≠ 0 :=
        (map_ne_zero_iff _ ((space K).toFn_injective z)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb₂)
      field_simp [hb₁0, hb₂0]
    have hf : ∀ x : (space K).Os z,
        algebraMap ((space K).Os z) (space K).Fn x = (space K).toFn z x :=
      fun x => congrArg (fun φ : (space K).Os z →+* (space K).Fn => φ x) ((space K).algebraMap_fn z)
    have hq1 : (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₁).choose /
        (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₁).choose_spec.choose = r₁ :=
      (congrArg₂ (· / ·) (hf _) (hf _)).trans
        (IsFractionRing.div_surjective (A := (space K).Os z) r₁).choose_spec.choose_spec.2
    have hq2 : (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₂).choose /
        (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₂).choose_spec.choose = r₂ :=
      (congrArg₂ (· / ·) (hf _) (hf _)).trans
        (IsFractionRing.div_surjective (A := (space K).Os z) r₂).choose_spec.choose_spec.2
    have hL1 : toAddValuationFn v r₁ = evalFrac v a₁ B₁ :=
      evalFrac_well v _ a₁ _ B₁ (hq1.trans he₁.symm)
    have hL2 : toAddValuationFn v r₂ = evalFrac v a₂ B₂ :=
      evalFrac_well v _ a₂ _ B₂ (hq2.trans he₂.symm)
    rw [hL1, hL2]
    unfold toAddValuationFn
    rw [hsum, evalFrac_div]
    unfold evalFrac
    set vb₁ := (v.1 b₁).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2 (mem_nonZeroDivisors_iff_ne_zero.mp hb₁))
    set vb₂ := (v.1 b₂).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2 (mem_nonZeroDivisors_iff_ne_zero.mp hb₂))
    have hvb₁ : v.1 b₁ = (vb₁ : WithTop ℝ) := (WithTop.coe_untop _ _).symm
    have hvb₂ : v.1 b₂ = (vb₂ : WithTop ℝ) := (WithTop.coe_untop _ _).symm
    rw [untop_mul_proper v B₁ B₂ vb₁ vb₂ hvb₁ hvb₂]
    cases h1 : v.1 a₁ with
    | top =>
      cases h2 : v.1 a₂ with
      | top =>
        have htop : WithTop.map (fun x : ℝ => x - (vb₁ + vb₂)) (v.1 (a₁ * b₂ + a₂ * b₁)) = ⊤ := by
          have hge : (⊤ : WithTop ℝ) ≤ v.1 (a₁ * b₂ + a₂ * b₁) := by
            have hm := v.1.map_add (a₁ * b₂) (a₂ * b₁)
            rw [v.1.map_mul, v.1.map_mul, h1, h2, top_add] at hm
            exact hm
          exact top_unique (withTop_map_mono (f := fun t : ℝ => t - (vb₁ + vb₂))
            (fun _ _ h => by linarith) hge)
        rw [htop]; exact le_top
      | coe ra₂ =>
        simp only [WithTop.map_top, min_top_left]
        have hge : ((ra₂ + vb₁ : ℝ) : WithTop ℝ) ≤ v.1 (a₁ * b₂ + a₂ * b₁) := by
          have hm := v.1.map_add (a₁ * b₂) (a₂ * b₁)
          rw [v.1.map_mul, v.1.map_mul, h1, top_add, h2, hvb₁, ← WithTop.coe_add] at hm
          exact hm.trans (by rw [add_comm])
        have hmono := withTop_map_mono (f := fun t : ℝ => t - (vb₁ + vb₂))
          (fun _ _ h => by linarith) hge
        have h1' : ((ra₂ - vb₂ : ℝ) : WithTop ℝ) = ((ra₂ + vb₁ - (vb₁ + vb₂) : ℝ) : WithTop ℝ) := by
          congr 1; ring
        exact h1'.le.trans (by simpa only [WithTop.map_coe] using hmono)
    | coe ra₁ =>
      cases h2 : v.1 a₂ with
      | top =>
        simp only [WithTop.map_top, min_top_right]
        have hge : ((ra₁ + vb₂ : ℝ) : WithTop ℝ) ≤ v.1 (a₁ * b₂ + a₂ * b₁) := by
          have hm := v.1.map_add (a₁ * b₂) (a₂ * b₁)
          rw [v.1.map_mul, v.1.map_mul, h1, h2, top_add, hvb₂, ← WithTop.coe_add] at hm
          exact hm
        have hmono := withTop_map_mono (f := fun t : ℝ => t - (vb₁ + vb₂))
          (fun _ _ h => by linarith) hge
        have h1' : ((ra₁ - vb₁ : ℝ) : WithTop ℝ) = ((ra₁ + vb₂ - (vb₁ + vb₂) : ℝ) : WithTop ℝ) := by
          congr 1; ring
        exact h1'.le.trans (by simpa only [WithTop.map_coe] using hmono)
      | coe ra₂ =>
        have hmin_le : min ((ra₁ - vb₁ : ℝ) : WithTop ℝ) ((ra₂ - vb₂ : ℝ) : WithTop ℝ) +
            ((vb₁ + vb₂ : ℝ) : WithTop ℝ) ≤ v.1 (a₁ * b₂ + a₂ * b₁) := by
          refine (le_min ?_ ?_).trans (v.1.map_add (a₁ * b₂) (a₂ * b₁))
          · rw [v.1.map_mul, h1, hvb₂, ← WithTop.coe_add]
            exact WithTop.coe_le_coe.mpr (by
              have hle1 : min (ra₁ - vb₁) (ra₂ - vb₂) ≤ ra₁ - vb₁ := min_le_left _ _
              linarith)
          · rw [v.1.map_mul, h2, hvb₁, ← WithTop.coe_add]
            exact WithTop.coe_le_coe.mpr (by
              have hle2 : min (ra₁ - vb₁) (ra₂ - vb₂) ≤ ra₂ - vb₂ := min_le_right _ _
              linarith)
        have hmin_eq : min ((ra₁ - vb₁ : ℝ) : WithTop ℝ) ((ra₂ - vb₂ : ℝ) : WithTop ℝ) +
            ((vb₁ + vb₂ : ℝ) : WithTop ℝ) =
            ((min (ra₁ - vb₁) (ra₂ - vb₂) + (vb₁ + vb₂) : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_min, ← WithTop.coe_add]
        rw [hmin_eq] at hmin_le
        have hmono := withTop_map_mono (f := fun t : ℝ => t - (vb₁ + vb₂))
          (fun _ _ h => by linarith) hmin_le
        have h1' : ((min (ra₁ - vb₁) (ra₂ - vb₂) : ℝ) : WithTop ℝ) =
            ((min (ra₁ - vb₁) (ra₂ - vb₂) + (vb₁ + vb₂) - (vb₁ + vb₂) : ℝ) : WithTop ℝ) := by
          congr 1; ring
        exact h1'.le.trans (by simpa only [WithTop.map_coe] using hmono)
  have heval_mul : ∀ r₁ r₂ : (space K).Fn,
      toAddValuationFn v (r₁ * r₂) = toAddValuationFn v r₁ + toAddValuationFn v r₂ := by
    intro r₁ r₂
    obtain ⟨a₁, b₁, hb₁, he₁⟩ := IsFractionRing.div_surjective (A := (space K).Os z) r₁
    obtain ⟨a₂, b₂, hb₂, he₂⟩ := IsFractionRing.div_surjective (A := (space K).Os z) r₂
    rw [(space K).algebraMap_fn] at he₁ he₂
    let B₁ : nonZeroDivisors ((space K).Os z) := ⟨b₁, hb₁⟩
    let B₂ : nonZeroDivisors ((space K).Os z) := ⟨b₂, hb₂⟩
    let B₁₂ : nonZeroDivisors ((space K).Os z) := ⟨b₁ * b₂, Submonoid.mul_mem _ hb₁ hb₂⟩
    have hprod : r₁ * r₂ = (space K).toFn z (a₁ * a₂) / (space K).toFn z B₁₂.1 := by
      rw [← he₁, ← he₂, map_mul, map_mul, div_mul_div_comm]
    have hf : ∀ x : (space K).Os z,
        algebraMap ((space K).Os z) (space K).Fn x = (space K).toFn z x :=
      fun x => congrArg (fun φ : (space K).Os z →+* (space K).Fn => φ x) ((space K).algebraMap_fn z)
    have hq1 : (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₁).choose /
        (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₁).choose_spec.choose = r₁ :=
      (congrArg₂ (· / ·) (hf _) (hf _)).trans
        (IsFractionRing.div_surjective (A := (space K).Os z) r₁).choose_spec.choose_spec.2
    have hq2 : (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₂).choose /
        (space K).toFn z
        (IsFractionRing.div_surjective (A := (space K).Os z) r₂).choose_spec.choose = r₂ :=
      (congrArg₂ (· / ·) (hf _) (hf _)).trans
        (IsFractionRing.div_surjective (A := (space K).Os z) r₂).choose_spec.choose_spec.2
    have hL1 : toAddValuationFn v r₁ = evalFrac v a₁ B₁ :=
      evalFrac_well v _ a₁ _ B₁ (hq1.trans he₁.symm)
    have hL2 : toAddValuationFn v r₂ = evalFrac v a₂ B₂ :=
      evalFrac_well v _ a₂ _ B₂ (hq2.trans he₂.symm)
    rw [hL1, hL2]
    unfold toAddValuationFn
    rw [hprod, evalFrac_div]
    unfold evalFrac
    set vb₁ := (v.1 b₁).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2 (mem_nonZeroDivisors_iff_ne_zero.mp hb₁))
    set vb₂ := (v.1 b₂).untop (mem_maximalIdeal_sq_val_ne_top v.1 v.2 (mem_nonZeroDivisors_iff_ne_zero.mp hb₂))
    have hvb₁ : v.1 b₁ = (vb₁ : WithTop ℝ) := (WithTop.coe_untop _ _).symm
    have hvb₂ : v.1 b₂ = (vb₂ : WithTop ℝ) := (WithTop.coe_untop _ _).symm
    rw [untop_mul_proper v B₁ B₂ vb₁ vb₂ hvb₁ hvb₂, v.1.map_mul]
    cases h1 : v.1 a₁ with
    | top =>
      cases h2 : v.1 a₂ with
      | top => simp only [WithTop.map_top, top_add]
      | coe ra₂ => simp only [WithTop.map_top, WithTop.map_coe, top_add]
    | coe ra₁ =>
      cases h2 : v.1 a₂ with
      | top => simp only [WithTop.map_top, WithTop.map_coe, add_top]
      | coe ra₂ =>
        simp only [WithTop.map_coe, ← WithTop.coe_add, WithTop.coe_inj]
        ring
  { toFun := toAddValuationFn v
    map_zero' := by
      have h0 : (0 : (space K).Fn) = (space K).toFn z 0 /
          (space K).toFn z (⟨1, Submonoid.one_mem _⟩ : nonZeroDivisors ((space K).Os z)).1 := by
        simp
      change toAddValuationFn v 0 = ⊤
      rw [h0, toAddValuationFn_div]
      unfold evalFrac
      have h0v : v.1 (0 : (space K).Os z) = ⊤ := v.1.map_zero
      change WithTop.map _ (v.1 (0 : (space K).Os z)) = ⊤
      rw [h0v, WithTop.map_top]
    map_one' := by
      have h1 : (1 : (space K).Fn) = (space K).toFn z 1 /
          (space K).toFn z (⟨1, Submonoid.one_mem _⟩ : nonZeroDivisors ((space K).Os z)).1 := by
        simp
      change toAddValuationFn v 1 = 0
      rw [h1, toAddValuationFn_div]
      unfold evalFrac
      have h1v : v.1 (1 : (space K).Os z) = 0 := v.1.map_one
      have haux : ∀ (x : WithTop ℝ) (hx : x ≠ ⊤), x = 0 → WithTop.map (· - x.untop hx) x = 0 := by
        rintro _ _ rfl; simp
      exact haux _ _ h1v
    map_add_le_max' := heval_add
    map_mul' := heval_mul }

omit [IsAlgClosed K] [CharZero K] in
theorem toAddValuation_apply_stalk {z : space K} {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁) (a : (space K).Os z) :
    (toAddValuation v) ((space K).toFn z a) = v.1 a := by
  have h1 : (space K).toFn z a =
      (space K).toFn z a / (space K).toFn z (⟨1, Submonoid.one_mem _⟩ : nonZeroDivisors ((space K).Os z)).1 := by
    simp
  change toAddValuationFn v ((space K).toFn z a) = v.1 a
  rw [h1, toAddValuationFn_div]
  unfold evalFrac
  have h1v : v.1 (1 : (space K).Os z) = 0 := v.1.map_one
  have h1untop : (v.1 (1 : (space K).Os z)).untop (by rw [h1v]; exact WithTop.zero_ne_top) = 0 := by
    simp [h1v]
  change WithTop.map (· - (v.1 (1 : (space K).Os z)).untop _) (v.1 a) = v.1 a
  cases hv : v.1 a with
  | top => simp
  | coe r =>
    simp only [WithTop.map_coe, h1untop, sub_zero]

theorem toAddValuation_trivialOn {u : Axes K} {z : space K} (hu : u.Centered z) (hcl : IsClosed {z})
    {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁) : TrivialOn K (toAddValuation v) := by
  intro c hc
  have hfn : algebraMap K (space K).Fn c = (space K).toFn z ((base K).spOs z c) :=
    ((base K).toFn_spOs z c).symm
  rw [hfn, toAddValuation_apply_stalk]
  have hc_unit : IsUnit ((base K).spOs z c) := by
    have hc_eq : (space K).toFn z ((base K).spOs z c) = aeval u.coords (C c) := by
      rw [(base K).toFn_spOs z c, aeval_C]; rfl
    exact (Axes.germ_polynomial_unit hu hcl ((base K).spOs z c) (C c) hc_eq).mpr (by simpa using hc)
  obtain ⟨u, hu⟩ := hc_unit
  have hmul := v.1.map_mul (u : (space K).Os z) (↑u⁻¹ : (space K).Os z)
  rw [Units.mul_inv, v.1.map_one] at hmul
  have hnn1 : (0 : WithTop ℝ) ≤ v.1 (u : (space K).Os z) := v.1.toRealVal.nn _
  have hnn2 : (0 : WithTop ℝ) ≤ v.1 (↑u⁻¹ : (space K).Os z) := v.1.toRealVal.nn _
  change v.1 ((base K).spOs z c) = 0
  rw [← hu]
  cases h1 : v.1 (u : (space K).Os z) with
  | top => rw [h1, top_add] at hmul; exact absurd hmul WithTop.zero_ne_top
  | coe r1 =>
    cases h2 : v.1 (↑u⁻¹ : (space K).Os z) with
    | top => rw [h2, add_top] at hmul; exact absurd hmul WithTop.zero_ne_top
    | coe r2 =>
      rw [h1] at hnn1; rw [h2] at hnn2
      have hr1 : 0 ≤ r1 := WithTop.coe_le_coe.mp hnn1
      have hr2 : 0 ≤ r2 := WithTop.coe_le_coe.mp hnn2
      rw [h1, h2, ← WithTop.coe_add] at hmul
      have h0 : r1 + r2 = 0 := WithTop.coe_inj.mp hmul.symm
      have : r1 = 0 := by linarith
      rw [this]; rfl

end StalkCoords

section RootVal

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
private theorem weight_one_one_nonneg (P : Eigen.Poly K) (hP : P ≠ 0) :
    0 ≤ Eigen.weight (1, 1) P hP := by
  unfold Eigen.weight
  refine Finset.le_inf' (MvPolynomial.support_nonempty.mpr hP)
    (Eigen.wt (1, 1)) (a := (0 : ℝ)) fun m _ => ?_
  unfold Eigen.wt
  dsimp only
  simp only [mul_one]
  exact_mod_cast add_nonneg (Nat.zero_le (m 0)) (Nat.zero_le (m 1))

omit [IsAlgClosed K] [CharZero K] in
private theorem weight_one_one_zero_of_const_ne_zero (P : Eigen.Poly K) (hP : P ≠ 0)
    (hc : constantCoeff P ≠ 0) : Eigen.weight (1, 1) P hP = 0 := by
  have h0_mem : (0 : Fin 2 →₀ ℕ) ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    simpa [constantCoeff_eq] using hc
  apply le_antisymm
  · unfold Eigen.weight
    exact (Finset.inf'_le (f := Eigen.wt (1, 1)) h0_mem).trans (by simp [Eigen.wt])
  · exact weight_one_one_nonneg P hP

omit [IsAlgClosed K] [CharZero K] in
private theorem weight_one_one_ge_one_of_const_zero (P : Eigen.Poly K) (hP : P ≠ 0)
    (hc : constantCoeff P = 0) : 1 ≤ Eigen.weight (1, 1) P hP := by
  unfold Eigen.weight
  refine Finset.le_inf' (MvPolynomial.support_nonempty.mpr hP)
    (Eigen.wt (1, 1)) (a := (1 : ℝ)) fun m hm => ?_
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact (MvPolynomial.mem_support_iff.mp hm) (by simpa [constantCoeff_eq] using hc)
  have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hm0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  unfold Eigen.wt
  dsimp only
  simp only [mul_one]
  rcases hne with h0 | h1
  · have h0' : 1 ≤ m 0 := Nat.one_le_iff_ne_zero.mpr h0
    have h1' : 0 ≤ m 1 := Nat.zero_le _
    exact_mod_cast (show (1 : ℕ) ≤ m 0 + m 1 by omega)
  · have h0' : 0 ≤ m 0 := Nat.zero_le _
    have h1' : 1 ≤ m 1 := Nat.one_le_iff_ne_zero.mpr h1
    exact_mod_cast (show (1 : ℕ) ≤ m 0 + m 1 by omega)

/-- Construct the `(1, 1)`-monomial root valuation `mkRootVal : ProperCenteredVal ((space K).Os z) x₀ x₁`
associated to centered axes `u` at a closed point `z` with local coordinates `x₀, x₁`. -/
def mkRootVal {u : Axes K} {z : space K} (hu : u.Centered z) (hcl : IsClosed {z})
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (_hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z))) :
    ProperCenteredVal ((space K).Os z) x₀ x₁ :=
  let W := (exists_root_monomial_val u hu).choose
  have hW := (exists_root_monomial_val u hu).choose_spec
  have hW0 : W (u.coords 0) = 1 := hW.2.1
  have hW1 : W (u.coords 1) = 1 := hW.2.2.1
  have hWP_all : ∀ (P : Eigen.Poly K) (hP : P ≠ 0),
      W (aeval u.coords P) = (Eigen.weight (1, 1) P hP : WithTop ℝ) := hW.2.2.2
  have hW_nt : ∀ r : (space K).Os z, r ≠ 0 → W ((space K).toFn z r) ≠ ⊤ := by
    intro r hr0
    have hfn0 : (space K).toFn z r ≠ 0 :=
      (map_ne_zero_iff _ ((space K).toFn_injective z)).mpr hr0
    obtain ⟨P, Q, hQ, he_r, _⟩ := Axes.stalk_fraction hu hcl r
    have hQ0 : Q ≠ 0 := fun h0 => hQ (by rw [h0]; exact map_zero constantCoeff)
    have hP0 : P ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_div] at he_r
      exact hfn0 he_r
    rw [he_r, W.map_div]
    intro htop
    cases hP : W (aeval u.coords P) with
    | top => exact WithTop.coe_ne_top (hWP_all P hP0 ▸ hP)
    | coe a =>
      cases hQ' : W (aeval u.coords Q) with
      | top => exact WithTop.coe_ne_top (hWP_all Q hQ0 ▸ hQ')
      | coe b =>
        rw [hP, hQ', withTop_coe_sub_real] at htop
        exact WithTop.coe_ne_top htop
  have hW_nn : ∀ r : (space K).Os z, 0 ≤ W ((space K).toFn z r) := by
    intro r
    obtain ⟨P, Q, hQ, he_r, _⟩ := Axes.stalk_fraction hu hcl r
    have hQ0 : Q ≠ 0 := fun h0 => hQ (by rw [h0]; exact map_zero constantCoeff)
    rw [he_r, W.map_div]
    by_cases hP0 : P = 0
    · subst hP0
      have h0 : aeval u.coords (0 : Eigen.Poly K) = 0 := map_zero _
      rw [h0, AddValuation.map_zero]
      cases W (aeval u.coords Q) with
      | top => exact le_top
      | coe b => exact le_top
    · by_cases hcP : constantCoeff P = 0
      · have hWQ_0 : W (aeval u.coords Q) = 0 := by
          rw [hWP_all Q hQ0, weight_one_one_zero_of_const_ne_zero Q hQ0 hQ]; rfl
        have hWP_ge1 : ((1 : ℝ) : WithTop ℝ) ≤ W (aeval u.coords P) := by
          rw [hWP_all P hP0]
          exact WithTop.coe_le_coe.mpr (weight_one_one_ge_one_of_const_zero P hP0 hcP)
        cases hP : W (aeval u.coords P) with
        | top => simp
        | coe a =>
          cases hQ' : W (aeval u.coords Q) with
          | top => simp
          | coe b =>
            have ha : (1 : ℝ) ≤ a := WithTop.coe_le_coe.mp (hP ▸ hWP_ge1)
            have hb : (0 : ℝ) = b := (WithTop.coe_inj.mp (hQ' ▸ hWQ_0)).symm
            rw [withTop_coe_sub_real]
            have hsub : (0 : ℝ) ≤ a - b := by linarith
            exact WithTop.coe_le_coe.mpr hsub
      · have hWP_0 : W (aeval u.coords P) = 0 := by
          rw [hWP_all P hP0, weight_one_one_zero_of_const_ne_zero P hP0 hcP]; rfl
        have hWQ_0 : W (aeval u.coords Q) = 0 := by
          rw [hWP_all Q hQ0, weight_one_one_zero_of_const_ne_zero Q hQ0 hQ]; rfl
        rw [hWP_0, hWQ_0]
        simp
  let vR : RealVal ((space K).Os z) := ⟨W.comap ((space K).toFn z), hW_nn⟩
  have hvx₀ : vR x₀ = 1 := by change W ((space K).toFn z x₀) = 1; rw [hx₀, hW0]
  have hvx₁ : vR x₁ = 1 := by change W ((space K).toFn z x₁) = 1; rw [hx₁, hW1]
  let vC : CenteredVal ((space K).Os z) x₀ x₁ :=
    { toRealVal := vR
      hx := by change 1 ≤ vR x₀; rw [hvx₀]
      hy := by change 1 ≤ vR x₁; rw [hvx₁]
      norm := Or.inl hvx₀ }
  have hprop : IsProperVal vC := by
    rw [IsProperVal, eq_bot_iff]
    intro r hr
    rw [RealVal.mem_topIdeal_iff] at hr
    change W ((space K).toFn z r) = ⊤ at hr
    by_contra hr0
    exact hW_nt r hr0 hr
  ⟨vC, hprop⟩

private theorem exists_mem_span_singleton_mul {R : Type*} [CommRing R]
    {x : R} (I : Ideal R) {w : R} (hw : w ∈ Ideal.span ({x} : Set R) * I) :
    ∃ b ∈ I, w = x * b := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro a ha b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact ⟨c * b, I.mul_mem_left c hb, by ring⟩
  · rintro u₁ u₂ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    exact ⟨b₁ + b₂, I.add_mem hb₁ hb₂, (mul_add x b₁ b₂).symm⟩

private theorem span_sup_mul_eq {R : Type*} [CommRing R] (I J K : Ideal R) :
    (I ⊔ J) * K = I * K ⊔ J * K := by
  have hc : (I ⊔ J) * K = K * (I ⊔ J) := mul_comm _ _
  rw [hc, mul_comm I K, mul_comm J K, Submodule.mul_sup]

private theorem pow_succ_mem_span_pair {R : Type*} [CommRing R] {x₀ x₁ : R}
    {I : Ideal R} (hm : I = Ideal.span ({x₀, x₁} : Set R)) (n : ℕ) (a : R) :
    a ∈ I ^ (n + 1) ↔
      ∃ u₀ ∈ I ^ n, ∃ u₁ ∈ I ^ n, a = x₀ * u₀ + x₁ * u₁ := by
  have hset : ({x₀, x₁} : Set R) = {x₀} ∪ {x₁} := rfl
  have hm_sup : I = Ideal.span ({x₀} : Set R) ⊔ Ideal.span ({x₁} : Set R) := by
    rw [hm, hset, Ideal.span_union]
  have heq : I ^ (n + 1) = Ideal.span ({x₀} : Set R) * I ^ n ⊔ Ideal.span ({x₁} : Set R) * I ^ n := by
    rw [pow_succ', hm_sup, span_sup_mul_eq]
  rw [heq]
  constructor
  · intro ha
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨a₀, ha₀, rfl⟩ := exists_mem_span_singleton_mul _ hu₀
    obtain ⟨a₁, ha₁, rfl⟩ := exists_mem_span_singleton_mul _ hu₁
    exact ⟨a₀, ha₀, a₁, ha₁, rfl⟩
  · rintro ⟨u₀, hu₀, u₁, hu₁, rfl⟩
    exact Submodule.add_mem_sup
      (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton x₀)) hu₀)
      (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton x₁)) hu₁)

omit [CharZero K] in
/-- Every element `a ∈ m^n` decomposes as `evalCoords x₀ x₁ P + x₀ * r₀ + x₁ * r₁`
with `P.IsHomogeneous n` and `r₀, r₁ ∈ m^{n}`. -/
private theorem exists_homogeneous_add_lin {z : space K} (hcl : IsClosed {z})
    {x₀ x₁ : (space K).Os z}
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z))) :
    ∀ (n : ℕ) (a : (space K).Os z),
      a ∈ maximalIdeal ((space K).Os z) ^ n →
      ∃ (P : Eigen.Poly K) (r₀ r₁ : (space K).Os z),
        P.IsHomogeneous n ∧
        r₀ ∈ maximalIdeal ((space K).Os z) ^ n ∧
        r₁ ∈ maximalIdeal ((space K).Os z) ^ n ∧
        a = evalCoords x₀ x₁ P + x₀ * r₀ + x₁ * r₁ := by
  obtain ⟨σ, _, hσ_c⟩ := exists_stalk_coefficient_retraction (base K) z hcl
  intro n
  induction n with
  | zero =>
    intro a _
    have hdiff_mem : a - (base K).spOs z (σ a) ∈ maximalIdeal ((space K).Os z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h0 : σ (a - (base K).spOs z (σ a)) = 0 := by
        rw [map_sub, hσ_c, sub_self]
      exact ((isUnit_map_iff σ (a - (base K).spOs z (σ a))).mpr hu).ne_zero h0
    have hspan : a - (base K).spOs z (σ a) ∈ Ideal.span ({x₀, x₁} : Set ((space K).Os z)) :=
      hm ▸ hdiff_mem
    rw [Ideal.mem_span_pair] at hspan
    obtain ⟨u₀, u₁, hu_eq⟩ := hspan
    refine ⟨C (σ a), u₀, u₁, MvPolynomial.isHomogeneous_C (Fin 2) (σ a), ?_, ?_, ?_⟩
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [evalCoords_C]; linear_combination -hu_eq
  | succ n ih =>
    intro a ha
    obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := (pow_succ_mem_span_pair hm n a).mp ha
    obtain ⟨P₀, r₀, s₀, hP₀, hr₀, hs₀, ha₀_eq⟩ := ih a₀ ha₀
    obtain ⟨P₁, r₁, s₁, hP₁, hr₁, hs₁, ha₁_eq⟩ := ih a₁ ha₁
    have hr_succ : x₀ * r₀ + x₁ * r₁ ∈ maximalIdeal ((space K).Os z) ^ (n + 1) :=
      (pow_succ_mem_span_pair hm n _).mpr ⟨r₀, hr₀, r₁, hr₁, rfl⟩
    have hs_succ : x₀ * s₀ + x₁ * s₁ ∈ maximalIdeal ((space K).Os z) ^ (n + 1) :=
      (pow_succ_mem_span_pair hm n _).mpr ⟨s₀, hs₀, s₁, hs₁, rfl⟩
    refine ⟨X 0 * P₀ + X 1 * P₁, x₀ * r₀ + x₁ * r₁, x₀ * s₀ + x₁ * s₁, ?_, hr_succ, hs_succ, ?_⟩
    · rw [Nat.add_comm]
      exact ((MvPolynomial.isHomogeneous_X (R := K) 0).mul hP₀).add
        ((MvPolynomial.isHomogeneous_X (R := K) 1).mul hP₁)
    · rw [ha₀_eq, ha₁_eq, map_add, map_mul, map_mul, evalCoords_X0, evalCoords_X1]
      ring

/-- The `(1, 1)`-monomial root valuation agrees identically with the `m_z`-adic order:
if `a ∈ m^n` and `a ∉ m^{n + 1}`, then `(mkRootVal ...).1 a = (n : WithTop ℝ)`. -/
theorem ordRoot_eq_m_adic_order {u : Axes K} {z : space K} (hu : u.Centered z) (hcl : IsClosed {z})
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    {a : (space K).Os z} {n : ℕ}
    (ha_mem : a ∈ maximalIdeal ((space K).Os z) ^ n)
    (ha_not : a ∉ maximalIdeal ((space K).Os z) ^ (n + 1)) :
    (mkRootVal hu hcl hx₀ hx₁ hm).1 a = (n : WithTop ℝ) := by
  have _ := (base K).isRegularLocalRing z
  have _ := (base K).isDomain_os z
  obtain ⟨P, r₀, r₁, hP_hom, hr₀, hr₁, ha_eq⟩ := exists_homogeneous_add_lin hcl hm n a ha_mem
  have hP_ne : P ≠ 0 := by
    intro hP0
    rw [hP0, map_zero, zero_add] at ha_eq
    exact ha_not ((pow_succ_mem_span_pair hm n a).mpr ⟨r₀, hr₀, r₁, hr₁, ha_eq⟩)
  have hmain : ∀ (v : CenteredVal ((space K).Os z) x₀ x₁),
      v (evalCoords x₀ x₁ P) = ((n : ℕ) : WithTop ℝ) →
      ((n + 1 : ℕ) : WithTop ℝ) ≤ v (x₀ * r₀ + x₁ * r₁) →
      v a = ((n : ℕ) : WithTop ℝ) := by
    intro v hvalP hvalR
    rw [ha_eq, add_assoc]
    have hne_val : v (evalCoords x₀ x₁ P) ≠ v (x₀ * r₀ + x₁ * r₁) := by
      intro heq
      rw [hvalP] at heq
      have hlt : ((n : ℕ) : WithTop ℝ) < ((n + 1 : ℕ) : WithTop ℝ) :=
        WithTop.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self n)
      have hge : ((n + 1 : ℕ) : WithTop ℝ) ≤ ((n : ℕ) : WithTop ℝ) := heq ▸ hvalR
      exact not_lt_of_ge hge hlt
    have hadd' : v (evalCoords x₀ x₁ P + (x₀ * r₀ + x₁ * r₁)) =
        min (v (evalCoords x₀ x₁ P)) (v (x₀ * r₀ + x₁ * r₁)) := by
      simpa [RealVal.apply_eq] using
        v.toRealVal.v.map_add_of_distinct_val (x := evalCoords x₀ x₁ P) (y := x₀ * r₀ + x₁ * r₁) hne_val
    change v (evalCoords x₀ x₁ P + (x₀ * r₀ + x₁ * r₁)) = ((n : ℕ) : WithTop ℝ)
    have hle_n : ((n : ℕ) : WithTop ℝ) ≤ ((n + 1 : ℕ) : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ n)
    rw [hadd', hvalP, min_eq_left (hle_n.trans hvalR)]
  apply hmain (mkRootVal hu hcl hx₀ hx₁ hm).1
  · let W := (exists_root_monomial_val u hu).choose
    have hWP_all := (exists_root_monomial_val u hu).choose_spec.2.2.2
    change W ((space K).toFn z (evalCoords x₀ x₁ P)) = ((n : ℕ) : WithTop ℝ)
    rw [toFn_evalCoords hx₀ hx₁ P, hWP_all P hP_ne]
    congr 1
    have hsupp_ne := MvPolynomial.support_nonempty.mpr hP_ne
    unfold Eigen.weight
    apply le_antisymm
    · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
      have hm0_deg : m₀ 0 + m₀ 1 = n := by
        have h := hP_hom (MvPolynomial.mem_support_iff.mp hm₀)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
      have hle := Finset.inf'_le (f := Eigen.wt (1, 1)) hm₀
      have hcast : ((m₀ 0 + m₀ 1 : ℕ) : ℝ) = Eigen.wt (1, 1) m₀ := by
        unfold Eigen.wt; push_cast; ring
      have h1 : P.support.inf' hsupp_ne (Eigen.wt (1, 1)) ≤ ((n : ℕ) : ℝ) := by
        exact (hle.trans_eq hcast.symm).trans (by rw [hm0_deg])
      exact h1
    · refine Finset.le_inf' hsupp_ne (Eigen.wt (1, 1)) (a := ((n : ℕ) : ℝ)) fun m hm => ?_
      have hm_deg : m 0 + m 1 = n := by
        have h := hP_hom (MvPolynomial.mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
      have hcast : Eigen.wt (1, 1) m = (n : ℝ) := by
        unfold Eigen.wt; dsimp only; simp only [mul_one]; exact_mod_cast hm_deg
      exact hcast.ge
  · exact pow_maximalIdeal_le_idealGe hm (mkRootVal hu hcl hx₀ hx₁ hm).1 (n + 1)
      ((pow_succ_mem_span_pair hm n _).mpr ⟨r₀, hr₀, r₁, hr₁, rfl⟩)

/-- Exact characterization of powers of `maximalIdeal ((space K).Os z)` under `mkRootVal`:
`a ∈ m^n ↔ (n : WithTop ℝ) ≤ (mkRootVal ...).1 a`. -/
theorem mem_pow_maximalIdeal_iff_ordRoot {u : Axes K} {z : space K} (hu : u.Centered z)
    (hcl : IsClosed {z}) {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (a : (space K).Os z) (n : ℕ) :
    a ∈ maximalIdeal ((space K).Os z) ^ n ↔ (n : WithTop ℝ) ≤ (mkRootVal hu hcl hx₀ hx₁ hm).1 a := by
  constructor
  · intro ha
    exact pow_maximalIdeal_le_idealGe hm (mkRootVal hu hcl hx₀ hx₁ hm).1 n ha
  · intro hle
    by_contra hnot
    have hex : ∃ k < n, a ∈ maximalIdeal ((space K).Os z) ^ k ∧
        a ∉ maximalIdeal ((space K).Os z) ^ (k + 1) := by
      by_contra hall
      push Not at hall
      have hmem : ∀ m : ℕ, m ≤ n → a ∈ maximalIdeal ((space K).Os z) ^ m := by
        intro m
        induction m with
        | zero => intro _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ m ih =>
          intro hmn
          exact hall m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmn) (ih (Nat.le_of_succ_le hmn))
      exact hnot (hmem n le_rfl)
    obtain ⟨k, hkn, hak, hak1⟩ := hex
    have heq := ordRoot_eq_m_adic_order hu hcl hx₀ hx₁ hm hak hak1
    rw [heq] at hle
    have hlt : ((k : ℕ) : WithTop ℝ) < ((n : ℕ) : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr (by exact_mod_cast hkn)
    exact not_lt_of_ge hle hlt

end RootVal

end DML.ValuationTree
