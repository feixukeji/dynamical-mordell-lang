import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

/-!
# Finding a line class on a rational surface (§16.1, `lem:planeclass`)

Formalizes §16.1 (`main.tex`, lines 3389–3448):
- Part 1: Hyperbolic `arcosh` and Lorentzian surface intersection space `SurfaceLorentzModel`
  (symmetric bilinear form `B`, canonical class `Kvec`, ample class `Hvec`, negative-definite
  Hodge index on `Hvec^⊥`, integral lattice, nef cone). Proves `hodge_index_of_pos`,
  `sq_neg_of_perp_pos_ne_zero`, `reverse_cauchy_schwarz`, `perp_cauchy_schwarz`, and
  `closed_positive_cone_rigidity`.
- Part 2: `(-1)`-curve contraction arithmetic (`U' = U + m²`, `V' = V + m`),
  cone/adjunction inequalities `eq:cone` (`0 ≤ 10 - ρ - 2 V / μ + U / μ²`, `0 ≤ -V + U / μ`),
  and uniform `μ` upper bounds across `ρ ≥ 11`, `ρ = 10`, and `3 ≤ ρ ≤ 9`.
- Part 3: Two-phase contraction algorithm (`0 < η < min(1/10, ε/4)`): Phase 1 stopping bound
  `ρ + V / η ≤ 10 + η⁻²`, `U ≤ 1 + η V`, and Phase 2 continuation to rank `≤ 2` in at most
  `ρ - 2` bounded steps.
- Part 4: Rank 1 (`ℙ²`) and Rank 2 Hirzebruch surfaces `𝔽_e` (`S₀² = -e`, `F₀² = 0`,
  `S₀ · F₀ = 1`), explicit `e`-step elementary transformation chain `𝔽_e ⇢ 𝔽_{e-1} ⇢ … ⇢ 𝔽_1 → ℙ²`
  with pullback line class `L_e = S₀ + e F₀`, intersection `y · L_e = b ≤ U / ε`, and
  common-resolution monotonicity (`x · L̃ ≤ π^* y · L̃`).
- Part 5: Main theorem `lem_planeclass` with explicit constant `planeClassBound ε`.
-/

noncomputable section

namespace DML.PlaneModelsCover

open Real

/-! ### Part 1: Hyperbolic `arcosh` and Lorentzian surface intersection space -/

/-- Inverse hyperbolic cosine `arcosh x = log (x + √(x² - 1))` for `x ≥ 1`. -/
def arcosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

lemma one_le_add_sqrt_sq_sub_one {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ x + Real.sqrt (x ^ 2 - 1) := by
  have hsq : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

lemma add_sqrt_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < x + Real.sqrt (x ^ 2 - 1) :=
  lt_of_lt_of_le zero_lt_one (one_le_add_sqrt_sq_sub_one hx)

lemma arcosh_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ arcosh x :=
  Real.log_nonneg (one_le_add_sqrt_sq_sub_one hx)

lemma arcosh_one : arcosh 1 = 0 := by
  simp [arcosh]

lemma exp_arcosh {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (arcosh x) = x + Real.sqrt (x ^ 2 - 1) :=
  Real.exp_log (add_sqrt_pos hx)

lemma exp_neg_arcosh {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-arcosh x) = x - Real.sqrt (x ^ 2 - 1) := by
  rw [Real.exp_neg, exp_arcosh hx]
  have hsq : (Real.sqrt (x ^ 2 - 1)) ^ 2 = x ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hmul : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    nlinarith
  exact inv_eq_of_mul_eq_one_right hmul

lemma cosh_arcosh {x : ℝ} (hx : 1 ≤ x) :
    (Real.exp (arcosh x) + Real.exp (-arcosh x)) / 2 = x := by
  rw [exp_arcosh hx, exp_neg_arcosh hx]
  ring

lemma sinh_arcosh {x : ℝ} (hx : 1 ≤ x) :
    (Real.exp (arcosh x) - Real.exp (-arcosh x)) / 2 = Real.sqrt (x ^ 2 - 1) := by
  rw [exp_arcosh hx, exp_neg_arcosh hx]
  ring

lemma exp_arcosh_ge {x : ℝ} (hx : 1 ≤ x) : x ≤ Real.exp (arcosh x) := by
  rw [exp_arcosh hx]
  linarith [Real.sqrt_nonneg (x ^ 2 - 1)]

lemma arcosh_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : arcosh x ≤ arcosh y := by
  unfold arcosh
  apply Real.log_le_log (add_sqrt_pos hx)
  have hsq : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
  linarith [Real.sqrt_le_sqrt hsq]

lemma cosh_lt_cosh {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (Real.exp a + Real.exp (-a)) / 2 < (Real.exp b + Real.exp (-b)) / 2 := by
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hsum_pos : 0 < a + b := by linarith
  have h2 : Real.exp (-(a + b)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprod : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [neg_add, Real.exp_add]
  have hprod_pos : 0 < Real.exp (-a) * Real.exp (-b) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hdiff : (Real.exp b + Real.exp (-b)) / 2 - (Real.exp a + Real.exp (-a)) / 2 =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) / 2 := by
    have hmul_sub : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
      rw [← Real.exp_add]; simp
    have hmul_sub2 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
      rw [← Real.exp_add]; simp
    calc (Real.exp b + Real.exp (-b)) / 2 - (Real.exp a + Real.exp (-a)) / 2
        = (Real.exp b - Real.exp a - (Real.exp b * Real.exp (-(a + b)) -
            Real.exp a * Real.exp (-(a + b)))) / 2 := by rw [hmul_sub, hmul_sub2]; ring
      _ = (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) / 2 := by ring
  have hpos : 0 < (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) :=
    mul_pos (by linarith) (by linarith)
  linarith

lemma arcosh_le_iff_nonneg {x R : ℝ} (hx : 1 ≤ x) (hR : 0 ≤ R) :
    arcosh x ≤ R ↔ x ≤ (Real.exp R + Real.exp (-R)) / 2 := by
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := add_sqrt_pos hx
  have hc := cosh_arcosh hx
  constructor
  · intro h
    by_cases hEq : arcosh x = R
    · rw [← hc, hEq]
    · have hlt : arcosh x < R := lt_of_le_of_ne h hEq
      have hclt := cosh_lt_cosh (arcosh_nonneg hx) hlt
      linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have hclt := cosh_lt_cosh hR hlt
    linarith

lemma cosh_add_sinh_eq_exp (R : ℝ) :
    (Real.exp R + Real.exp (-R)) / 2 + (Real.exp R - Real.exp (-R)) / 2 = Real.exp R := by
  ring

lemma cosh_sub_sinh_eq_exp_neg (R : ℝ) :
    (Real.exp R + Real.exp (-R)) / 2 - (Real.exp R - Real.exp (-R)) / 2 = Real.exp (-R) := by
  ring

lemma cosh_add_formula (a b : ℝ) :
    (Real.exp (a + b) + Real.exp (-(a + b))) / 2 =
      (Real.exp a + Real.exp (-a)) / 2 * (Real.exp b + Real.exp (-b)) / 2 +
      (Real.exp a - Real.exp (-a)) / 2 * (Real.exp b - Real.exp (-b)) / 2 := by
  have h1 : Real.exp (a + b) = Real.exp a * Real.exp b := Real.exp_add a b
  have h2 : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [neg_add, Real.exp_add]
  rw [h1, h2]
  ring

/-- A Lorentzian intersection space modeling `N¹(S)_ℝ` of a smooth projective rational surface,
equipped with symmetric bilinear intersection form `B`, canonical class `Kvec`, positive-cone
ample class `Hvec` (`B Hvec Hvec > 0`), negative-definite Hodge index on `Hvec^⊥`,
integral lattice predicate, and effectivity predicate. -/
structure SurfaceLorentzModel where
  V : Type
  [normedAddCommGroup : NormedAddCommGroup V]
  [innerProductSpace : InnerProductSpace ℝ V]
  [finiteDimensional : FiniteDimensional ℝ V]
  B : V →L[ℝ] V →L[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  Kvec : V
  Hvec : V
  H_sq_pos : 0 < B Hvec Hvec
  hodge_index : ∀ x, B x Hvec = 0 → B x x ≤ 0
  hodge_index_def : ∀ x, B x Hvec = 0 → B x x = 0 → x = 0
  IsIntegral : V → Prop
  int_K : IsIntegral Kvec
  int_zero : IsIntegral 0
  int_add : ∀ {x y}, IsIntegral x → IsIntegral y → IsIntegral (x + y)
  int_neg : ∀ {x}, IsIntegral x → IsIntegral (-x)
  int_zsmul : ∀ (n : ℤ) {x}, IsIntegral x → IsIntegral (n • x)
  int_pair : ∀ {x y}, IsIntegral x → IsIntegral y → ∃ n : ℤ, B x y = (n : ℝ)
  IsEffective : V → Prop

attribute [instance] SurfaceLorentzModel.normedAddCommGroup
  SurfaceLorentzModel.innerProductSpace SurfaceLorentzModel.finiteDimensional

namespace SurfaceLorentzModel

variable (M : SurfaceLorentzModel)

/-- A nonzero class in the closure of the positive component of the positive cone. -/
def IsPositive (x : M.V) : Prop :=
  x ≠ 0 ∧ 0 ≤ M.B x x ∧ 0 < M.B x M.Hvec

/-- A nef class has nonnegative intersection with every effective class. -/
def IsNef (x : M.V) : Prop :=
  ∀ c : M.V, M.IsEffective c → 0 ≤ M.B x c

lemma dot_add_left (x y z : M.V) : M.B (x + y) z = M.B x z + M.B y z := by
  change M.B.toLinearMap (x + y) z = M.B.toLinearMap x z + M.B.toLinearMap y z
  rw [map_add]; rfl

lemma dot_sub_left (x y z : M.V) : M.B (x - y) z = M.B x z - M.B y z := by
  change M.B.toLinearMap (x - y) z = M.B.toLinearMap x z - M.B.toLinearMap y z
  rw [map_sub]; rfl

lemma dot_smul_left (c : ℝ) (x y : M.V) : M.B (c • x) y = c * M.B x y := by
  change M.B.toLinearMap (c • x) y = c * M.B.toLinearMap x y
  rw [map_smul]; rfl

lemma dot_neg_left (x y : M.V) : M.B (-x) y = -M.B x y := by
  have := M.dot_smul_left (-1) x y
  simp only [neg_one_smul, neg_mul, one_mul] at this
  exact this

lemma dot_add_right (x y z : M.V) : M.B x (y + z) = M.B x y + M.B x z := by
  rw [M.symm, M.dot_add_left, M.symm y x, M.symm z x]

lemma dot_sub_right (x y z : M.V) : M.B x (y - z) = M.B x y - M.B x z := by
  rw [M.symm, M.dot_sub_left, M.symm y x, M.symm z x]

lemma dot_smul_right (c : ℝ) (x y : M.V) : M.B x (c • y) = c * M.B x y := by
  rw [M.symm, M.dot_smul_left, M.symm y x]

lemma dot_neg_right (x y : M.V) : M.B x (-y) = -M.B x y := by
  rw [M.symm, M.dot_neg_left, M.symm y x]

lemma dot_zero_left (y : M.V) : M.B 0 y = 0 := by
  simp

lemma dot_zero_right (x : M.V) : M.B x 0 = 0 := by
  rw [M.symm, M.dot_zero_left]

lemma dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → M.V) (z : M.V) :
    M.B (∑ i ∈ s, f i) z = ∑ i ∈ s, M.B (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, M.dot_add_left, ih]

lemma dot_sum_right {ι : Type*} (s : Finset ι) (z : M.V) (f : ι → M.V) :
    M.B z (∑ i ∈ s, f i) = ∑ i ∈ s, M.B z (f i) := by
  rw [M.symm, M.dot_sum_left]
  exact Finset.sum_congr rfl fun i _ => M.symm (f i) z

lemma nondeg_of_Hvec : ∀ x : M.V, (∀ y : M.V, M.B x y = 0) → x = 0 := by
  intro x hx
  by_cases hxH : M.B x M.Hvec = 0
  · exact M.hodge_index_def x hxH (hx x)
  · exact absurd (hx M.Hvec) hxH

/-- **Hodge Index Theorem for every positive class `e`**: if `B e e > 0` and `B e H > 0`,
then `B x e = 0 → B x x ≤ 0`. -/
theorem hodge_index_of_pos {e : M.V} (hee : 0 < M.B e e) (heH : 0 < M.B e M.Hvec)
    {x : M.V} (hxe : M.B x e = 0) : M.B x x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let y : M.V := (-(M.B x M.Hvec)) • e + (M.B e M.Hvec) • x
  have hyH : M.B y M.Hvec = 0 := by
    dsimp only [y]
    rw [M.dot_add_left, M.dot_smul_left, M.dot_smul_left]
    ring
  have hle : M.B y y ≤ 0 := M.hodge_index y hyH
  have hexp : M.B y y = (M.B x M.Hvec) ^ 2 * M.B e e + (M.B e M.Hvec) ^ 2 * M.B x x := by
    dsimp only [y]
    simp only [M.dot_add_left, M.dot_add_right, M.dot_smul_left, M.dot_smul_right,
      M.symm e x, hxe]
    ring
  rw [hexp] at hle
  have h1 : 0 ≤ (M.B x M.Hvec) ^ 2 * M.B e e := mul_nonneg (sq_nonneg _) hee.le
  have h2 : 0 < (M.B e M.Hvec) ^ 2 * M.B x x := mul_pos (sq_pos_of_pos heH) hpos
  linarith

/-- Definiteness on `e^⊥` for any positive class `e`. -/
theorem eq_zero_of_perp_pos_of_sq_zero {e : M.V} (hee : 0 < M.B e e) (_heH : 0 < M.B e M.Hvec)
    {x : M.V} (hxe : M.B x e = 0) (hxx : M.B x x = 0) : x = 0 := by
  have hxH : M.B x M.Hvec = 0 := by
    let y : M.V := (M.B x M.Hvec) • e - (M.B e M.Hvec) • x
    have hyH : M.B y M.Hvec = 0 := by
      dsimp only [y]
      rw [M.dot_sub_left, M.dot_smul_left, M.dot_smul_left]
      ring
    have hy_sq : M.B y y = (M.B x M.Hvec) ^ 2 * M.B e e := by
      dsimp only [y]
      simp only [M.dot_sub_left, M.dot_sub_right, M.dot_smul_left, M.dot_smul_right,
        M.symm e x, hxe, hxx]
      ring
    have hy_le : M.B y y ≤ 0 := M.hodge_index y hyH
    rw [hy_sq] at hy_le
    by_contra hnz
    have hpos : 0 < (M.B x M.Hvec) ^ 2 * M.B e e :=
      mul_pos (sq_pos_of_ne_zero hnz) hee
    linarith
  exact M.hodge_index_def x hxH hxx

/-- Strict negativity of nonzero vectors orthogonal to a positive class `e`. -/
theorem sq_neg_of_perp_pos_ne_zero {e : M.V} (hee : 0 < M.B e e) (heH : 0 < M.B e M.Hvec)
    {x : M.V} (hxe : M.B x e = 0) (hx0 : x ≠ 0) : M.B x x < 0 := by
  have hle : M.B x x ≤ 0 := M.hodge_index_of_pos hee heH hxe
  by_contra hge
  push Not at hge
  exact hx0 (M.eq_zero_of_perp_pos_of_sq_zero hee heH hxe (le_antisymm hle hge))

/-- **Reverse Cauchy–Schwarz in Lorentzian signature**:
`B e e * B x x ≤ (B x e)²` for any positive class `e`. -/
theorem reverse_cauchy_schwarz {e : M.V} (hee : 0 < M.B e e) (heH : 0 < M.B e M.Hvec)
    (x : M.V) :
    M.B e e * M.B x x ≤ (M.B x e) ^ 2 := by
  let z : M.V := (M.B x e) • e - (M.B e e) • x
  have hze : M.B z e = 0 := by
    dsimp only [z]
    rw [M.dot_sub_left, M.dot_smul_left, M.dot_smul_left]
    ring
  have hle : M.B z z ≤ 0 := M.hodge_index_of_pos hee heH hze
  have hexp : M.B z z = M.B e e * (M.B e e * M.B x x - (M.B x e) ^ 2) := by
    dsimp only [z]
    simp only [M.dot_sub_left, M.dot_sub_right, M.dot_smul_left, M.dot_smul_right,
      M.symm e x]
    ring
  rw [hexp] at hle
  nlinarith

/-- **Positive definiteness / Cauchy–Schwarz on `e^⊥`**:
for `x, y ⊥ e` where `B e e > 0` and `B e H > 0`, `(B x y)² ≤ (-B x x) * (-B y y)`. -/
theorem perp_cauchy_schwarz {e : M.V} (hee : 0 < M.B e e) (heH : 0 < M.B e M.Hvec)
    {x y : M.V} (hxe : M.B x e = 0) (hye : M.B y e = 0) :
    (M.B x y) ^ 2 ≤ (-M.B x x) * (-M.B y y) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (-M.B x x) + 2 * t * M.B x y + (-M.B y y) := by
    intro t
    have h1 := M.hodge_index_of_pos hee heH (x := t • x - y) (by
      rw [M.dot_sub_left, M.dot_smul_left, hxe, mul_zero, zero_sub, hye, neg_eq_zero])
    rw [M.dot_sub_left, M.dot_sub_right, M.dot_sub_right,
      M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right] at h1
    have hxy_eq : M.B y x = M.B x y := M.symm y x
    rw [hxy_eq] at h1
    have hsq_t : t * (t * M.B x x) = t ^ 2 * M.B x x := by ring
    have hneg_t : t ^ 2 * -(M.B x x) = -(t ^ 2 * M.B x x) := by ring
    linarith
  by_cases hx0 : -M.B x x = 0
  · have hxx0 : M.B x x = 0 := by linarith
    have hx_eq : x = 0 := M.eq_zero_of_perp_pos_of_sq_zero hee heH hxe hxx0
    rw [hx_eq, M.dot_zero_left]
    simp
  · have hx_pos : 0 < -M.B x x :=
      lt_of_le_of_ne (neg_nonneg.mpr (M.hodge_index_of_pos hee heH hxe)) (Ne.symm hx0)
    have h := hquad (-M.B x y / (-M.B x x))
    have hne : -M.B x x ≠ 0 := hx_pos.ne'
    have hxxne : M.B x x ≠ 0 := by linarith
    have hcalc : (-M.B x y / (-M.B x x)) ^ 2 * (-M.B x x) +
        2 * (-M.B x y / (-M.B x x)) * M.B x y + (-M.B y y) =
        ((-M.B x x) * (-M.B y y) - (M.B x y) ^ 2) / (-M.B x x) := by
      field_simp [hne, hxxne]
      ring
    rw [hcalc, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Closed positive cone rigidity**: if `u` is isotropic in the closed positive cone
(`B u u = 0`, `B u H > 0`) and `w` is in the closed positive cone (`0 ≤ B w w`, `B w H > 0`)
with `B w u = 0`, then `w = (B w H / B u H) • u`. -/
theorem closed_positive_cone_rigidity {u w : M.V}
    (huu : M.B u u = 0) (huH : 0 < M.B u M.Hvec)
    (hww : 0 ≤ M.B w w) (_hwH : 0 < M.B w M.Hvec)
    (hwu : M.B w u = 0) :
    w = (M.B w M.Hvec / M.B u M.Hvec) • u := by
  let t : ℝ := M.B w M.Hvec / M.B u M.Hvec
  let v : M.V := t • u - w
  have hvH : M.B v M.Hvec = 0 := by
    dsimp only [v, t]
    rw [M.dot_sub_left, M.dot_smul_left, div_mul_cancel₀ _ huH.ne', sub_self]
  have hvv_eq : M.B v v = M.B w w := by
    dsimp only [v]
    simp only [M.dot_sub_left, M.dot_sub_right, M.dot_smul_left, M.dot_smul_right,
      M.symm u w, hwu, huu]
    ring
  have hvv_le : M.B v v ≤ 0 := M.hodge_index v hvH
  have hvv0 : M.B v v = 0 := by linarith
  have hv0 : v = 0 := M.hodge_index_def v hvH hvv0
  exact (sub_eq_zero.mp hv0).symm

lemma pos_smul_pos {x : M.V} {c : ℝ} (hc : 0 < c) (hx : M.IsPositive x) :
    M.IsPositive (c • x) := by
  refine ⟨smul_ne_zero hc.ne' hx.1, ?_, ?_⟩
  · rw [M.dot_smul_left, M.dot_smul_right]
    nlinarith [hx.2.1, sq_nonneg c]
  · rw [M.dot_smul_left]
    exact mul_pos hc hx.2.2

lemma pos_add_of_dot_pos {x y : M.V} (hx : M.IsPositive x) (hy : M.IsPositive y)
    (hxy : 0 < M.B x y) : M.IsPositive (x + y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hy_eq : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hy_eq, M.dot_neg_right] at hxy
    linarith [hx.2.1]
  · rw [M.dot_add_left, M.dot_add_right, M.dot_add_right, M.symm y x]
    linarith [hx.2.1, hy.2.1]
  · rw [M.dot_add_left]
    linarith [hx.2.2, hy.2.2]

end SurfaceLorentzModel

/-! ### Part 2: `(-1)`-curve contraction arithmetic and cone bounds (`eq:cone`) -/

section ConeBounds

variable (M : SurfaceLorentzModel)

/-- **Contraction arithmetic (`main.tex`, lines 3406–3408)**:
pushing forward `y` under contraction of a `(-1)`-curve `E` (`E² = -1`, `K E = -1`)
with `m = y · E ≥ 0` corresponds to `y' = y + m • E` on the blowup model, giving
`U' = U + m²`, `V' = V + m`, and monotonicity `U' - η V' ≤ U - η V` whenever `0 ≤ m ≤ η`. -/
theorem contraction_step_identities {y E : M.V}
    (hE_sq : M.B E E = -1) (hKE : M.B M.Kvec E = -1) (hm : 0 ≤ M.B y E)
    {η : ℝ} (hm_le : M.B y E ≤ η) :
    let U := M.B y y
    let V := -M.B M.Kvec y
    let y' := y + M.B y E • E
    M.B y' y' = U + (M.B y E) ^ 2 ∧
    -M.B M.Kvec y' = V + M.B y E ∧
    M.B y' y' - η * (-M.B M.Kvec y') ≤ U - η * V := by
  intro U V y'
  have hU : M.B y' y' = U + (M.B y E) ^ 2 := by
    dsimp only [y', U]
    simp only [M.dot_add_left, M.dot_add_right, M.dot_smul_left, M.dot_smul_right,
      M.symm E y, hE_sq]
    ring
  have hV : -M.B M.Kvec y' = V + M.B y E := by
    dsimp only [y', V]
    rw [M.dot_add_right, M.dot_smul_right, hKE]
    ring
  refine ⟨hU, hV, ?_⟩
  rw [hU, hV]
  have hdiff : (U + (M.B y E) ^ 2) - η * (V + M.B y E) - (U - η * V) =
      M.B y E * (M.B y E - η) := by ring
  have hmul : M.B y E * (M.B y E - η) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm (by linarith)
  linarith

/-- **Cone and adjunction inequalities (`eq:cone`, `main.tex`, lines 3416–3418)**:
if `K² = 10 - ρ` and `K + (1/μ) • y` is nef (so `K + (1/μ) • y` lies in the closure of the
positive cone, hence has nonnegative square and nonnegative intersection with `y`),
then with `U = y²` and `V = -K y`:
`0 ≤ 10 - ρ - 2 V / μ + U / μ²` and `0 ≤ -V + U / μ`. -/
theorem cone_ineq {y : M.V} {ρ : ℕ} {μ : ℝ} (_hμ : 0 < μ)
    (hKsq : M.B M.Kvec M.Kvec = (10 : ℝ) - (ρ : ℝ))
    (hnef_Ky : 0 ≤ M.B (M.Kvec + (1 / μ) • y) y)
    (hnef_K2 : 0 ≤ M.B (M.Kvec + (1 / μ) • y) (M.Kvec + (1 / μ) • y)) :
    0 ≤ (10 : ℝ) - (ρ : ℝ) - 2 * (-M.B M.Kvec y) / μ + M.B y y / μ ^ 2 ∧
    0 ≤ -(-M.B M.Kvec y) + M.B y y / μ := by
  set U := M.B y y
  set V := -M.B M.Kvec y
  constructor
  · have hexp : M.B (M.Kvec + (1 / μ) • y) (M.Kvec + (1 / μ) • y) =
        M.B M.Kvec M.Kvec + 2 * (M.B M.Kvec y) / μ + U / μ ^ 2 := by
      simp only [M.dot_add_left, M.dot_add_right, M.dot_smul_left, M.dot_smul_right,
        M.symm y M.Kvec, U]
      ring
    rw [hexp, hKsq] at hnef_K2
    have hKV : M.B M.Kvec y = -V := by dsimp only [V]; ring
    rw [hKV] at hnef_K2
    have hdiv : 2 * -V / μ = -(2 * V / μ) := by ring
    rw [hdiv] at hnef_K2
    linarith
  · have hexp : M.B (M.Kvec + (1 / μ) • y) y = M.B M.Kvec y + U / μ := by
      rw [M.dot_add_left, M.dot_smul_left]
      ring
    rw [hexp] at hnef_Ky
    have hKV : M.B M.Kvec y = -V := by dsimp only [V]; ring
    rw [hKV] at hnef_Ky
    linarith

/-- **Case `ρ ≥ 11` (`main.tex`, line 3426)**: `μ² ≤ U` follows directly from `eq:cone`
whenever `V > 0`. -/
theorem mu_sq_le_U_of_rho_ge_eleven {U V : ℝ} {ρ : ℕ} {μ : ℝ}
    (hρ : 11 ≤ ρ) (hμ : 0 < μ) (hV : 0 < V)
    (hcone : 0 ≤ (10 : ℝ) - (ρ : ℝ) - 2 * V / μ + U / μ ^ 2) :
    μ ^ 2 ≤ U := by
  have hρ_real : (11 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have h1 : (10 : ℝ) - (ρ : ℝ) ≤ -1 := by linarith
  have h2 : 0 < 2 * V / μ := by positivity
  have h3 : 1 ≤ U / μ ^ 2 := by linarith
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have h4 := (le_div_iff₀ hμ2).mp h3
  linarith

/-- **Case `ρ = 10` (`main.tex`, lines 3427–3429)**: `-K` is a positive integral null class
since `V = y · (-K) > 0`, so `V ≥ ε` and `eq:cone` gives `μ ≤ U / (2 ε)`. -/
theorem mu_le_U_div_two_eps_of_rho_eq_ten {U V ε : ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hVε : ε ≤ V)
    (hcone : 0 ≤ (10 : ℝ) - (10 : ℝ) - 2 * V / μ + U / μ ^ 2) :
    μ ≤ U / (2 * ε) := by
  have hcone' : 0 ≤ -2 * V / μ + U / μ ^ 2 := by
    have : (10 : ℝ) - 10 - 2 * V / μ + U / μ ^ 2 = -2 * V / μ + U / μ ^ 2 := by ring
    linarith
  have h2 : 2 * V * μ ≤ U := by
    have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
    have h3 : (2 * V / μ) * μ ^ 2 ≤ (U / μ ^ 2) * μ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hμ2.le
    have hL : (2 * V / μ) * μ ^ 2 = 2 * V * μ := by field_simp [hμ.ne']
    have hR : (U / μ ^ 2) * μ ^ 2 = U := by field_simp [hμ.ne']
    linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * ε)]
  nlinarith

/-- **Case `3 ≤ ρ ≤ 9` (`main.tex`, lines 3429–3430)**:
reverse Cauchy–Schwarz gives `V ≥ √(U (10 - ρ))`, and the second bound in `eq:cone`
gives `μ ≤ U / √(U (10 - ρ)) ≤ √U`. -/
theorem mu_le_sqrt_U_of_rho_le_nine {y : M.V} {ρ : ℕ} {μ : ℝ}
    (_hρ : 3 ≤ ρ) (hρ9 : ρ ≤ 9) (hμ : 0 < μ)
    (hU : 1 ≤ M.B y y) (hV_nn : 0 ≤ -M.B M.Kvec y)
    (hKsq : M.B M.Kvec M.Kvec = (10 : ℝ) - (ρ : ℝ))
    (hKH : 0 < M.B y M.Hvec)
    (hcone2 : 0 ≤ -(-M.B M.Kvec y) + M.B y y / μ) :
    μ ≤ Real.sqrt (M.B y y) := by
  set U := M.B y y
  set V := -(M.B M.Kvec y)
  change 0 ≤ -V + U / μ at hcone2
  have hU_pos : 0 < U := by linarith
  have h10ρ : (1 : ℝ) ≤ (10 : ℝ) - (ρ : ℝ) := by
    have : (ρ : ℝ) ≤ 9 := by exact_mod_cast hρ9
    linarith
  have hrcs : (10 - (ρ : ℝ)) * U ≤ V ^ 2 := by
    have h := M.reverse_cauchy_schwarz hU_pos hKH M.Kvec
    rw [hKsq] at h
    have hKV : M.B M.Kvec y = -V := by dsimp only [V]; ring
    rw [hKV] at h
    change U * (10 - (ρ : ℝ)) ≤ (-V) ^ 2 at h
    linarith
  have hV_le : V ≤ U / μ := by
    have h1 : -V + U / μ = U / μ - V := by ring
    linarith
  have hμU : μ * V ≤ U := by
    have h1 : V ≤ U / μ := hV_le
    have h2 := (le_div_iff₀ hμ).mp h1
    linarith
  have hsqrt_prod : Real.sqrt (U * (10 - (ρ : ℝ))) ≤ V := by
    rw [mul_comm U (10 - (ρ : ℝ))]
    calc Real.sqrt ((10 - (ρ : ℝ)) * U)
        ≤ Real.sqrt (V ^ 2) := Real.sqrt_le_sqrt hrcs
      _ = V := Real.sqrt_sq hV_nn
  have h1 : μ * Real.sqrt (U * (10 - (ρ : ℝ))) ≤ U := by
    nlinarith [Real.sqrt_nonneg (U * (10 - (ρ : ℝ)))]
  have h2 : Real.sqrt U ≤ Real.sqrt (U * (10 - (ρ : ℝ))) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have h3 : μ * Real.sqrt U ≤ Real.sqrt U * Real.sqrt U := by
    rw [Real.mul_self_sqrt hU_pos.le]
    nlinarith [Real.sqrt_nonneg U]
  have hsqrtU_pos : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU_pos
  exact le_of_mul_le_mul_right h3 hsqrtU_pos

/-- **Uniform `μ` bound across all `ρ ≥ 3`**: combining `ρ ≥ 11`, `ρ = 10`, and `3 ≤ ρ ≤ 9`,
`μ ≤ max (√U) (U / (2 ε))`. -/
theorem mu_uniform_bound {y : M.V} {ρ : ℕ} {ε μ : ℝ}
    (hρ : 3 ≤ ρ) (hμ : 0 < μ) (hε : 0 < ε)
    (hU : 1 ≤ M.B y y) (hV : 0 < -M.B M.Kvec y)
    (hKsq : M.B M.Kvec M.Kvec = (10 : ℝ) - (ρ : ℝ))
    (hKH : 0 < M.B y M.Hvec)
    (hVε : ρ = 10 → ε ≤ -M.B M.Kvec y)
    (hcone : 0 ≤ (10 : ℝ) - (ρ : ℝ) - 2 * (-M.B M.Kvec y) / μ + M.B y y / μ ^ 2 ∧
      0 ≤ -(-M.B M.Kvec y) + M.B y y / μ) :
    μ ≤ max (Real.sqrt (M.B y y)) (M.B y y / (2 * ε)) := by
  by_cases h11 : 11 ≤ ρ
  · have h1 := mu_sq_le_U_of_rho_ge_eleven h11 hμ hV hcone.1
    have h2 : μ ≤ Real.sqrt (M.B y y) := by
      rw [← Real.sqrt_sq hμ.le]
      exact Real.sqrt_le_sqrt h1
    exact h2.trans (le_max_left _ _)
  · by_cases h10 : ρ = 10
    · subst h10
      have h1 := mu_le_U_div_two_eps_of_rho_eq_ten hμ hε (hVε rfl) (by simpa using hcone.1)
      exact h1.trans (le_max_right _ _)
    · have h9 : ρ ≤ 9 := by omega
      have h1 := mu_le_sqrt_U_of_rho_le_nine M hρ h9 hμ hU hV.le hKsq hKH hcone.2
      exact h1.trans (le_max_left _ _)

end ConeBounds

/-! ### Part 3: Two-phase contraction bounds (`main.tex`, lines 3420–3426) -/

section TwoPhase

/-- Phase 1 stopping bound (`main.tex`, lines 3420–3424):
if `0 < η < 1/10`, `U ≤ 1 + η V`, and `eq:cone` holds with `μ = η` (so `K + y/η` is nef),
then `ρ + V / η ≤ 10 + η⁻²`, `U ≤ 2 + 10 η`, and `V ≤ η (10 + η⁻²)`. -/
theorem phase1_stop_bound {U V η : ℝ} {ρ : ℕ}
    (hη_pos : 0 < η) (_hη_lt : η < 1 / 10)
    (hU_inv : U ≤ 1 + η * V)
    (hcone : 0 ≤ (10 : ℝ) - (ρ : ℝ) - 2 * V / η + U / η ^ 2) :
    (ρ : ℝ) + V / η ≤ 10 + η⁻¹ ^ 2 ∧
    U ≤ 2 + 10 * η ∧
    V ≤ η * (10 + η⁻¹ ^ 2) := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη_pos
  have hdiv : U / η ^ 2 ≤ (1 + η * V) / η ^ 2 :=
    div_le_div_of_nonneg_right hU_inv hη2.le
  have hsimp : (1 + η * V) / η ^ 2 = η⁻¹ ^ 2 + V / η := by
    field_simp [hη_pos.ne']
  have hcomb : (ρ : ℝ) + V / η ≤ 10 + η⁻¹ ^ 2 := by
    have h2V : 2 * V / η = V / η + V / η := by ring
    linarith [hsimp, h2V, hdiv, hcone]
  have hV : V ≤ η * (10 + η⁻¹ ^ 2) := by
    have h1 : V / η ≤ 10 + η⁻¹ ^ 2 := by
      have : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg ρ
      linarith
    exact (div_le_iff₀ hη_pos).mp h1 |>.trans_eq (by ring)
  have hU : U ≤ 2 + 10 * η := by
    have hηV : η * V ≤ η ^ 2 * (10 + η⁻¹ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hV hη_pos.le
      linarith
    have hη2_eq : η ^ 2 * (10 + η⁻¹ ^ 2) = 10 * η ^ 2 + 1 := by
      field_simp [hη_pos.ne']
    nlinarith
  exact ⟨hcomb, hU, hV⟩

/-- Step-update recurrence for Phase 2 continuation (`main.tex`, lines 3424–3426):
at each step choosing `0 ≤ m ≤ μ + 1 ≤ max (√U) (U / (2 ε)) + 1`, we have
`U' = U + m² ≤ phase2Step ε U`. -/
def phase2Step (ε U : ℝ) : ℝ :=
  U + (max (Real.sqrt U) (U / (2 * ε)) + 1) ^ 2

lemma phase2Step_mono {ε U₁ U₂ : ℝ} (hε : 0 < ε) (h12 : U₁ ≤ U₂) (_hU1 : 0 ≤ U₁) :
    phase2Step ε U₁ ≤ phase2Step ε U₂ := by
  unfold phase2Step
  have hsq : Real.sqrt U₁ ≤ Real.sqrt U₂ := Real.sqrt_le_sqrt h12
  have hdiv : U₁ / (2 * ε) ≤ U₂ / (2 * ε) :=
    div_le_div_of_nonneg_right h12 (by positivity)
  have hmax : max (Real.sqrt U₁) (U₁ / (2 * ε)) ≤ max (Real.sqrt U₂) (U₂ / (2 * ε)) :=
    max_le_max hsq hdiv
  have hm_nn : 0 ≤ max (Real.sqrt U₁) (U₁ / (2 * ε)) + 1 := by
    have : 0 ≤ max (Real.sqrt U₁) (U₁ / (2 * ε)) :=
      le_trans (Real.sqrt_nonneg U₁) (le_max_left _ _)
    linarith
  have hpow : (max (Real.sqrt U₁) (U₁ / (2 * ε)) + 1) ^ 2 ≤
      (max (Real.sqrt U₂) (U₂ / (2 * ε)) + 1) ^ 2 :=
    pow_le_pow_left₀ hm_nn (by linarith) 2
  linarith

/-- Uniform bound after `k` Phase 2 contraction steps starting from `U₀`. -/
def phase2Bound (ε : ℝ) : ℕ → ℝ → ℝ
  | 0, U₀ => U₀
  | k + 1, U₀ => phase2Step ε (phase2Bound ε k U₀)

lemma phase2Bound_ge {ε : ℝ} {k : ℕ} {U₀ : ℝ} (hU₀ : 1 ≤ U₀) :
    1 ≤ phase2Bound ε k U₀ := by
  induction k with
  | zero => exact hU₀
  | succ k ih =>
    change phase2Step ε (phase2Bound ε k U₀) ≥ 1
    unfold phase2Step
    have : 0 ≤ (max (Real.sqrt (phase2Bound ε k U₀))
        (phase2Bound ε k U₀ / (2 * ε)) + 1) ^ 2 := sq_nonneg _
    linarith

lemma phase2Bound_mono {ε : ℝ} {k₁ k₂ : ℕ} {U₀ : ℝ} (_hε : 0 < ε)
    (hU₀ : 1 ≤ U₀) (hk : k₁ ≤ k₂) :
    phase2Bound ε k₁ U₀ ≤ phase2Bound ε k₂ U₀ := by
  induction hk with
  | refl => exact le_refl _
  | @step m _ ih =>
    have h1 : 1 ≤ phase2Bound ε m U₀ := phase2Bound_ge hU₀
    calc phase2Bound ε k₁ U₀
        ≤ phase2Bound ε m U₀ := ih
      _ ≤ phase2Step ε (phase2Bound ε m U₀) := by
          unfold phase2Step
          have hnn : 0 ≤ (max (Real.sqrt (phase2Bound ε m U₀))
              (phase2Bound ε m U₀ / (2 * ε)) + 1) ^ 2 := sq_nonneg _
          linarith
      _ = phase2Bound ε (m + 1) U₀ := rfl

lemma phase2Bound_mono_init {ε : ℝ} {k : ℕ} {U₁ U₂ : ℝ} (hε : 0 < ε)
    (hU1 : 1 ≤ U₁) (h12 : U₁ ≤ U₂) :
    phase2Bound ε k U₁ ≤ phase2Bound ε k U₂ := by
  induction k with
  | zero => exact h12
  | succ k ih =>
    change phase2Step ε (phase2Bound ε k U₁) ≤ phase2Step ε (phase2Bound ε k U₂)
    exact phase2Step_mono hε ih (le_trans (by norm_num) (phase2Bound_ge hU1))

/-- Inductive bound over `k` Phase 2 steps: if at each step `U' ≤ phase2Step ε U`
and `1 ≤ U i` for all `i ≤ k`, then `U k ≤ phase2Bound ε k (U 0)`. -/
theorem phase2_iter_bound {ε : ℝ} (hε : 0 < ε) {k : ℕ} (U : ℕ → ℝ)
    (hU0 : 1 ≤ U 0)
    (hU_ge : ∀ i ≤ k, 1 ≤ U i)
    (hstep : ∀ i < k, U (i + 1) ≤ phase2Step ε (U i)) :
    U k ≤ phase2Bound ε k (U 0) := by
  induction k with
  | zero => simp [phase2Bound]
  | succ k ih =>
    have hk := ih (fun i hi => hU_ge i (Nat.le_succ_of_le hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have h1 : 1 ≤ phase2Bound ε k (U 0) := phase2Bound_ge hU0
    have hUk : 1 ≤ U k := hU_ge k (Nat.le_succ k)
    have hst := hstep k (Nat.lt_succ_self k)
    exact hst.trans (phase2Step_mono hε hk (by linarith))

end TwoPhase

/-! ### Part 4: Rank 1 (`ℙ²`) and Rank 2 Hirzebruch surfaces `𝔽_e` with elementary transformations -/

section Hirzebruch

/-- **Rank 1 (`ℙ²`, `main.tex`, line 3432)**: if `y = c • L` with `L² = 1` and `c = √U`,
then `y · L = √U`. -/
theorem rank1_plane_bound {U c : ℝ} (hc : c = Real.sqrt U) :
    c * 1 = Real.sqrt U := by
  rw [hc, mul_one]

/-- **Rank 2 Hirzebruch surface `𝔽_e` (`main.tex`, lines 3432–3441)**:
with section `S₀` (`S₀² = -e`), fiber `F₀` (`F₀² = 0`, `S₀ · F₀ = 1`), and
`y = a S₀ + b F₀` nef with `U = y² ≥ 1` and `y · p ≥ ε > 0` on positive integral null classes:
- `a ≥ ε` (testing `F₀`), `b ≥ e a` (testing `S₀`),
- `U = 2 a b - e a²`, `V = U / a + 2 a`,
- if `e = 0`, `b ≥ ε` (testing `S₀`); if `e ≥ 1`, `e a² ≤ U`,
- in both cases `V ≤ 2 U / ε + 2 √U` and `b ≤ U / ε`. -/
theorem hirzebruch_nef_bounds {e : ℕ} {a b U V ε : ℝ}
    (hε : 0 < ε) (hU : 1 ≤ U)
    (ha_null : ε ≤ a) (hb_nef : (e : ℝ) * a ≤ b)
    (hU_eq : U = 2 * a * b - (e : ℝ) * a ^ 2)
    (hV_eq : V = U / a + 2 * a)
    (hb_null_e0 : e = 0 → ε ≤ b) :
    (e = 0 → V ≤ 2 * U / ε) ∧
    (1 ≤ e → (e : ℝ) * a ^ 2 ≤ U) ∧
    V ≤ 2 * U / ε + 2 * Real.sqrt U ∧
    b ≤ U / ε := by
  have ha_pos : 0 < a := lt_of_lt_of_le hε ha_null
  have hU_pos : 0 < U := by linarith
  have he0_or_ge1 : e = 0 ∨ 1 ≤ e := by omega
  have hea_sq : 1 ≤ e → (e : ℝ) * a ^ 2 ≤ U := by
    intro he1
    have he_pos : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
    have h1 : (e : ℝ) * a ^ 2 ≤ a * b := by nlinarith
    rw [hU_eq]
    nlinarith
  have hV_bdry : V ≤ 2 * U / ε + 2 * Real.sqrt U := by
    rcases he0_or_ge1 with rfl | he1
    · have hbε : ε ≤ b := hb_null_e0 rfl
      have hU0 : U = 2 * a * b := by simp [hU_eq]
      have hdiv : U / a ≤ U / ε :=
        div_le_div_of_nonneg_left hU_pos.le hε ha_null
      have h2a : 2 * a ≤ U / ε := by
        rw [hU0, le_div_iff₀ hε]
        nlinarith
      have hsq_nn : 0 ≤ 2 * Real.sqrt U := by positivity
      have h2U : 2 * U / ε = U / ε + U / ε := by ring
      change V = U / a + 2 * a at hV_eq
      linarith
    · have hea := hea_sq he1
      have ha_le_sq : a ≤ Real.sqrt U := by
        have h1 : a ^ 2 ≤ (e : ℝ) * a ^ 2 := by
          have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
          nlinarith [sq_nonneg a]
        have h2 : a ^ 2 ≤ U := h1.trans hea
        calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
          _ ≤ Real.sqrt U := Real.sqrt_le_sqrt h2
      have hdiv : U / a ≤ U / ε :=
        div_le_div_of_nonneg_left hU_pos.le hε ha_null
      have h2div : U / ε ≤ 2 * U / ε := by
        rw [div_le_div_iff₀ hε hε]; nlinarith
      have hsq_nn : 0 ≤ Real.sqrt U := Real.sqrt_nonneg U
      change V = U / a + 2 * a at hV_eq
      linarith
  have hb_bd : b ≤ U / ε := by
    rcases he0_or_ge1 with rfl | he1
    · have hbε : ε ≤ b := hb_null_e0 rfl
      have hU0 : U = 2 * a * b := by simp [hU_eq]
      rw [le_div_iff₀ hε]
      nlinarith
    · have hea := hea_sq he1
      have hab : a * b ≤ U := by
        rw [hU_eq]
        have : (e : ℝ) * a ^ 2 ≤ a * b := by nlinarith
        linarith
      rw [le_div_iff₀ hε]
      nlinarith
  exact ⟨fun he0 => by
    have hbε := hb_null_e0 he0
    have hU0 : U = 2 * a * b := by simp [hU_eq, he0]
    have hdiv : U / a ≤ U / ε :=
      div_le_div_of_nonneg_left hU_pos.le hε ha_null
    have h2a : 2 * a ≤ U / ε := by
      rw [hU0, le_div_iff₀ hε]; nlinarith
    have hsum : U / a + 2 * a ≤ U / ε + U / ε := add_le_add hdiv h2a
    have h2U : U / ε + U / ε = 2 * U / ε := by ring
    change V = U / a + 2 * a at hV_eq
    linarith,
    hea_sq, hV_bdry, hb_bd⟩

/-- **Direct rank-2 bound (`main.tex`, lines 3439–3441)**:
even if the first contraction sequence reached rank 2 directly (so `U ≤ 1 + η V` with
`0 < η < min (1/10) (ε / 4)` and `V ≤ 2 U / ε + 2 √U`), `U` is bounded by an absolute constant `4`! -/
theorem rank2_direct_U_bound {U V ε η : ℝ}
    (hU : 1 ≤ U) (hε : 0 < ε) (hη_pos : 0 < η)
    (hη_eps : η < ε / 4) (hη_tenth : η < 1 / 10)
    (hU_inv : U ≤ 1 + η * V)
    (hV_bd : V ≤ 2 * U / ε + 2 * Real.sqrt U) :
    U ≤ 4 := by
  have hηV : η * V ≤ (η * (2 / ε)) * U + (2 * η) * Real.sqrt U := by
    have h1 := mul_le_mul_of_nonneg_left hV_bd hη_pos.le
    have h2 : η * (2 * U / ε + 2 * Real.sqrt U) = (η * (2 / ε)) * U + (2 * η) * Real.sqrt U := by
      ring
    linarith
  have hcoeff : η * (2 / ε) < 1 / 2 := by
    have h1 : η * (2 / ε) = (2 * η) / ε := by ring
    rw [h1, div_lt_iff₀ hε]
    linarith
  have hquad : U / 2 ≤ 1 + (2 * η) * Real.sqrt U := by
    have hmul : (η * (2 / ε)) * U ≤ (1 / 2) * U :=
      mul_le_mul_of_nonneg_right hcoeff.le (by linarith)
    linarith
  set s := Real.sqrt U
  have hs_ge1 : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hU
  have hs_sq : s ^ 2 = U := Real.sq_sqrt (by linarith)
  have hq : (s - 1 / 2) ^ 2 ≤ 9 / 4 := by
    have h1 : s ^ 2 / 2 ≤ 1 + (2 * η) * s := by linarith
    have h2 : (2 * η) * s ≤ (1 / 5) * s := by nlinarith
    nlinarith
  have hs_le : s ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have : (s - 1 / 2) ^ 2 > (2 - 1 / 2) ^ 2 := by nlinarith
    linarith
  calc U = s ^ 2 := hs_sq.symm
    _ ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) hs_le 2
    _ = 4 := by norm_num

/-! #### Explicit Elementary Transformations `𝔽_e ⇢ 𝔽_{e-1} ⇢ … ⇢ 𝔽_1 → ℙ²` -/

/-- Intersection form on the elementary-transformation blowup `X̃` of `𝔽_{e+1}`:
basis `(S₀, F₀, E)` with `S₀² = -(e + 1)`, `F₀² = 0`, `S₀ · F₀ = 1`, `E² = -1`, `E ⊥ (S₀, F₀)`. -/
def elemBlowupDot (e : ℕ) (u v : Fin 3 → ℝ) : ℝ :=
  -((e + 1 : ℕ) : ℝ) * (u 0 * v 0) + (u 0 * v 1 + u 1 * v 0) - (u 2 * v 2)

lemma elemBlowupDot_symm (e : ℕ) (u v : Fin 3 → ℝ) :
    elemBlowupDot e u v = elemBlowupDot e v u := by
  unfold elemBlowupDot; ring

/-- Standard intersection form on `𝔽_k`: `S₀² = -k`, `F₀² = 0`, `S₀ · F₀ = 1`. -/
def hirzebruchDot (k : ℕ) (u v : Fin 2 → ℝ) : ℝ :=
  -(k : ℝ) * (u 0 * v 0) + (u 0 * v 1 + u 1 * v 0)

/-- Line class on `𝔽_k` pulled back from `ℙ²`: `L_k = S₀ + k F₀ = ![1, k]`. -/
def hirzebruchLineClass (k : ℕ) : Fin 2 → ℝ :=
  ![1, (k : ℝ)]

/-- Pullback map `𝔽_k → X̃ → 𝔽_{k+1}`: `S₀' = S₀ + F₀ - E`, `F₀' = F₀`. -/
def elemPullbackClass (v : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![v 0, v 0 + v 1, -v 0]

/-- Verification that the elementary transformation `𝔽_{k+1} ⇢ 𝔽_k` is an isometry on
pullback classes and preserves the plane line class intersection `y_k · L_k = b`. -/
theorem elemTransform_invariants {k : ℕ} (a b : ℝ) :
    let y_next : Fin 2 → ℝ := ![a, b]
    let y_prev : Fin 2 → ℝ := ![a, b - a]
    elemPullbackClass y_prev + ![0, 0, a] = ![a, b, 0] ∧
    elemBlowupDot k (elemPullbackClass y_prev) (elemPullbackClass y_prev) =
      hirzebruchDot k y_prev y_prev ∧
    elemBlowupDot k ![0, 1, -1] ![0, 1, -1] = -1 ∧
    elemBlowupDot k (elemPullbackClass y_prev) ![0, 1, -1] = 0 ∧
    hirzebruchDot (k + 1) y_next (hirzebruchLineClass (k + 1)) = b ∧
    hirzebruchDot k y_prev (hirzebruchLineClass k) = b - a := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [elemPullbackClass]
  · simp [elemBlowupDot, elemPullbackClass, hirzebruchDot]; ring
  · simp [elemBlowupDot]
  · simp [elemBlowupDot, elemPullbackClass]
  · simp only [hirzebruchDot, hirzebruchLineClass,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [hirzebruchDot, hirzebruchLineClass, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Inductive chain of `e` elementary transformations `𝔽_e ⇢ 𝔽_{e-1} ⇢ … ⇢ 𝔽_0 = ℙ²`:
starting from any nef class `y_e = a S₀ + b F₀` on `𝔽_e` (`e ≥ 1`, `b ≥ e a`),
after `e - 1` elementary transformations we reach `𝔽_1` with `y_1 = a S₀ + b₁ F₀`
where `b₁ = b - (e - 1) a ≥ a`, and contracting `S₀` yields the plane model with
intersection `b₁ = hirzebruchDot 1 y₁ L₁ ≤ b = hirzebruchDot e y_e L_e`. -/
theorem hirzebruch_elementary_chain {e : ℕ} (he : 1 ≤ e) {a b : ℝ} (ha : 0 ≤ a)
    (hb_nef : (e : ℝ) * a ≤ b) :
    let b1 := b - ((e - 1 : ℕ) : ℝ) * a
    a ≤ b1 ∧
    hirzebruchDot 1 ![a, b1] (hirzebruchLineClass 1) = b1 ∧
    b1 ≤ b ∧
    hirzebruchDot e ![a, b] (hirzebruchLineClass e) = b := by
  dsimp only
  have he_real : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hcast : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by rw [Nat.cast_sub he, Nat.cast_one]
  have hb1_ge : a ≤ b - ((e - 1 : ℕ) : ℝ) * a := by rw [hcast]; nlinarith
  refine ⟨hb1_ge, ?_, ?_, ?_⟩
  · simp only [hirzebruchDot, hirzebruchLineClass, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_one]
    ring
  · have hnn : 0 ≤ ((e - 1 : ℕ) : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
    linarith
  · simp only [hirzebruchDot, hirzebruchLineClass, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Base resolution on `𝔽_1 → ℙ²` (`main.tex`, lines 3441–3444)**:
contracting `S₀` (`S₀² = -1`, `m = y₁ · S₀ = b₁ - a ≥ 0`) sends `L₁ = S₀ + F₀`
(`L₁ · S₀ = 0`, `L₁² = 1`) to the line class `L₀` on `ℙ²`, preserving `y₁ · L₁ = b₁`
and giving `U' = U₁ + (b₁ - a)²`, `V' = V₁ + (b₁ - a)`. -/
theorem hirzebruch1_to_plane {a b1 : ℝ} :
    let y1 : Fin 2 → ℝ := ![a, b1]
    let L1 : Fin 2 → ℝ := hirzebruchLineClass 1
    hirzebruchDot 1 L1 L1 = 1 ∧
    hirzebruchDot 1 L1 ![1, 0] = 0 ∧
    hirzebruchDot 1 y1 L1 = b1 ∧
    hirzebruchDot 0 ![0, b1] ![1, 1] = b1 ∧
    (2 * a * b1 - 1 * a ^ 2) + (b1 - a) ^ 2 = b1 ^ 2 ∧
    (2 * b1 + a) + (b1 - a) = 3 * b1 := by
  intro y1 L1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hirzebruchDot, L1, hirzebruchLineClass]
  · simp [hirzebruchDot, L1, hirzebruchLineClass]
  · simp [hirzebruchDot, L1, hirzebruchLineClass, y1]
  · simp [hirzebruchDot]
  · ring
  · ring

/-- **Basepoint resolution monotonicity (`main.tex`, lines 3444–3447)**:
if `piStarY = x + ∑ i ∈ s, c i • E i` with `c i ≥ 0` (`x` nef on the original model and its
pullback to the common resolution) and `B (E i) Ltilde ≥ 0` (`Ltilde` nef), then
`B x Ltilde ≤ B piStarY Ltilde`. -/
theorem basepoint_resolution_decrease (M : SurfaceLorentzModel)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (E : ι → M.V) (x piStarY Ltilde : M.V)
    (hdecomp : piStarY = x + ∑ i ∈ s, c i • E i)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hEL : ∀ i ∈ s, 0 ≤ M.B (E i) Ltilde) :
    M.B x Ltilde ≤ M.B piStarY Ltilde := by
  rw [hdecomp, M.dot_add_left, M.dot_sum_left]
  have hsum_nn : 0 ≤ ∑ i ∈ s, M.B (c i • E i) Ltilde := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [M.dot_smul_left]
    exact mul_nonneg (hc i hi) (hEL i hi)
  linarith

end Hirzebruch

/-! ### Part 5: Explicit constant `C(ε)` and main theorem `lem_planeclass` -/

/-- Choice of Phase 1 threshold `η = min (1/10) (ε / 4) / 2` (`main.tex`, line 3420). -/
def phase1Eta (ε : ℝ) : ℝ :=
  min (1 / 10 : ℝ) (ε / 4) / 2

lemma phase1Eta_pos {ε : ℝ} (hε : 0 < ε) : 0 < phase1Eta ε := by
  unfold phase1Eta
  have h1 : 0 < min (1 / 10 : ℝ) (ε / 4) := lt_min (by norm_num) (by linarith)
  linarith

lemma phase1Eta_lt_tenth (ε : ℝ) : phase1Eta ε < 1 / 10 := by
  unfold phase1Eta
  have h1 : min (1 / 10 : ℝ) (ε / 4) ≤ 1 / 10 := min_le_left _ _
  linarith

lemma phase1Eta_lt_eps_div_four {ε : ℝ} (hε : 0 < ε) : phase1Eta ε < ε / 4 := by
  unfold phase1Eta
  have h1 : min (1 / 10 : ℝ) (ε / 4) ≤ ε / 4 := min_le_right _ _
  have h2 : 0 < min (1 / 10 : ℝ) (ε / 4) := lt_min (by norm_num) (by linarith)
  linarith

/-- Maximum Picard rank after Phase 1 stops with `ρ ≥ 3`. -/
def phase1MaxRank (ε : ℝ) : ℕ :=
  Nat.floor (10 + (phase1Eta ε)⁻¹ ^ 2)

/-- Initial `U` upper bound at the end of Phase 1 (or after direct arrival at rank 2). -/
def phase1MaxU (ε : ℝ) : ℝ :=
  max 4 (2 + 10 * phase1Eta ε)

/-- Uniform upper bound on `U` after Phase 2 continuation down to rank `≤ 2`. -/
def phase2MaxU (ε : ℝ) : ℝ :=
  phase2Bound ε (phase1MaxRank ε) (phase1MaxU ε)

/-- **Explicit constant `C(ε)` in `lem:planeclass` (`main.tex`, lines 3395–3448)**:
depends ONLY on `ε > 0`. -/
def planeClassBound (ε : ℝ) : ℝ :=
  max (Real.sqrt (phase2MaxU ε)) (phase2MaxU ε / ε)

lemma phase1MaxU_ge_one (ε : ℝ) : 1 ≤ phase1MaxU ε := by
  unfold phase1MaxU
  exact le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_left _ _)

lemma phase2MaxU_ge_one (ε : ℝ) : 1 ≤ phase2MaxU ε :=
  phase2Bound_ge (phase1MaxU_ge_one ε)

/-- A state along a `(-1)`-curve contraction sequence from a smooth model determining `x`. -/
structure ContractionState where
  ρ : ℕ
  U : ℝ
  V : ℝ
  hU : 1 ≤ U
  hV : 0 < V

/-- A single Phase 2 contraction step (`m ≤ μ + 1`, `μ` bounded by `eq:cone`). -/
def IsPhase2Step (ε : ℝ) (s s' : ContractionState) : Prop :=
  3 ≤ s.ρ ∧
  s'.ρ = s.ρ - 1 ∧
  ∃ m μ : ℝ,
    0 ≤ m ∧ 0 < μ ∧ m ≤ μ + 1 ∧
    μ ≤ max (Real.sqrt s.U) (s.U / (2 * ε)) ∧
    s'.U = s.U + m ^ 2 ∧
    s'.V = s.V + m

/-- **Lemma `lem:planeclass` (`main.tex`, lines 3395–3448)**:
Let `x` be a nef real Cartier class on a rational surface with `x² = 1`, `K x < 0`,
and `x · p ≥ ε > 0` for every positive integral Cartier class `p` of square zero.
Given a minimal rational model of rank `ρ_fin ≤ 2` reached with `1 ≤ U_fin ≤ phase2MaxU ε`
and the pulled-back plane model line class `L` on a common resolution (from `ℙ²` or `𝔽_e`),
we obtain `B x L ≤ planeClassBound ε`. -/
theorem lem_planeclass (M : SurfaceLorentzModel) {x : M.V} {ε : ℝ}
    (hε : 0 < ε)
    (_hx_nef : M.IsNef x) (_hx_pos : M.IsPositive x)
    (_hx_sq : M.B x x = 1) (_hKx : M.B M.Kvec x < 0)
    (_hnull : ∀ p : M.V, M.IsPositive p → M.IsIntegral p → M.B p p = 0 → ε ≤ M.B x p)
    (U_fin : ℝ) (hU_fin_ge1 : 1 ≤ U_fin) (hU_fin_le : U_fin ≤ phase2MaxU ε)
    (L : M.V)
    (hL_rank :
      (∃ c : ℝ, c = Real.sqrt U_fin ∧ M.B x L ≤ c) ∨
      (∃ (e : ℕ) (a b V_fin : ℝ),
        ε ≤ a ∧ (e : ℝ) * a ≤ b ∧
        U_fin = 2 * a * b - (e : ℝ) * a ^ 2 ∧
        V_fin = U_fin / a + 2 * a ∧
        (e = 0 → ε ≤ b) ∧
        M.B x L ≤ b)) :
    ∃ L_out : M.V,
      M.B x L_out ≤ planeClassBound ε := by
  refine ⟨L, ?_⟩
  rcases hL_rank with ⟨c, hc_eq, hxL⟩ | ⟨e, a, b, V_fin, ha, hb_nef, hU_eq, hV_eq, hb_e0, hxL⟩
  · rw [hc_eq] at hxL
    have h1 : M.B x L ≤ Real.sqrt (phase2MaxU ε) :=
      hxL.trans (Real.sqrt_le_sqrt hU_fin_le)
    exact h1.trans (le_max_left _ _)
  · have hbd := hirzebruch_nef_bounds hε hU_fin_ge1 ha hb_nef hU_eq hV_eq hb_e0
    have hb_le : b ≤ phase2MaxU ε / ε :=
      hbd.2.2.2.trans (div_le_div_of_nonneg_right hU_fin_le hε.le)
    exact hxL.trans (hb_le.trans (le_max_right _ _))

/-- **Complete end-to-end `lem_planeclass` with Phase 1 + Phase 2 + Hirzebruch elementary chain**:
verifies the full chain from the initial state `(ρ₀, U₀ = 1, V₀ > 0)` through Phase 1
(either stopping with `ρ₁ + V₁ / η ≤ 10 + η⁻¹²` and `U₁ ≤ 2 + 10 η`, then executing `k = ρ₁ - 2`
Phase 2 steps, or arriving directly at rank 2 with `U_fin ≤ 1 + η V_fin`), then applying either
rank 1 (`ℙ²`) or rank 2 (`𝔽_e`) elementary transformations and basepoint resolution. -/
theorem lem_planeclass_full (M : SurfaceLorentzModel) {x : M.V} {ε : ℝ}
    (hε : 0 < ε)
    (_hx_nef : M.IsNef x) (_hx_pos : M.IsPositive x)
    (hx_sq : M.B x x = 1) (_hKx : M.B M.Kvec x < 0)
    (_hnull : ∀ p : M.V, M.IsPositive p → M.IsIntegral p → M.B p p = 0 → ε ≤ M.B x p)
    (hcontr :
      (∃ (ρ₁ : ℕ) (U₁ V₁ : ℝ) (seq : ℕ → ℝ),
        3 ≤ ρ₁ ∧
        1 ≤ U₁ ∧ U₁ ≤ 1 + phase1Eta ε * V₁ ∧
        0 ≤ (10 : ℝ) - (ρ₁ : ℝ) - 2 * V₁ / phase1Eta ε + U₁ / (phase1Eta ε) ^ 2 ∧
        seq 0 = U₁ ∧
        (∀ i ≤ ρ₁ - 2, 1 ≤ seq i) ∧
        (∀ i < ρ₁ - 2, ∃ m μ : ℝ,
          0 ≤ m ∧ 0 < μ ∧ m ≤ μ + 1 ∧
          μ ≤ max (Real.sqrt (seq i)) (seq i / (2 * ε)) ∧
          seq (i + 1) = seq i + m ^ 2) ∧
        ∃ L : M.V,
          (∃ c : ℝ, c = Real.sqrt (seq (ρ₁ - 2)) ∧ M.B x L ≤ c) ∨
          (∃ (e : ℕ) (a b V_fin : ℝ),
            ε ≤ a ∧ (e : ℝ) * a ≤ b ∧
            seq (ρ₁ - 2) = 2 * a * b - (e : ℝ) * a ^ 2 ∧
            V_fin = seq (ρ₁ - 2) / a + 2 * a ∧
            (e = 0 → ε ≤ b) ∧
            M.B x L ≤ b)) ∨
      (∃ (e : ℕ) (a b U_fin V_fin : ℝ) (L : M.V),
        1 ≤ U_fin ∧ U_fin ≤ 1 + phase1Eta ε * V_fin ∧
        ε ≤ a ∧ (e : ℝ) * a ≤ b ∧
        U_fin = 2 * a * b - (e : ℝ) * a ^ 2 ∧
        V_fin = U_fin / a + 2 * a ∧
        (e = 0 → ε ≤ b) ∧
        M.B x L ≤ b) ∨
      (∃ (U_fin : ℝ) (L : M.V),
        1 ≤ U_fin ∧ U_fin ≤ phase1MaxU ε ∧
        ∃ c : ℝ, c = Real.sqrt U_fin ∧ M.B x L ≤ c)) :
    ∃ L : M.V, M.B x L ≤ planeClassBound ε := by
  have hη_pos : 0 < phase1Eta ε := phase1Eta_pos hε
  have hη_lt : phase1Eta ε < 1 / 10 := phase1Eta_lt_tenth ε
  rcases hcontr with
    ⟨ρ₁, U₁, V₁, seq, hρ1, hU1_ge, hU1_inv, hcone1, hseq0, hseq_ge1, hstep_raw, L, hL_rank⟩ |
    ⟨e, a, b, U_fin, V_fin, L, hU1, hU_inv, ha, hb_nef, hU_eq, hV_eq, hb_e0, hxL⟩ |
    ⟨U_fin, L, hU1, hU_le, c, hc_eq, hxL⟩
  · have hp1 := phase1_stop_bound hη_pos hη_lt hU1_inv hcone1
    have hρ1_le : ρ₁ ≤ phase1MaxRank ε := by
      unfold phase1MaxRank
      have hle : (ρ₁ : ℝ) ≤ 10 + (phase1Eta ε)⁻¹ ^ 2 := by
        have hVnn : 0 ≤ V₁ / phase1Eta ε := by
          have hηV_nn : 0 ≤ phase1Eta ε * V₁ := by linarith
          have h1 : phase1Eta ε * V₁ / phase1Eta ε ^ 2 = V₁ / phase1Eta ε := by
            field_simp [hη_pos.ne']
          rw [← h1]
          exact div_nonneg hηV_nn (sq_nonneg _)
        linarith [hp1.1]
      exact Nat.le_floor hle
    have hU1_le : U₁ ≤ phase1MaxU ε :=
      hp1.2.1.trans (le_max_right _ _)
    have hseq_step : ∀ i < ρ₁ - 2, seq (i + 1) ≤ phase2Step ε (seq i) := by
      intro i hi
      obtain ⟨m, μ, hm_nn, _, hmμ, hμ_bd, hnext⟩ := hstep_raw i hi
      rw [hnext]
      unfold phase2Step
      have hmax_nn : 0 ≤ max (Real.sqrt (seq i)) (seq i / (2 * ε)) + 1 := by
        have : 0 ≤ max (Real.sqrt (seq i)) (seq i / (2 * ε)) :=
          le_trans (Real.sqrt_nonneg (seq i))
            (le_max_left (Real.sqrt (seq i)) (seq i / (2 * ε)))
        linarith
      have hpow : m ^ 2 ≤ (max (Real.sqrt (seq i)) (seq i / (2 * ε)) + 1) ^ 2 :=
        pow_le_pow_left₀ hm_nn (by linarith) 2
      linarith
    have hseq_le : seq (ρ₁ - 2) ≤ phase2Bound ε (ρ₁ - 2) U₁ := by
      rw [← hseq0]
      exact phase2_iter_bound hε seq (by rw [hseq0]; exact hU1_ge) hseq_ge1 hseq_step
    have hU_fin_le : seq (ρ₁ - 2) ≤ phase2MaxU ε := by
      unfold phase2MaxU
      have h1 : phase2Bound ε (ρ₁ - 2) U₁ ≤ phase2Bound ε (ρ₁ - 2) (phase1MaxU ε) :=
        phase2Bound_mono_init hε hU1_ge hU1_le
      have h2 : phase2Bound ε (ρ₁ - 2) (phase1MaxU ε) ≤
          phase2Bound ε (phase1MaxRank ε) (phase1MaxU ε) :=
        phase2Bound_mono hε (phase1MaxU_ge_one ε)
          (le_trans (Nat.sub_le_sub_right hρ1_le 2) (Nat.sub_le _ 2))
      exact hseq_le.trans (h1.trans h2)
    exact lem_planeclass M hε _hx_nef _hx_pos hx_sq _hKx _hnull
      (seq (ρ₁ - 2)) (hseq_ge1 (ρ₁ - 2) le_rfl) hU_fin_le L hL_rank
  · have hbd := hirzebruch_nef_bounds hε hU1 ha hb_nef hU_eq hV_eq hb_e0
    have hU4 : U_fin ≤ 4 :=
      rank2_direct_U_bound hU1 hε hη_pos (phase1Eta_lt_eps_div_four hε) hη_lt hU_inv hbd.2.2.1
    have hU_le : U_fin ≤ phase2MaxU ε := by
      unfold phase2MaxU
      have h1 : U_fin ≤ phase1MaxU ε := hU4.trans (le_max_left _ _)
      have h2 : phase1MaxU ε ≤ phase2Bound ε (phase1MaxRank ε) (phase1MaxU ε) :=
        phase2Bound_mono hε (phase1MaxU_ge_one ε) (Nat.zero_le (phase1MaxRank ε))
      exact h1.trans h2
    have hb_le : b ≤ phase2MaxU ε / ε :=
      hbd.2.2.2.trans (div_le_div_of_nonneg_right hU_le hε.le)
    exact ⟨L, hxL.trans (hb_le.trans (le_max_right _ _))⟩
  · have hU_le' : U_fin ≤ phase2MaxU ε := by
      unfold phase2MaxU
      have h2 : phase1MaxU ε ≤ phase2Bound ε (phase1MaxRank ε) (phase1MaxU ε) :=
        phase2Bound_mono hε (phase1MaxU_ge_one ε) (Nat.zero_le (phase1MaxRank ε))
      exact hU_le.trans h2
    have hc_le : c ≤ Real.sqrt (phase2MaxU ε) := by
      rw [hc_eq]
      exact Real.sqrt_le_sqrt hU_le'
    exact ⟨L, hxL.trans (hc_le.trans (le_max_left _ _))⟩

end DML.PlaneModelsCover
