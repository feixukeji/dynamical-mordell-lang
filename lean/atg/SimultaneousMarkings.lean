import PlaneClass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Simultaneous bounded plane models of the finite cover (§16.2)

Formalizes §16.2 (`main.tex`, lines 3450–3521):
- Part 1: Hyperbolic geometry on the positive unit hyperboloid `PosUnit M`
  (`hypDist M x y := arcosh (M.B x y)`): proves `isotropic_pair_dichotomy`,
  `posUnit_dot_nonneg`, `one_le_dot_of_posUnit`, symmetry `hypDist_symm`,
  triangle inequality `hypDist_triangle`, isometry preservation `pos_Hvec_of_isometry`,
  `posUnit_of_isometry`, `hypDist_isometry`, geodesic invariance `hypDist_iterate_step`,
  the hyperbolic distortion bound `pos_dot_bounds_of_hypDist_le`
  (`exp (-R) * (x · p) ≤ y · p ≤ exp R * (x · p)`), and `unit_dot_le_exp_of_hypDist_le`.
- Part 2: Isotropic (`v² = 0`) fixed-plane bound `isotropic_fixed_plane_bound`
  (`main.tex`, lines 3451–3465): for `w = u + v` fixed by isometric `γ^*`, writing
  `H = c • w + z` with `z ⊥ w`, proves `H · γ^* H ≤ c² w² - z²` uniformly.
- Part 3: Galois valuation identity `galois_val_sum_eq_prod` (`eq:average` algebraic core,
  `main.tex`, lines 3482–3492).
- Part 4: Non-isotropic (`v² > 0`) simultaneous bounds (`main.tex`, lines 3466–3520):
  `CoverDynamicsSystem`, `bSeq_K_eq_neg_three` (`K · b_n = -3`), `bSeq_gamma_inv`,
  `bSeq_sq_eq` (`b_n² = δ⁻¹ ((h^n)_* H)²`), `bSeq_dot_zSeq` (`b_n · z_n = H · z_n`),
  `bSeq_sq_eventually_pos`, `xSeq_dot_zSeq_eq`, `xSeq_dot_zSeq_bounded`,
  `hypDist_TXn_bounded`, `uniform_null_gap` (`x_n · p ≥ ε > 0` uniformly for positive
  integral isotropic `p`), and `simultaneous_bounded_markings` (`eq:boundedmarking`:
  `M.B L_n (γ^* L_n) ≤ M₀` and `M.B L_n (h^* L_n) ≤ M₁` uniformly in `n`).
-/

noncomputable section

namespace DML.PlaneModelsCover

open SurfaceLorentzModel Real Filter Topology

/-! ### Part 1: Hyperbolic geometry on the positive unit hyperboloid -/

section HyperbolicGeometry

variable (M : SurfaceLorentzModel)

/-- Positive unit hyperboloid `ℋ⁺ = { x : IsPositive M x ∧ M.B x x = 1 }`. -/
def PosUnit (x : M.V) : Prop :=
  M.IsPositive x ∧ M.B x x = 1

/-- Hyperbolic distance `cosh d(x, y) = x · y` on the positive unit hyperboloid. -/
def hypDist (x y : M.V) : ℝ :=
  arcosh (M.B x y)

/-- Orthogonal projection onto `e^⊥` relative to a positive vector `e` (`0 < B e e`). -/
def perpProj (e v : M.V) : M.V :=
  v - (M.B v e / M.B e e) • e

lemma perpProj_dot_self_zero {e : M.V} (hee : 0 < M.B e e) (v : M.V) :
    M.B (perpProj M e v) e = 0 := by
  unfold perpProj
  rw [M.dot_sub_left, M.dot_smul_left, div_mul_cancel₀ _ hee.ne', sub_self]

lemma perpProj_sq_eq {e : M.V} (hee : 0 < M.B e e) (v : M.V) :
    M.B (perpProj M e v) (perpProj M e v) = M.B v v - (M.B v e) ^ 2 / M.B e e := by
  unfold perpProj
  simp only [M.dot_sub_left, M.dot_sub_right, M.dot_smul_left, M.dot_smul_right, M.symm e v]
  field_simp [hee.ne']
  ring

/-- Two nonzero isotropic positive vectors either have strictly positive intersection
or are positive multiples of each other. -/
theorem isotropic_pair_dichotomy {u v : M.V}
    (huu : M.B u u = 0) (huH : 0 < M.B u M.Hvec)
    (hvv : M.B v v = 0) (hvH : 0 < M.B v M.Hvec) :
    0 < M.B u v ∨ ∃ c : ℝ, 0 < c ∧ u = c • v := by
  by_cases huv : M.B u v = 0
  · right
    have hrig := M.closed_positive_cone_rigidity hvv hvH (by linarith : 0 ≤ M.B u u) huH huv
    exact ⟨M.B u M.Hvec / M.B v M.Hvec, div_pos huH hvH, hrig⟩
  · left
    have hS : 0 < M.B M.Hvec M.Hvec := M.H_sq_pos
    set S := M.B M.Hvec M.Hvec
    set a := M.B u M.Hvec / S
    set b := M.B v M.Hvec / S
    have ha : 0 < a := div_pos huH hS
    have hb : 0 < b := div_pos hvH hS
    let up := perpProj M M.Hvec u
    let vp := perpProj M M.Hvec v
    have hup_H : M.B up M.Hvec = 0 := perpProj_dot_self_zero M hS u
    have hvp_H : M.B vp M.Hvec = 0 := perpProj_dot_self_zero M hS v
    have hup_sq : -M.B up up = a ^ 2 * S := by
      have h := perpProj_sq_eq M hS u
      change M.B up up = M.B u u - (M.B u M.Hvec) ^ 2 / S at h
      rw [huu, zero_sub] at h
      have hdiv : (M.B u M.Hvec) ^ 2 / S = a ^ 2 * S := by
        dsimp only [a]; field_simp [hS.ne']
      linarith
    have hvp_sq : -M.B vp vp = b ^ 2 * S := by
      have h := perpProj_sq_eq M hS v
      change M.B vp vp = M.B v v - (M.B v M.Hvec) ^ 2 / S at h
      rw [hvv, zero_sub] at h
      have hdiv : (M.B v M.Hvec) ^ 2 / S = b ^ 2 * S := by
        dsimp only [b]; field_simp [hS.ne']
      linarith
    have hdot : M.B u v = a * b * S + M.B up vp := by
      have hu_eq : u = a • M.Hvec + up := by
        dsimp only [up, perpProj]; rw [add_comm, sub_add_cancel]
      have hv_eq : v = b • M.Hvec + vp := by
        dsimp only [vp, perpProj]; rw [add_comm, sub_add_cancel]
      conv_lhs => rw [hu_eq, hv_eq]
      rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
        M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
      simp only [M.symm M.Hvec vp, hup_H, hvp_H, mul_zero, add_zero, zero_add]
      change a * (b * S) + M.B up vp = a * b * S + M.B up vp
      ring
    have hcs : (M.B up vp) ^ 2 ≤ (-M.B up up) * (-M.B vp vp) :=
      M.perp_cauchy_schwarz hS M.H_sq_pos hup_H hvp_H
    have hcs2 : (M.B up vp) ^ 2 ≤ (a * b * S) ^ 2 := by
      rw [hup_sq, hvp_sq] at hcs
      have hsq : a ^ 2 * S * (b ^ 2 * S) = (a * b * S) ^ 2 := by ring
      linarith
    have habs : |M.B up vp| ≤ a * b * S := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((M.B up vp) ^ 2)
          ≤ Real.sqrt ((a * b * S) ^ 2) := Real.sqrt_le_sqrt hcs2
        _ = a * b * S := Real.sqrt_sq (by positivity)
    have hge : -(a * b * S) ≤ M.B up vp := by
      linarith [neg_abs_le (M.B up vp), habs]
    have hne : M.B up vp ≠ -(a * b * S) := by
      intro heq; rw [heq, add_neg_cancel] at hdot; exact huv hdot
    have hgt : -(a * b * S) < M.B up vp := lt_of_le_of_ne hge hne.symm
    change M.B u v = a * b * S + M.B up vp at hdot
    linarith

/-- Every positive unit vector has strictly positive intersection with every vector in the
closed positive cone (`0 ≤ B y y`, `0 < B y H`). -/
theorem posUnit_dot_nonneg {x y : M.V} (hx : PosUnit M x)
    (hy_sq : 0 ≤ M.B y y) (hyH : 0 < M.B y M.Hvec) :
    0 ≤ M.B x y := by
  have hS : 0 < M.B M.Hvec M.Hvec := M.H_sq_pos
  set S := M.B M.Hvec M.Hvec
  set a := M.B x M.Hvec / S
  set b := M.B y M.Hvec / S
  have ha : 0 < a := div_pos hx.1.2.2 hS
  have hb : 0 < b := div_pos hyH hS
  let xp := perpProj M M.Hvec x
  let yp := perpProj M M.Hvec y
  have hxp_H : M.B xp M.Hvec = 0 := perpProj_dot_self_zero M hS x
  have hyp_H : M.B yp M.Hvec = 0 := perpProj_dot_self_zero M hS y
  have hxp_sq : -M.B xp xp = a ^ 2 * S - 1 := by
    have h := perpProj_sq_eq M hS x
    change M.B xp xp = M.B x x - (M.B x M.Hvec) ^ 2 / S at h
    rw [hx.2] at h
    have hdiv : (M.B x M.Hvec) ^ 2 / S = a ^ 2 * S := by
      dsimp only [a]; field_simp [hS.ne']
    linarith
  have hyp_sq : -M.B yp yp ≤ b ^ 2 * S := by
    have h := perpProj_sq_eq M hS y
    change M.B yp yp = M.B y y - (M.B y M.Hvec) ^ 2 / S at h
    have hdiv : (M.B y M.Hvec) ^ 2 / S = b ^ 2 * S := by
      dsimp only [b]; field_simp [hS.ne']
    linarith
  have hdot : M.B x y = a * b * S + M.B xp yp := by
    have hx_eq : x = a • M.Hvec + xp := by
      dsimp only [xp, perpProj]; rw [add_comm, sub_add_cancel]
    have hy_eq : y = b • M.Hvec + yp := by
      dsimp only [yp, perpProj]; rw [add_comm, sub_add_cancel]
    conv_lhs => rw [hx_eq, hy_eq]
    rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
      M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
    simp only [M.symm M.Hvec yp, hxp_H, hyp_H, mul_zero, add_zero, zero_add]
    change a * (b * S) + M.B xp yp = a * b * S + M.B xp yp
    ring
  have hcs : (M.B xp yp) ^ 2 ≤ (-M.B xp xp) * (-M.B yp yp) :=
    M.perp_cauchy_schwarz hS M.H_sq_pos hxp_H hyp_H
  have hyp_nn : 0 ≤ -M.B yp yp :=
    neg_nonneg.mpr (M.hodge_index_of_pos hS M.H_sq_pos hyp_H)
  have hxp_nn : 0 ≤ -M.B xp xp := by
    have hx_pos : 0 < M.B x x := by linarith [hx.2]
    have hrcs2 := M.reverse_cauchy_schwarz hx_pos hx.1.2.2 M.Hvec
    rw [hx.2, one_mul, M.symm M.Hvec x] at hrcs2
    have hdiv : 1 ≤ a ^ 2 * S := by
      have h1 : S / S ≤ (M.B x M.Hvec) ^ 2 / S := div_le_div_of_nonneg_right hrcs2 hS.le
      rw [div_self hS.ne'] at h1
      have h2 : (M.B x M.Hvec) ^ 2 / S = a ^ 2 * S := by
        dsimp only [a]; field_simp [hS.ne']
      linarith
    linarith
  have hprod_le : (-M.B xp xp) * (-M.B yp yp) ≤ (a ^ 2 * S - 1) * (b ^ 2 * S) :=
    mul_le_mul hxp_sq.le hyp_sq hyp_nn (by nlinarith)
  have hsqrt_lt : Real.sqrt ((a ^ 2 * S - 1) * (b ^ 2 * S)) < a * b * S := by
    have h1 : (a ^ 2 * S - 1) * (b ^ 2 * S) < (a * b * S) ^ 2 := by nlinarith
    calc Real.sqrt ((a ^ 2 * S - 1) * (b ^ 2 * S))
        < Real.sqrt ((a * b * S) ^ 2) := Real.sqrt_lt_sqrt (by nlinarith) h1
      _ = a * b * S := Real.sqrt_sq (by positivity)
  have habs : |M.B xp yp| ≤ Real.sqrt ((a ^ 2 * S - 1) * (b ^ 2 * S)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hcs.trans hprod_le)
  have hgt : -(a * b * S) < M.B xp yp := by
    linarith [neg_abs_le (M.B xp yp), habs, hsqrt_lt]
  change M.B x y = a * b * S + M.B xp yp at hdot
  linarith

/-- Any two positive unit vectors satisfy `1 ≤ B x y`. -/
theorem one_le_dot_of_posUnit {x y : M.V} (hx : PosUnit M x) (hy : PosUnit M y) :
    1 ≤ M.B x y := by
  have hx_pos : 0 < M.B x x := by linarith [hx.2]
  have hxH : 0 < M.B x M.Hvec := hx.1.2.2
  have hrcs := M.reverse_cauchy_schwarz hx_pos hxH y
  rw [hx.2, hy.2, one_mul, M.symm y x] at hrcs
  have hnn : 0 ≤ M.B x y := posUnit_dot_nonneg M hx (by linarith [hy.1.2.1]) hy.1.2.2
  nlinarith

/-- Symmetry of `hypDist` on `PosUnit M`. -/
theorem hypDist_symm {x y : M.V} (_hx : PosUnit M x) (_hy : PosUnit M y) :
    hypDist M x y = hypDist M y x := by
  unfold hypDist
  rw [M.symm x y]

/-- `hypDist M x x = 0` on `PosUnit M`. -/
theorem hypDist_self {x : M.V} (hx : PosUnit M x) :
    hypDist M x x = 0 := by
  unfold hypDist
  rw [hx.2, arcosh_one]

/-- **Hyperbolic triangle inequality** on `PosUnit M` (`main.tex`, line 3515):
`hypDist M x z ≤ hypDist M x y + hypDist M y z`. -/
theorem hypDist_triangle {x y z : M.V} (hx : PosUnit M x) (hy : PosUnit M y) (hz : PosUnit M z) :
    hypDist M x z ≤ hypDist M x y + hypDist M y z := by
  have hxy_ge : 1 ≤ M.B x y := one_le_dot_of_posUnit M hx hy
  have hxz_ge : 1 ≤ M.B x z := one_le_dot_of_posUnit M hx hz
  have hyz_ge : 1 ≤ M.B y z := one_le_dot_of_posUnit M hy hz
  unfold hypDist
  have hRHS_nn : 0 ≤ arcosh (M.B x y) + arcosh (M.B y z) :=
    add_nonneg (arcosh_nonneg hxy_ge) (arcosh_nonneg hyz_ge)
  have hc1 := cosh_arcosh hxy_ge
  have hs1 := sinh_arcosh hxy_ge
  have hc2 := cosh_arcosh hyz_ge
  have hs2 := sinh_arcosh hyz_ge
  set a := M.B x y
  set b := M.B x z
  set c := M.B y z
  let yp := perpProj M x y
  let zp := perpProj M x z
  have hx_pos : 0 < M.B x x := by linarith [hx.2]
  have hyp_e : M.B yp x = 0 := perpProj_dot_self_zero M hx_pos y
  have hzp_e : M.B zp x = 0 := perpProj_dot_self_zero M hx_pos z
  have hyp_sq : -M.B yp yp = a ^ 2 - 1 := by
    have h := perpProj_sq_eq M hx_pos y
    change M.B yp yp = M.B y y - (M.B y x) ^ 2 / M.B x x at h
    rw [hx.2, hy.2, div_one] at h
    have hyx : M.B y x = a := M.symm y x
    rw [hyx] at h
    linarith
  have hzp_sq : -M.B zp zp = b ^ 2 - 1 := by
    have h := perpProj_sq_eq M hx_pos z
    change M.B zp zp = M.B z z - (M.B z x) ^ 2 / M.B x x at h
    rw [hx.2, hz.2, div_one] at h
    have hzx : M.B z x = b := M.symm z x
    rw [hzx] at h
    linarith
  have hdot_exp : c = a * b + M.B yp zp := by
    have hy_eq : y = a • x + yp := by
      dsimp only [yp, perpProj, a]; rw [add_comm, M.symm x y, hx.2, div_one, sub_add_cancel]
    have hz_eq : z = b • x + zp := by
      dsimp only [zp, perpProj, b]; rw [add_comm, M.symm x z, hx.2, div_one, sub_add_cancel]
    dsimp only [c]
    conv_lhs => rw [hy_eq, hz_eq]
    rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
      M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
    simp only [M.symm x zp, hyp_e, hzp_e, hx.2, mul_zero, add_zero, zero_add]
    ring
  have hcs : (M.B yp zp) ^ 2 ≤ (-M.B yp yp) * (-M.B zp zp) :=
    M.perp_cauchy_schwarz hx_pos hx.1.2.2 hyp_e hzp_e
  have habs : M.B yp zp ≤ Real.sqrt ((-M.B yp yp) * (-M.B zp zp)) := by
    have h1 : M.B yp zp ≤ |M.B yp zp| := le_abs_self _
    have h2 : |M.B yp zp| ≤ Real.sqrt ((-M.B yp yp) * (-M.B zp zp)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    exact h1.trans h2
  have hyp_nn : 0 ≤ -M.B yp yp := by rw [hyp_sq]; nlinarith
  have hzp_nn : 0 ≤ -M.B zp zp := by rw [hzp_sq]; nlinarith
  rw [Real.sqrt_mul hyp_nn, hyp_sq, hzp_sq] at habs
  have hident : (a ^ 2 - 1) * (c ^ 2 - 1) - (a * c - b) ^ 2 =
      (a ^ 2 - 1) * (b ^ 2 - 1) - (M.B yp zp) ^ 2 := by
    rw [hdot_exp]; ring
  have hsq_le : (a * c - b) ^ 2 ≤ (a ^ 2 - 1) * (c ^ 2 - 1) := by
    have hcs' : (M.B yp zp) ^ 2 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := by
      rw [← hyp_sq, ← hzp_sq]; exact hcs
    linarith
  have habs_ac : |a * c - b| ≤ Real.sqrt (a ^ 2 - 1) * Real.sqrt (c ^ 2 - 1) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by nlinarith : 0 ≤ a ^ 2 - 1)]
    exact Real.sqrt_le_sqrt hsq_le
  have hge : -(a * c - b) ≤ Real.sqrt (a ^ 2 - 1) * Real.sqrt (c ^ 2 - 1) := by
    linarith [neg_abs_le (a * c - b), habs_ac]
  have hc1' : (Real.exp (arcosh a) + Real.exp (-arcosh a)) / 2 = a := hc1
  have hs1' : (Real.exp (arcosh a) - Real.exp (-arcosh a)) / 2 = Real.sqrt (a ^ 2 - 1) := hs1
  have hc2' : (Real.exp (arcosh c) + Real.exp (-arcosh c)) / 2 = c := hc2
  have hs2' : (Real.exp (arcosh c) - Real.exp (-arcosh c)) / 2 = Real.sqrt (c ^ 2 - 1) := hs2
  have hprod_eq : a * c + Real.sqrt (a ^ 2 - 1) * Real.sqrt (c ^ 2 - 1) =
      (Real.exp (arcosh a + arcosh c) + Real.exp (-(arcosh a + arcosh c))) / 2 := by
    rw [cosh_add_formula, mul_div_assoc, mul_div_assoc, hc1', hs1', hc2', hs2']
  have hb_le : b ≤
      (Real.exp (arcosh a + arcosh c) + Real.exp (-(arcosh a + arcosh c))) / 2 := by
    linarith
  exact (arcosh_le_iff_nonneg hxz_ge hRHS_nn).mpr hb_le

/-- Any linear isometry `T` with `0 < B (T Hvec) Hvec` preserves `0 < B x Hvec`
for every `x` in the closed positive cone (`0 ≤ B x x`, `0 < B x Hvec`). -/
theorem pos_Hvec_of_isometry {T : M.V →L[ℝ] M.V}
    (hT : ∀ u v, M.B (T u) (T v) = M.B u v)
    (hTH : 0 < M.B (T M.Hvec) M.Hvec) {x : M.V}
    (hx_sq : 0 ≤ M.B x x) (hxH : 0 < M.B x M.Hvec) :
    0 < M.B (T x) M.Hvec := by
  have hS : 0 < M.B M.Hvec M.Hvec := M.H_sq_pos
  set S := M.B M.Hvec M.Hvec
  set e₁ := T M.Hvec
  have he1_sq : M.B e₁ e₁ = S := hT M.Hvec M.Hvec
  have he1_H : 0 < M.B e₁ M.Hvec := hTH
  have he1_pos : 0 < M.B e₁ e₁ := by linarith
  set a := M.B x M.Hvec / S
  have ha_pos : 0 < a := div_pos hxH hS
  set u := T x - a • e₁
  have hu_e1 : M.B u e₁ = 0 := by
    dsimp only [u, a]
    rw [M.dot_sub_left, M.dot_smul_left, hT x M.Hvec, he1_sq, div_mul_cancel₀ _ hS.ne', sub_self]
  have hu_sq : -M.B u u ≤ a ^ 2 * S := by
    have h1 : M.B (T x) (T x) = a ^ 2 * S + M.B u u := by
      have hTx : T x = a • e₁ + u := by
        dsimp only [u]; rw [add_comm, sub_add_cancel]
      conv_lhs => rw [hTx]
      rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
        M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
      simp only [M.symm e₁ u, hu_e1, he1_sq, mul_zero, add_zero, zero_add]
      ring
    rw [hT x x] at h1
    linarith
  set s := M.B M.Hvec e₁ / S
  have hs_pos : 0 < s := div_pos (by rw [M.symm M.Hvec e₁]; exact he1_H) hS
  set v := M.Hvec - s • e₁
  have hv_e1 : M.B v e₁ = 0 := by
    dsimp only [v, s]
    rw [M.dot_sub_left, M.dot_smul_left, he1_sq, div_mul_cancel₀ _ hS.ne', sub_self]
  have hv_sq : -M.B v v = S * (s ^ 2 - 1) := by
    have h1 : M.B M.Hvec M.Hvec = s ^ 2 * S + M.B v v := by
      have hH : M.Hvec = s • e₁ + v := by
        dsimp only [v]; rw [add_comm, sub_add_cancel]
      conv_lhs => rw [hH]
      rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
        M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
      simp only [M.symm e₁ v, hv_e1, he1_sq, mul_zero, add_zero, zero_add]
      ring
    change S = s ^ 2 * S + M.B v v at h1
    linarith
  have hs_ge1 : 1 ≤ s := by
    have hneg_v : 0 ≤ -M.B v v := neg_nonneg.mpr (M.hodge_index_of_pos he1_pos he1_H hv_e1)
    have hprod : 0 ≤ S * (s ^ 2 - 1) := by linarith
    have hs2 : 0 ≤ s ^ 2 - 1 := nonneg_of_mul_nonneg_right hprod hS
    nlinarith
  have hTxH : M.B (T x) M.Hvec = a * s * S + M.B u v := by
    have hTx : T x = a • e₁ + u := by
      dsimp only [u]; rw [add_comm, sub_add_cancel]
    have hH : M.Hvec = s • e₁ + v := by
      dsimp only [v]; rw [add_comm, sub_add_cancel]
    conv_lhs => rw [hTx, hH]
    rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
      M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
    simp only [M.symm e₁ v, hu_e1, hv_e1, he1_sq, mul_zero, add_zero, zero_add]
    ring
  have hcs : (M.B u v) ^ 2 ≤ (-M.B u u) * (-M.B v v) :=
    M.perp_cauchy_schwarz he1_pos he1_H hu_e1 hv_e1
  have hcs2 : (M.B u v) ^ 2 ≤ (a ^ 2 * S) * (S * (s ^ 2 - 1)) := by
    have hnn : 0 ≤ S * (s ^ 2 - 1) := mul_nonneg hS.le (by nlinarith)
    calc (M.B u v) ^ 2 ≤ (-M.B u u) * (-M.B v v) := hcs
      _ ≤ (a ^ 2 * S) * (-M.B v v) := mul_le_mul_of_nonneg_right hu_sq (by linarith)
      _ = (a ^ 2 * S) * (S * (s ^ 2 - 1)) := by rw [hv_sq]
  have hsqrt_lt : Real.sqrt (s ^ 2 - 1) < s := by
    have h1 : s ^ 2 - 1 < s ^ 2 := by linarith
    calc Real.sqrt (s ^ 2 - 1) < Real.sqrt (s ^ 2) := Real.sqrt_lt_sqrt (by nlinarith) h1
      _ = s := Real.sqrt_sq hs_pos.le
  have huv_ge : -(a * S * Real.sqrt (s ^ 2 - 1)) ≤ M.B u v := by
    have h1 : |M.B u v| ≤ a * S * Real.sqrt (s ^ 2 - 1) := by
      have hsq_eq : (a * S * Real.sqrt (s ^ 2 - 1)) ^ 2 = (a ^ 2 * S) * (S * (s ^ 2 - 1)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
        ring
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((M.B u v) ^ 2) ≤ Real.sqrt ((a ^ 2 * S) * (S * (s ^ 2 - 1))) :=
            Real.sqrt_le_sqrt hcs2
        _ = Real.sqrt ((a * S * Real.sqrt (s ^ 2 - 1)) ^ 2) := by rw [hsq_eq]
        _ = a * S * Real.sqrt (s ^ 2 - 1) := Real.sqrt_sq (by positivity)
    have h2 : -|M.B u v| ≤ M.B u v := neg_abs_le _
    linarith
  have has_pos : 0 < a * S := mul_pos ha_pos hS
  have hprod_lt : a * S * Real.sqrt (s ^ 2 - 1) < a * S * s :=
    mul_lt_mul_of_pos_left hsqrt_lt has_pos
  have hge : 0 < a * s * S + M.B u v := by
    have : a * S * s = a * s * S := by ring
    linarith
  rwa [hTxH]

/-- Any linear isometry `T` with `0 < B (T Hvec) Hvec` preserves `PosUnit M`. -/
theorem posUnit_of_isometry {T : M.V →L[ℝ] M.V}
    (hT : ∀ u v, M.B (T u) (T v) = M.B u v)
    (hTH : 0 < M.B (T M.Hvec) M.Hvec) {x : M.V} (hx : PosUnit M x) :
    PosUnit M (T x) := by
  have hx_sq_nn : 0 ≤ M.B x x := by linarith [hx.1.2.1]
  refine ⟨⟨?_, ?_, pos_Hvec_of_isometry M hT hTH hx_sq_nn hx.1.2.2⟩, (hT x x).trans hx.2⟩
  · intro h0
    apply hx.1.1
    exact M.nondeg_of_Hvec x fun y => by rw [M.symm x y, ← hT y x, h0, M.dot_zero_right]
  · rw [hT]; exact hx_sq_nn

/-- Isometries preserving the positive cone preserve `hypDist M`. -/
theorem hypDist_isometry {T : M.V →L[ℝ] M.V}
    (hT : ∀ u v, M.B (T u) (T v) = M.B u v)
    (hTH : 0 < M.B (T M.Hvec) M.Hvec) {x y : M.V} (hx : PosUnit M x) (hy : PosUnit M y) :
    hypDist M (T x) (T y) = hypDist M x y := by
  have _ := posUnit_of_isometry M hT hTH hx
  have _ := posUnit_of_isometry M hT hTH hy
  unfold hypDist
  rw [hT x y]

/-- Geodesic invariance along iterates of an isometry `T` (`main.tex`, lines 3498–3499):
`hypDist M (T^[n] H) (T (T^[n] H)) = hypDist M H (T H)`. -/
theorem hypDist_iterate_step {T : M.V →L[ℝ] M.V}
    (hT : ∀ u v, M.B (T u) (T v) = M.B u v)
    (hTH : 0 < M.B (T M.Hvec) M.Hvec) {H : M.V} (hH : PosUnit M H) (n : ℕ) :
    hypDist M (T^[n] H) (T (T^[n] H)) = hypDist M H (T H) := by
  have hiter : ∀ k, PosUnit M (T^[k] H) := by
    intro k
    induction k with
    | zero => exact hH
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact posUnit_of_isometry M hT hTH ih
  have hcomm : ∀ k, T (T^[k] H) = T^[k] (T H) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hcomm n]
    have hTn_TH : PosUnit M (T^[n] (T H)) := by
      rw [← hcomm n]; exact posUnit_of_isometry M hT hTH (hiter n)
    have h1 : hypDist M (T (T^[n] H)) (T (T^[n] (T H))) = hypDist M (T^[n] H) (T^[n] (T H)) :=
      hypDist_isometry M hT hTH (hiter n) hTn_TH
    rw [← hcomm n] at h1 ⊢
    exact h1.trans ih

/-- **Hyperbolic distortion bound (`main.tex`, lines 3500–3502)**:
for `x, y ∈ PosUnit M` with `hypDist M x y ≤ R` and ANY vector `p` in the closed positive cone
(`0 ≤ B p p`, `0 < B p H`),
`Real.exp (-R) * M.B x p ≤ M.B y p ≤ Real.exp R * M.B x p`. -/
theorem pos_dot_bounds_of_hypDist_le {x y p : M.V}
    (hx : PosUnit M x) (hy : PosUnit M y)
    (hp_sq : 0 ≤ M.B p p) (hpH : 0 < M.B p M.Hvec)
    {R : ℝ} (hd : hypDist M x y ≤ R) :
    Real.exp (-R) * M.B x p ≤ M.B y p ∧ M.B y p ≤ Real.exp R * M.B x p := by
  have hxy_ge : 1 ≤ M.B x y := one_le_dot_of_posUnit M hx hy
  have hxp_nn : 0 ≤ M.B x p := posUnit_dot_nonneg M hx hp_sq hpH
  have hR_nn : 0 ≤ R := le_trans (arcosh_nonneg hxy_ge) hd
  set a := M.B x y
  have hd_a : arcosh a ≤ R := hd
  let yp := perpProj M x y
  let p_p := perpProj M x p
  have hx_pos : 0 < M.B x x := by linarith [hx.2]
  have hyp_e : M.B yp x = 0 := perpProj_dot_self_zero M hx_pos y
  have hpp_e : M.B p_p x = 0 := perpProj_dot_self_zero M hx_pos p
  have hyp_sq : -M.B yp yp = a ^ 2 - 1 := by
    have h := perpProj_sq_eq M hx_pos y
    change M.B yp yp = M.B y y - (M.B y x) ^ 2 / M.B x x at h
    rw [hx.2, hy.2, div_one] at h
    have hyx : M.B y x = a := M.symm y x
    rw [hyx] at h
    linarith
  have hpp_sq : -M.B p_p p_p ≤ (M.B x p) ^ 2 := by
    have h := perpProj_sq_eq M hx_pos p
    change M.B p_p p_p = M.B p p - (M.B p x) ^ 2 / M.B x x at h
    rw [hx.2, div_one] at h
    have hpx : M.B p x = M.B x p := M.symm p x
    rw [hpx] at h
    nlinarith
  have hdot_exp : M.B y p = a * M.B x p + M.B yp p_p := by
    have hy_eq : y = a • x + yp := by
      dsimp only [yp, perpProj, a]; rw [add_comm, M.symm x y, hx.2, div_one, sub_add_cancel]
    have hp_eq : p = M.B x p • x + p_p := by
      dsimp only [p_p, perpProj]; rw [add_comm, M.symm x p, hx.2, div_one, sub_add_cancel]
    conv_lhs => rw [hy_eq, hp_eq]
    rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
      M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
    simp only [M.symm x p_p, hyp_e, hpp_e, hx.2, mul_zero, add_zero, zero_add]
    ring
  have hcs : (M.B yp p_p) ^ 2 ≤ (-M.B yp yp) * (-M.B p_p p_p) :=
    M.perp_cauchy_schwarz hx_pos hx.1.2.2 hyp_e hpp_e
  have hcs2 : (M.B yp p_p) ^ 2 ≤ (a ^ 2 - 1) * (M.B x p) ^ 2 := by
    rw [hyp_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hpp_sq (by nlinarith))
  have habs : |M.B yp p_p| ≤ Real.sqrt (a ^ 2 - 1) * M.B x p := by
    have hsq_eq : (Real.sqrt (a ^ 2 - 1) * M.B x p) ^ 2 = (a ^ 2 - 1) * (M.B x p) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((M.B yp p_p) ^ 2)
        ≤ Real.sqrt ((a ^ 2 - 1) * (M.B x p) ^ 2) := Real.sqrt_le_sqrt hcs2
      _ = Real.sqrt ((Real.sqrt (a ^ 2 - 1) * M.B x p) ^ 2) := by rw [hsq_eq]
      _ = Real.sqrt (a ^ 2 - 1) * M.B x p := Real.sqrt_sq (by positivity)
  have hcos_a : (Real.exp (arcosh a) + Real.exp (-arcosh a)) / 2 = a := cosh_arcosh hxy_ge
  have hsin_a : (Real.exp (arcosh a) - Real.exp (-arcosh a)) / 2 = Real.sqrt (a ^ 2 - 1) :=
    sinh_arcosh hxy_ge
  have hsub_eq : a - Real.sqrt (a ^ 2 - 1) = Real.exp (-arcosh a) := by linarith
  have hadd_eq : a + Real.sqrt (a ^ 2 - 1) = Real.exp (arcosh a) := by linarith
  have hge_neg := neg_abs_le (M.B yp p_p)
  have hle_abs := le_abs_self (M.B yp p_p)
  constructor
  · have hexp_ge : Real.exp (-R) ≤ a - Real.sqrt (a ^ 2 - 1) := by
      rw [hsub_eq]
      exact Real.exp_le_exp.mpr (neg_le_neg hd_a)
    have hmul : Real.exp (-R) * M.B x p ≤ (a - Real.sqrt (a ^ 2 - 1)) * M.B x p :=
      mul_le_mul_of_nonneg_right hexp_ge hxp_nn
    linarith
  · have hexp_le : a + Real.sqrt (a ^ 2 - 1) ≤ Real.exp R := by
      rw [hadd_eq]
      exact Real.exp_le_exp.mpr hd_a
    have hmul : (a + Real.sqrt (a ^ 2 - 1)) * M.B x p ≤ Real.exp R * M.B x p :=
      mul_le_mul_of_nonneg_right hexp_le hxp_nn
    linarith

/-- For `x, y ∈ PosUnit M` with `hypDist M x y ≤ R`, `M.B x y ≤ Real.exp R`. -/
theorem unit_dot_le_exp_of_hypDist_le {x y : M.V}
    (hx : PosUnit M x) (hy : PosUnit M y) {R : ℝ} (hd : hypDist M x y ≤ R) :
    M.B x y ≤ Real.exp R := by
  have hxy_ge : 1 ≤ M.B x y := one_le_dot_of_posUnit M hx hy
  have hR_nn : 0 ≤ R := le_trans (arcosh_nonneg hxy_ge) hd
  have h1 := (arcosh_le_iff_nonneg hxy_ge hR_nn).mp hd
  have h2 : Real.exp (-R) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith)
  linarith

end HyperbolicGeometry

/-! ### Part 2: Isotropic (`v² = 0`) fixed-plane bound (`main.tex`, lines 3451–3465) -/

section IsotropicCase

variable (M : SurfaceLorentzModel)

/-- **Isotropic fixed-plane bound (`main.tex`, lines 3451–3465)**:
if `u, v` are positive isotropic (`u² = v² = 0`, `u · v > 0`), their sum `w = u + v` has
`w² = 2 (u · v) > 0`. For ANY fixed plane model line class `H`, writing `c = (H · w) / w²`
and `z = H - c • w` (`z ⊥ w`), any isometric `γ^*` fixing `w` satisfies
`H · γ^* H ≤ c² w² - z²`. -/
theorem isotropic_fixed_plane_bound {u v H : M.V} {γStar : M.V →L[ℝ] M.V}
    (huu : M.B u u = 0) (hvv : M.B v v = 0) (huv : 0 < M.B u v)
    (hwH : 0 < M.B (u + v) M.Hvec)
    (hγ_iso : ∀ a b, M.B (γStar a) (γStar b) = M.B a b)
    (hγ_w : γStar (u + v) = u + v) :
    let w := u + v
    let c := M.B H w / M.B w w
    let z := H - c • w
    M.B H (γStar H) ≤ c ^ 2 * M.B w w - M.B z z := by
  intro w c z
  have hw_sq : M.B w w = 2 * M.B u v := by
    dsimp only [w]
    simp only [M.dot_add_left, M.dot_add_right, huu, hvv, M.symm v u]
    ring
  have hw_pos : 0 < M.B w w := by linarith
  have hzw : M.B z w = 0 := by
    dsimp only [z, c]
    rw [M.dot_sub_left, M.dot_smul_left, div_mul_cancel₀ _ hw_pos.ne', sub_self]
  have hγz_w : M.B (γStar z) w = 0 := by
    have h1 : M.B (γStar z) (γStar w) = M.B z w := hγ_iso z w
    rw [hγ_w] at h1
    exact h1.trans hzw
  have hH_γH : M.B H (γStar H) = c ^ 2 * M.B w w + M.B z (γStar z) := by
    have hH_eq : H = c • w + z := by dsimp only [z]; rw [add_comm, sub_add_cancel]
    have hγH_eq : γStar H = c • w + γStar z := by
      have hgw : γStar w = w := hγ_w
      have h1 : γStar z = γStar H - c • w := by
        dsimp only [z]; rw [map_sub, map_smul, hgw]
      rw [h1, add_sub_cancel]
    conv_lhs => rw [hγH_eq, hH_eq]
    rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
      M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
    have hgz_w' : M.B w (γStar z) = 0 := by rw [M.symm w (γStar z)]; exact hγz_w
    rw [hzw, hgz_w']
    ring
  have hcs : (M.B z (γStar z)) ^ 2 ≤ (-M.B z z) * (-M.B (γStar z) (γStar z)) :=
    M.perp_cauchy_schwarz hw_pos hwH hzw hγz_w
  rw [hγ_iso z z] at hcs
  have hz_neg : 0 ≤ -M.B z z := neg_nonneg.mpr (M.hodge_index_of_pos hw_pos hwH hzw)
  have hsq : (M.B z (γStar z)) ^ 2 ≤ (-M.B z z) ^ 2 := by
    have : (-M.B z z) * (-M.B z z) = (-M.B z z) ^ 2 := by ring
    linarith
  have hdot_le : M.B z (γStar z) ≤ -M.B z z := by
    have h1 : M.B z (γStar z) ≤ |M.B z (γStar z)| := le_abs_self _
    have h2 : |M.B z (γStar z)| ≤ -M.B z z := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((M.B z (γStar z)) ^ 2) ≤ Real.sqrt ((-M.B z z) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = -M.B z z := Real.sqrt_sq hz_neg
    exact h1.trans h2
  linarith

end IsotropicCase

/-! ### Part 3: Galois valuation identity (`eq:average` algebraic core, lines 3482–3492) -/

section GaloisAverage

/-- **Galois valuation-sum = norm identity (`eq:average`, `main.tex`, lines 3482–3492)**:
for a finite group `G` acting on a commutative monoid `L` with homomorphism `w : L →* Multiplicative ℤ`,
the valuation of the `G`-orbit product equals the sum of valuations over `γ ∈ G`. -/
theorem galois_val_sum_eq_prod {G L : Type*} [Fintype G] [Monoid G] [CommMonoid L]
    [MulAction G L] (w : L →* Multiplicative ℤ) (N : L → L)
    (hN : ∀ x : L, N x = ∏ γ : G, γ • x) (x : L) :
    (w (N x)).toAdd = ∑ γ : G, (w (γ • x)).toAdd := by
  classical
  rw [hN x]
  have hprod : ∀ s : Finset G,
      (w (∏ γ ∈ s, γ • x)).toAdd = ∑ γ ∈ s, (w (γ • x)).toAdd := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul, toAdd_mul, ih]
  exact hprod Finset.univ

end GaloisAverage

/-! ### Part 4: Non-isotropic (`v² > 0`) simultaneous bounds (`main.tex`, lines 3466–3520) -/

section NonIsotropicSimultaneous

/-- Dynamics and finite deck-group data on the rational cover surface `M` (`main.tex`, §16.2). -/
structure CoverDynamicsSystem (M : SurfaceLorentzModel) (δ : ℕ) (H : M.V) where
  hδ : 1 < δ
  hH_unit : PosUnit M H
  hH_K : M.B M.Kvec H = -3
  Γ : ℕ → Type
  [fintypeΓ : ∀ n, Fintype (Γ n)]
  [groupΓ : ∀ n, Group (Γ n)]
  hγ_card : ∀ n, Fintype.card (Γ n) = δ ^ n
  γAct : ∀ n, Γ n → (M.V →L[ℝ] M.V)
  hγ_iso : ∀ n g a b, M.B (γAct n g a) (γAct n g b) = M.B a b
  hγ_pos : ∀ n g, 0 < M.B (γAct n g M.Hvec) M.Hvec
  hγ_mul : ∀ n g₁ g₂ a, γAct n (g₁ * g₂) a = γAct n g₁ (γAct n g₂ a)
  hγ_one : ∀ n a, γAct n 1 a = a
  hStar : M.V →L[ℝ] M.V
  hPush : M.V →L[ℝ] M.V
  hPush_hStar : ∀ a, hPush (hStar a) = (δ : ℝ) • a
  hStar_adj : ∀ a b, M.B (hStar a) b = M.B a (hPush b)
  hStar_iso : ∀ a b, M.B (hStar a) (hStar b) = (δ : ℝ) * M.B a b
  hPush_iso : ∀ a b, M.B (hPush a) (hPush b) = (δ : ℝ) * M.B a b
  hStar_pos_Hvec : 0 < M.B (hStar M.Hvec) M.Hvec
  eq_average : ∀ n, (hStar^[n]) (hPush^[n] H) = ∑ g : Γ n, γAct n g H
  hK_γH : ∀ n g, M.B M.Kvec (γAct n g H) = -3
  hStar_int_pres : ∀ p : M.V, M.IsIntegral p → M.IsIntegral (hStar p)
  u : M.V
  v : M.V
  hu_pos : M.IsPositive u
  hu_sq : M.B u u = 0
  hv_pos : M.IsPositive v
  hv_sq_pos : 0 < M.B v v
  hStar_u : hStar u = (δ : ℝ) • u
  hPush_v : hPush v = (δ : ℝ) • v
  hHu_pos : 0 < M.B H u
  hu_not_cartier : ∀ p : M.V, M.IsIntegral p → p ≠ 0 → ¬ ∃ c : ℝ, 0 < c ∧ u = c • p
  hBFJ_push_pair : ∀ a : M.V,
    Tendsto (fun n : ℕ => ((δ : ℝ) ^ n)⁻¹ * M.B (hPush^[n] H) a) atTop (nhds (M.B H u * M.B v a))
  hbSq_asymp : ∀ (bSeq : ℕ → M.V),
    (∀ n, bSeq n = ((δ : ℝ) ^ n)⁻¹ • ∑ g : Γ n, γAct n g H) →
    Tendsto (fun n : ℕ => M.B (bSeq n) (bSeq n) / (δ : ℝ) ^ n)
      atTop (nhds ((M.B H u) ^ 2 * M.B v v))

attribute [instance] CoverDynamicsSystem.fintypeΓ CoverDynamicsSystem.groupΓ

namespace CoverDynamicsSystem

variable {M : SurfaceLorentzModel} {δ : ℕ} {H : M.V}

lemma δ_pos_real (S : CoverDynamicsSystem M δ H) : (0 : ℝ) < (δ : ℝ) := by
  have : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast S.hδ
  linarith

lemma δ_gt_one_real (S : CoverDynamicsSystem M δ H) : (1 : ℝ) < (δ : ℝ) := by
  exact_mod_cast S.hδ

lemma sqrt_δ_pos (S : CoverDynamicsSystem M δ H) : 0 < Real.sqrt (δ : ℝ) :=
  Real.sqrt_pos.mpr (δ_pos_real S)

variable (S : CoverDynamicsSystem M δ H)

/-- Normalized pullback `T = δ^(-1/2) • h^*` (`main.tex`, line 3497). -/
def T : M.V →L[ℝ] M.V :=
  (Real.sqrt (δ : ℝ))⁻¹ • S.hStar

lemma T_apply (a : M.V) : S.T a = (Real.sqrt (δ : ℝ))⁻¹ • S.hStar a := rfl

lemma T_iso (a b : M.V) : M.B (S.T a) (S.T b) = M.B a b := by
  rw [S.T_apply, S.T_apply, M.dot_smul_left, M.dot_smul_right, S.hStar_iso a b]
  have hsq : (Real.sqrt (δ : ℝ)) ^ 2 = (δ : ℝ) := Real.sq_sqrt S.δ_pos_real.le
  have hne : Real.sqrt (δ : ℝ) ≠ 0 := S.sqrt_δ_pos.ne'
  have h1 : (Real.sqrt (δ : ℝ))⁻¹ * (Real.sqrt (δ : ℝ))⁻¹ *
      ((Real.sqrt (δ : ℝ)) ^ 2) = 1 := by
    rw [sq]; field_simp [hne]
  calc (Real.sqrt (δ : ℝ))⁻¹ * ((Real.sqrt (δ : ℝ))⁻¹ * ((δ : ℝ) * M.B a b))
      = ((Real.sqrt (δ : ℝ))⁻¹ * (Real.sqrt (δ : ℝ))⁻¹) *
          ((Real.sqrt (δ : ℝ)) ^ 2 * M.B a b) := by rw [hsq]; ring
    _ = ((Real.sqrt (δ : ℝ))⁻¹ * (Real.sqrt (δ : ℝ))⁻¹ *
          (Real.sqrt (δ : ℝ)) ^ 2) * M.B a b := by ring
    _ = M.B a b := by rw [h1, one_mul]

lemma T_Hvec_pos : 0 < M.B (S.T M.Hvec) M.Hvec := by
  rw [S.T_apply, M.dot_smul_left]
  exact mul_pos (inv_pos.mpr S.sqrt_δ_pos) S.hStar_pos_Hvec

lemma T_iterate_apply (n : ℕ) (a : M.V) :
    S.T^[n] a = ((Real.sqrt (δ : ℝ))⁻¹ ^ n) • (S.hStar^[n] a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      S.T_apply, map_smul, smul_smul, pow_succ']

/-- `z_n = δ^(-n/2) (h^n)^* H = T^[n] H` (`main.tex`, line 3468). -/
def zSeq (n : ℕ) : M.V :=
  S.T^[n] H

lemma zSeq_eq_smul (n : ℕ) :
    S.zSeq n = ((Real.sqrt (δ : ℝ))⁻¹ ^ n) • (S.hStar^[n] H) :=
  S.T_iterate_apply n H

lemma zSeq_posUnit (n : ℕ) : PosUnit M (S.zSeq n) := by
  induction n with
  | zero => exact S.hH_unit
  | succ n ih =>
    unfold zSeq
    rw [Function.iterate_succ_apply']
    exact posUnit_of_isometry M S.T_iso S.T_Hvec_pos ih

lemma T_zSeq (n : ℕ) : S.T (S.zSeq n) = S.zSeq (n + 1) := by
  unfold zSeq
  rw [Function.iterate_succ_apply']

lemma hypDist_zSeq_T_zSeq (n : ℕ) :
    hypDist M (S.zSeq n) (S.T (S.zSeq n)) = hypDist M H (S.T H) :=
  hypDist_iterate_step M S.T_iso S.T_Hvec_pos S.hH_unit n

/-- `b_n = δ^(-n) ∑_{γ ∈ Γ_n} γ^* H` (`main.tex`, line 3469). -/
def bSeq (n : ℕ) : M.V :=
  ((δ : ℝ) ^ n)⁻¹ • ∑ g : S.Γ n, S.γAct n g H

lemma bSeq_eq_average (n : ℕ) :
    S.bSeq n = ((δ : ℝ) ^ n)⁻¹ • (S.hStar^[n]) (S.hPush^[n] H) := by
  unfold bSeq
  rw [S.eq_average n]

/-- **`K · b_n = -3` (`main.tex`, line 3473)**: each summand is a line class with `K · γ^* H = -3`. -/
theorem bSeq_K_eq_neg_three (n : ℕ) :
    M.B M.Kvec (S.bSeq n) = -3 := by
  unfold bSeq
  rw [M.dot_smul_right, M.dot_sum_right]
  have hsum : ∑ g : S.Γ n, M.B M.Kvec (S.γAct n g H) = ∑ _g : S.Γ n, (-3 : ℝ) :=
    Finset.sum_congr rfl fun g _ => S.hK_γH n g
  rw [hsum, Finset.sum_const, Finset.card_univ, S.hγ_card n, nsmul_eq_mul]
  have hδne : ((δ : ℝ) ^ n) ≠ 0 := pow_ne_zero n S.δ_pos_real.ne'
  push_cast
  field_simp [hδne]

/-- **`Γ_n`-invariance of `b_n` (`main.tex`, line 3473)**:
`γ^* b_n = b_n` for every `γ ∈ Γ_n`. -/
theorem bSeq_gamma_inv (n : ℕ) (g₀ : S.Γ n) :
    S.γAct n g₀ (S.bSeq n) = S.bSeq n := by
  unfold bSeq
  rw [map_smul, map_sum]
  congr 1
  have hcomm : ∀ g : S.Γ n, S.γAct n g₀ (S.γAct n g H) = S.γAct n (g₀ * g) H :=
    fun g => (S.hγ_mul n g₀ g H).symm
  simp_rw [hcomm]
  exact Equiv.sum_comp (Equiv.mulLeft g₀) (fun g => S.γAct n g H)

/-- **`Γ_n`-invariance of `z_n` (`main.tex`, line 3473)**. -/
theorem zSeq_gamma_inv (n : ℕ) (g₀ : S.Γ n)
    (hfix : S.γAct n g₀ (S.hStar^[n] H) = S.hStar^[n] H) :
    S.γAct n g₀ (S.zSeq n) = S.zSeq n := by
  rw [S.zSeq_eq_smul, map_smul, hfix]

/-- **`b_n² = δ^(-n) ((h^n)_* H)²` (`eq:average`, line 3478)**. -/
theorem bSeq_sq_eq (n : ℕ) :
    M.B (S.bSeq n) (S.bSeq n) = ((δ : ℝ) ^ n)⁻¹ * M.B (S.hPush^[n] H) (S.hPush^[n] H) := by
  rw [S.bSeq_eq_average, M.dot_smul_left, M.dot_smul_right]
  have hiter_adj : ∀ k (a b : M.V),
      M.B (S.hStar^[k] a) (S.hStar^[k] b) = ((δ : ℝ) ^ k) * M.B a b := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.hStar_iso, ih, pow_succ']
      ring
  have hadj_n : M.B (S.hStar^[n] (S.hPush^[n] H)) (S.hStar^[n] (S.hPush^[n] H)) =
      ((δ : ℝ) ^ n) * M.B (S.hPush^[n] H) (S.hPush^[n] H) :=
    hiter_adj n (S.hPush^[n] H) (S.hPush^[n] H)
  rw [hadj_n]
  have hδne : ((δ : ℝ) ^ n) ≠ 0 := pow_ne_zero n S.δ_pos_real.ne'
  field_simp [hδne]

/-- **`b_n · z_n = H · z_n` (`eq:average`, line 3479)** whenever `z_n` is `Γ_n`-invariant. -/
theorem bSeq_dot_zSeq (n : ℕ) (hfix : ∀ g : S.Γ n, S.γAct n g (S.zSeq n) = S.zSeq n) :
    M.B (S.bSeq n) (S.zSeq n) = M.B H (S.zSeq n) := by
  unfold bSeq
  rw [M.dot_smul_left, M.dot_sum_left]
  have hsum : ∑ g : S.Γ n, M.B (S.γAct n g H) (S.zSeq n) =
      ∑ _g : S.Γ n, M.B H (S.zSeq n) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    calc M.B (S.γAct n g H) (S.zSeq n)
        = M.B (S.γAct n g H) (S.γAct n g (S.zSeq n)) := by rw [hfix g]
      _ = M.B H (S.zSeq n) := S.hγ_iso n g H (S.zSeq n)
  rw [hsum, Finset.sum_const, Finset.card_univ, S.hγ_card n, nsmul_eq_mul]
  have hδne : ((δ : ℝ) ^ n) ≠ 0 := pow_ne_zero n S.δ_pos_real.ne'
  push_cast
  field_simp [hδne]

/-- **`H · z_n = δ^(-n/2) (h^n)_* H · H = δ^(-n) (√δ)^n ((h^n)_* H · H)`**. -/
lemma H_dot_zSeq_eq (n : ℕ) :
    M.B H (S.zSeq n) =
      ((δ : ℝ) ^ n)⁻¹ * (Real.sqrt (δ : ℝ) ^ n * M.B (S.hPush^[n] H) H) := by
  rw [S.zSeq_eq_smul, M.dot_smul_right]
  have hadj : ∀ k (a b : M.V), M.B (S.hStar^[k] a) b = M.B a (S.hPush^[k] b) := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [Function.iterate_succ_apply' S.hStar k a,
        Function.iterate_succ_apply S.hPush k b,
        S.hStar_adj, ih]
  have hHH : M.B H (S.hStar^[n] H) = M.B (S.hPush^[n] H) H := by
    rw [M.symm H (S.hStar^[n] H), hadj n H H, M.symm H (S.hPush^[n] H)]
  rw [hHH]
  have hsq : (Real.sqrt (δ : ℝ)) ^ 2 = (δ : ℝ) := Real.sq_sqrt S.δ_pos_real.le
  have hpow : ((Real.sqrt (δ : ℝ)) ^ n) ^ 2 = (δ : ℝ) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, hsq]
  rw [← hpow, ← mul_assoc, sq, mul_inv, inv_pow,
    mul_assoc (Real.sqrt (δ : ℝ) ^ n)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero n S.sqrt_δ_pos.ne'), mul_one]

/-- Normalized class `x_n = b_n / √(b_n²)` (`main.tex`, line 3470). -/
def xSeq (n : ℕ) : M.V :=
  (Real.sqrt (M.B (S.bSeq n) (S.bSeq n)))⁻¹ • S.bSeq n

lemma Hu_dot_vv_pos : 0 < (M.B H S.u) ^ 2 * M.B S.v S.v :=
  mul_pos (sq_pos_of_pos S.hHu_pos) S.hv_sq_pos

lemma bSeq_sq_div_pow_pos :
    ∀ᶠ n : ℕ in atTop, 0 < M.B (S.bSeq n) (S.bSeq n) / (δ : ℝ) ^ n := by
  have hlim := S.hbSq_asymp S.bSeq (fun _ => rfl)
  exact hlim.eventually (Ioi_mem_nhds S.Hu_dot_vv_pos)

lemma bSeq_sq_eventually_pos :
    ∀ᶠ n : ℕ in atTop, 0 < M.B (S.bSeq n) (S.bSeq n) := by
  filter_upwards [S.bSeq_sq_div_pow_pos] with n hn
  have hpow : 0 < (δ : ℝ) ^ n := pow_pos S.δ_pos_real n
  exact (div_pos_iff_of_pos_right hpow).mp hn

lemma sqrt_bSeq_sq_div_pow_tendsto (hb_nn : ∀ n, 0 ≤ M.B (S.bSeq n) (S.bSeq n)) :
    Tendsto (fun n : ℕ => Real.sqrt (M.B (S.bSeq n) (S.bSeq n)) / Real.sqrt ((δ : ℝ) ^ n))
      atTop (nhds (Real.sqrt ((M.B H S.u) ^ 2 * M.B S.v S.v))) := by
  have hlim := S.hbSq_asymp S.bSeq (fun _ => rfl)
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (M.B (S.bSeq n) (S.bSeq n) / (δ : ℝ) ^ n))
      atTop (nhds (Real.sqrt ((M.B H S.u) ^ 2 * M.B S.v S.v))) :=
    (Real.continuous_sqrt.tendsto _).comp hlim
  refine hsqrt.congr fun n => ?_
  exact Real.sqrt_div (hb_nn n) ((δ : ℝ) ^ n)

lemma xSeq_posUnit {n : ℕ} (hb_pos : 0 < M.B (S.bSeq n) (S.bSeq n))
    (hb_H : 0 < M.B (S.bSeq n) M.Hvec) : PosUnit M (S.xSeq n) := by
  have hsq_pos : 0 < Real.sqrt (M.B (S.bSeq n) (S.bSeq n)) := Real.sqrt_pos.mpr hb_pos
  have hsq_eq : (Real.sqrt (M.B (S.bSeq n) (S.bSeq n)))⁻¹ *
      ((Real.sqrt (M.B (S.bSeq n) (S.bSeq n)))⁻¹ * M.B (S.bSeq n) (S.bSeq n)) = 1 := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hb_pos.le, inv_mul_cancel₀ hb_pos.ne']
  refine ⟨⟨smul_ne_zero (inv_ne_zero hsq_pos.ne') (by
    intro h0; rw [h0, M.dot_zero_left] at hb_H; linarith), ?_, ?_⟩, ?_⟩
  · unfold xSeq; rw [M.dot_smul_left, M.dot_smul_right, hsq_eq]; norm_num
  · unfold xSeq; rw [M.dot_smul_left]; exact mul_pos (inv_pos.mpr hsq_pos) hb_H
  · unfold xSeq; rw [M.dot_smul_left, M.dot_smul_right]; exact hsq_eq

lemma xSeq_gamma_inv (n : ℕ) (g₀ : S.Γ n) :
    S.γAct n g₀ (S.xSeq n) = S.xSeq n := by
  unfold xSeq
  rw [map_smul, S.bSeq_gamma_inv n g₀]

lemma xSeq_K_neg {n : ℕ} (hb_pos : 0 < M.B (S.bSeq n) (S.bSeq n)) :
    M.B M.Kvec (S.xSeq n) < 0 := by
  unfold xSeq
  rw [M.dot_smul_right, S.bSeq_K_eq_neg_three n]
  have hsq_pos : 0 < Real.sqrt (M.B (S.bSeq n) (S.bSeq n)) := Real.sqrt_pos.mpr hb_pos
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hsq_pos) (by norm_num)

/-- **`x_n · z_n = (H · z_n) / √(b_n²)` (`eq:average`, line 3479)**. -/
theorem xSeq_dot_zSeq_eq {n : ℕ}
    (hfix : ∀ g : S.Γ n, S.γAct n g (S.zSeq n) = S.zSeq n) :
    M.B (S.xSeq n) (S.zSeq n) = M.B H (S.zSeq n) / Real.sqrt (M.B (S.bSeq n) (S.bSeq n)) := by
  unfold xSeq
  rw [M.dot_smul_left, S.bSeq_dot_zSeq n hfix, div_eq_inv_mul]

/-- **`x_n · z_n = O(1)` (`eq:average`, line 3479)**:
whenever `b_n² ≥ 0` for all `n` and `x_n · z_n` converges to `v · H / √(v²)`,
there exists a uniform bound `M_z ≥ 1` holding for all `n` where `0 < b_n²`. -/
theorem xSeq_dot_zSeq_bounded
    (hb_nn : ∀ n, 0 ≤ M.B (S.bSeq n) (S.bSeq n))
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n) :
    ∃ M_z : ℝ, 1 ≤ M_z ∧
      ∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) →
        M.B (S.xSeq n) (S.zSeq n) ≤ M_z := by
  have h1 : Tendsto (fun n : ℕ => M.B (S.xSeq n) (S.zSeq n)) atTop
      (nhds (M.B S.v H / Real.sqrt (M.B S.v S.v))) := by
    have hnum : Tendsto (fun n : ℕ => ((δ : ℝ) ^ n)⁻¹ * M.B (S.hPush^[n] H) H) atTop
        (nhds (M.B H S.u * M.B S.v H)) := S.hBFJ_push_pair H
    have hden : Tendsto (fun n : ℕ => Real.sqrt (M.B (S.bSeq n) (S.bSeq n)) /
        Real.sqrt ((δ : ℝ) ^ n)) atTop
        (nhds (Real.sqrt ((M.B H S.u) ^ 2 * M.B S.v S.v))) :=
      S.sqrt_bSeq_sq_div_pow_tendsto hb_nn
    have hL_pos : 0 < Real.sqrt ((M.B H S.u) ^ 2 * M.B S.v S.v) :=
      Real.sqrt_pos.mpr S.Hu_dot_vv_pos
    have hdiv := hnum.div hden hL_pos.ne'
    have hlim_eq : (M.B H S.u * M.B S.v H) / Real.sqrt ((M.B H S.u) ^ 2 * M.B S.v S.v) =
        M.B S.v H / Real.sqrt (M.B S.v S.v) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq S.hHu_pos.le]
      have hne : M.B H S.u ≠ 0 := S.hHu_pos.ne'
      field_simp [hne]
    rw [hlim_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [S.bSeq_sq_div_pow_pos] with n hn
    dsimp only [Pi.div_apply]
    rw [S.xSeq_dot_zSeq_eq (hfix n), S.H_dot_zSeq_eq n]
    have hpow : 0 < (δ : ℝ) ^ n := pow_pos S.δ_pos_real n
    have hsq_pos : 0 < Real.sqrt (M.B (S.bSeq n) (S.bSeq n)) :=
      Real.sqrt_pos.mpr ((div_pos_iff_of_pos_right hpow).mp hn)
    have hsq_n : (δ : ℝ) ^ n = Real.sqrt ((δ : ℝ) ^ n) * Real.sqrt ((δ : ℝ) ^ n) :=
      (Real.mul_self_sqrt hpow.le).symm
    have hsqrtpos : 0 < Real.sqrt ((δ : ℝ) ^ n) := Real.sqrt_pos.mpr hpow
    have hsq_pow : Real.sqrt (δ : ℝ) ^ n = Real.sqrt ((δ : ℝ) ^ n) := by
      rw [← Real.sqrt_sq (pow_nonneg S.sqrt_δ_pos.le n), ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt S.δ_pos_real.le]
    rw [hsq_pow]
    conv_lhs => rw [hsq_n]
    field_simp [hsq_pos.ne', hsqrtpos.ne', hpow.ne']
    have hcube : Real.sqrt ((δ : ℝ) ^ n) ^ 3 = (δ : ℝ) ^ n * Real.sqrt ((δ : ℝ) ^ n) := by
      rw [pow_succ, Real.sq_sqrt hpow.le]
    rw [hcube, Real.sqrt_sq hsqrtpos.le]
    ring
  rw [Metric.tendsto_atTop] at h1
  obtain ⟨N, hN⟩ := h1 1 zero_lt_one
  let B : ℝ := M.B S.v H / Real.sqrt (M.B S.v S.v) + 1
  let f : ℕ → ℝ := fun n =>
    if 0 < M.B (S.bSeq n) (S.bSeq n) then M.B (S.xSeq n) (S.zSeq n) else 1
  let M_z : ℝ := max B (Finset.fold max 1 f (Finset.range N))
  have hfold_ge : ∀ n < N, f n ≤ Finset.fold max 1 f (Finset.range N) := by
    intro n hn
    have hle : ∀ (s : Finset ℕ), n ∈ s → f n ≤ Finset.fold max 1 f s := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | hns
        · exact le_max_left _ _
        · exact (ih hns).trans (le_max_right _ _)
    exact hle (Finset.range N) (Finset.mem_range.mpr hn)
  refine ⟨M_z, ?_, ?_⟩
  · have haux : ∀ s : Finset ℕ, (1 : ℝ) ≤ Finset.fold max 1 f s := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact ih.trans (le_max_right _ _)
    exact (haux (Finset.range N)).trans (le_max_right _ _)
  · intro n hb_pos
    by_cases hn : n < N
    · have hfn : f n = M.B (S.xSeq n) (S.zSeq n) := by simp [f, hb_pos]
      have h1_le : f n ≤ M_z := (hfold_ge n hn).trans (le_max_right _ _)
      rwa [hfn] at h1_le
    · have hge := hN n (not_lt.mp hn)
      rw [Real.dist_eq] at hge
      have habs : |M.B (S.xSeq n) (S.zSeq n) - M.B S.v H / Real.sqrt (M.B S.v S.v)| < 1 := hge
      have hle_abs := (le_abs_self _).trans habs.le
      have hB : M.B (S.xSeq n) (S.zSeq n) ≤ B := by dsimp only [B]; linarith
      exact hB.trans (le_max_left _ _)

/-- **Uniform hyperbolic distance `d(x_n, T x_n) ≤ R` (`main.tex`, lines 3498–3500)**:
with `R = 2 * arcosh M_z + hypDist M H (S.T H)`, every `n` with `0 < b_n²` satisfies
`hypDist M (S.xSeq n) (S.T (S.xSeq n)) ≤ R`. -/
theorem hypDist_TXn_bounded
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n)
    {M_z : ℝ} (hMz_ge1 : 1 ≤ M_z)
    (hMz : ∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) → M.B (S.xSeq n) (S.zSeq n) ≤ M_z)
    {n : ℕ} (hb_pos : 0 < M.B (S.bSeq n) (S.bSeq n))
    (hb_H : 0 < M.B (S.bSeq n) M.Hvec) :
    let R := 2 * arcosh M_z + hypDist M H (S.T H)
    hypDist M (S.xSeq n) (S.T (S.xSeq n)) ≤ R := by
  have _ := hfix
  intro R
  have hxn : PosUnit M (S.xSeq n) := S.xSeq_posUnit hb_pos hb_H
  have hzn : PosUnit M (S.zSeq n) := S.zSeq_posUnit n
  have hzn1 : PosUnit M (S.zSeq (n + 1)) := S.zSeq_posUnit (n + 1)
  have hTxn : PosUnit M (S.T (S.xSeq n)) := posUnit_of_isometry M S.T_iso S.T_Hvec_pos hxn
  have h1 : hypDist M (S.xSeq n) (S.T (S.xSeq n)) ≤
      hypDist M (S.xSeq n) (S.zSeq (n + 1)) +
      hypDist M (S.zSeq (n + 1)) (S.T (S.xSeq n)) :=
    hypDist_triangle M hxn hzn1 hTxn
  have h2 : hypDist M (S.xSeq n) (S.zSeq (n + 1)) ≤
      hypDist M (S.xSeq n) (S.zSeq n) + hypDist M (S.zSeq n) (S.zSeq (n + 1)) :=
    hypDist_triangle M hxn hzn hzn1
  have hstep : hypDist M (S.zSeq n) (S.zSeq (n + 1)) = hypDist M H (S.T H) := by
    rw [← S.T_zSeq n]
    exact S.hypDist_zSeq_T_zSeq n
  have hz1_Txn : hypDist M (S.zSeq (n + 1)) (S.T (S.xSeq n)) =
      hypDist M (S.xSeq n) (S.zSeq n) := by
    rw [← S.T_zSeq n, hypDist_isometry M S.T_iso S.T_Hvec_pos hzn hxn,
      hypDist_symm M hzn hxn]
  have hxn_zn : hypDist M (S.xSeq n) (S.zSeq n) ≤ arcosh M_z :=
    arcosh_mono (one_le_dot_of_posUnit M hxn hzn) (hMz n hb_pos)
  have hH_TH_nn : 0 ≤ hypDist M H (S.T H) :=
    arcosh_nonneg (one_le_dot_of_posUnit M S.hH_unit (posUnit_of_isometry M S.T_iso S.T_Hvec_pos S.hH_unit))
  have harc_nn : 0 ≤ arcosh M_z := arcosh_nonneg (by linarith)
  dsimp only [R]
  linarith

/-- **Uniform positive integral null gap (`main.tex`, lines 3502–3513)**:
for every positive integral isotropic Cartier class `p` (`IsPositive p`, `IsIntegral p`, `B p p = 0`)
and every `n` with `0 < b_n²`:
1. `0 ≤ B p (h^* p) ≤ 2 * exp R * √δ * (B x_n p)²`, and
2. `(Real.sqrt (2 * Real.exp R * Real.sqrt δ))⁻¹ ≤ B x_n p` (with bound independent of `n`!). -/
theorem uniform_null_gap
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n)
    {M_z : ℝ} (hMz_ge1 : 1 ≤ M_z)
    (hMz : ∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) → M.B (S.xSeq n) (S.zSeq n) ≤ M_z)
    {n : ℕ} (hb_pos : 0 < M.B (S.bSeq n) (S.bSeq n))
    (hb_H : 0 < M.B (S.bSeq n) M.Hvec)
    {p : M.V} (hp_pos : M.IsPositive p) (hp_int : M.IsIntegral p) (hp_sq : M.B p p = 0) :
    let R := 2 * arcosh M_z + hypDist M H (S.T H)
    let ε := (Real.sqrt (2 * Real.exp R * Real.sqrt (δ : ℝ)))⁻¹
    0 < ε ∧
    0 ≤ M.B p (S.hStar p) ∧
    M.B p (S.hStar p) ≤ 2 * Real.exp R * Real.sqrt (δ : ℝ) * (M.B (S.xSeq n) p) ^ 2 ∧
    ε ≤ M.B (S.xSeq n) p := by
  intro R ε
  set C := Real.exp R
  have hC_pos : 0 < C := Real.exp_pos R
  have hδ_pos : 0 < (δ : ℝ) := S.δ_pos_real
  have hsqδ_pos : 0 < Real.sqrt (δ : ℝ) := S.sqrt_δ_pos
  have hden_pos : 0 < 2 * C * Real.sqrt (δ : ℝ) := by positivity
  have hε_pos : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hden_pos)
  have hxn : PosUnit M (S.xSeq n) := S.xSeq_posUnit hb_pos hb_H
  have hTxn : PosUnit M (S.T (S.xSeq n)) := posUnit_of_isometry M S.T_iso S.T_Hvec_pos hxn
  have hd : hypDist M (S.xSeq n) (S.T (S.xSeq n)) ≤ R :=
    S.hypDist_TXn_bounded hfix hMz_ge1 hMz hb_pos hb_H
  have hp_sq_nn : 0 ≤ M.B p p := by linarith
  have hdist := (pos_dot_bounds_of_hypDist_le M hxn hTxn hp_sq_nn hp_pos.2.2 hd).2
  have hpush_dot : M.B (S.hPush p) (S.xSeq n) ≤ C * Real.sqrt (δ : ℝ) * M.B (S.xSeq n) p := by
    have hadj : M.B (S.hPush p) (S.xSeq n) = M.B (S.hStar (S.xSeq n)) p := by
      rw [M.symm (S.hPush p) (S.xSeq n), ← S.hStar_adj (S.xSeq n) p]
    rw [hadj]
    have hT_eq : M.B (S.T (S.xSeq n)) p = (Real.sqrt (δ : ℝ))⁻¹ * M.B (S.hStar (S.xSeq n)) p := by
      rw [S.T_apply, M.dot_smul_left]
    rw [hT_eq] at hdist
    have hmul := mul_le_mul_of_nonneg_left hdist hsqδ_pos.le
    have hcancel : Real.sqrt (δ : ℝ) * ((Real.sqrt (δ : ℝ))⁻¹ * M.B (S.hStar (S.xSeq n)) p) =
        M.B (S.hStar (S.xSeq n)) p := by
      field_simp [hsqδ_pos.ne']
    have hrhs : Real.sqrt (δ : ℝ) * (C * M.B (S.xSeq n) p) =
        C * Real.sqrt (δ : ℝ) * M.B (S.xSeq n) p := by ring
    linarith
  have hp_hstar_eq : M.B p (S.hStar p) = M.B p (S.hPush p) := by
    calc M.B p (S.hStar p) = M.B (S.hStar p) p := M.symm p (S.hStar p)
      _ = M.B p (S.hPush p) := S.hStar_adj p p
  have hpush_sq : M.B (S.hPush p) (S.hPush p) = 0 := by
    rw [S.hPush_iso p p, hp_sq, mul_zero]
  set a := M.B (S.xSeq n) p
  set b := M.B (S.hPush p) (S.xSeq n)
  let pp := perpProj M (S.xSeq n) p
  let qp := perpProj M (S.xSeq n) (S.hPush p)
  have hxn_pos : 0 < M.B (S.xSeq n) (S.xSeq n) := by linarith [hxn.2]
  have hpp_x : M.B pp (S.xSeq n) = 0 := perpProj_dot_self_zero M hxn_pos p
  have hqp_x : M.B qp (S.xSeq n) = 0 := perpProj_dot_self_zero M hxn_pos (S.hPush p)
  have hpp_sq : -M.B pp pp = a ^ 2 := by
    have h := perpProj_sq_eq M hxn_pos p
    change M.B pp pp = M.B p p - (M.B p (S.xSeq n)) ^ 2 / M.B (S.xSeq n) (S.xSeq n) at h
    have hpx : M.B p (S.xSeq n) = a := M.symm p (S.xSeq n)
    rw [hp_sq, zero_sub, hxn.2, div_one, hpx] at h
    linarith
  have hqp_sq : -M.B qp qp = b ^ 2 := by
    have h := perpProj_sq_eq M hxn_pos (S.hPush p)
    change M.B qp qp = M.B (S.hPush p) (S.hPush p) -
      (M.B (S.hPush p) (S.xSeq n)) ^ 2 / M.B (S.xSeq n) (S.xSeq n) at h
    rw [hpush_sq, zero_sub, hxn.2, div_one] at h
    linarith
  have hdot_p_hp : M.B p (S.hPush p) = a * b + M.B pp qp := by
    have hp_eq : p = a • S.xSeq n + pp := by
      dsimp only [pp, perpProj, a]; rw [add_comm, M.symm (S.xSeq n) p, hxn.2, div_one, sub_add_cancel]
    have hq_eq : S.hPush p = b • S.xSeq n + qp := by
      dsimp only [qp, perpProj, b]; rw [add_comm, M.symm (S.hPush p) (S.xSeq n), hxn.2, div_one, sub_add_cancel]
    conv_lhs => rw [hq_eq, hp_eq]
    rw [M.dot_add_left, M.dot_add_right, M.dot_add_right,
      M.dot_smul_left, M.dot_smul_left, M.dot_smul_right, M.dot_smul_right]
    simp only [M.symm (S.xSeq n) qp, hpp_x, hqp_x, hxn.2, mul_zero, add_zero, zero_add]
    ring
  have hcs : (M.B pp qp) ^ 2 ≤ (-M.B pp pp) * (-M.B qp qp) :=
    M.perp_cauchy_schwarz hxn_pos hxn.1.2.2 hpp_x hqp_x
  have hcs2 : (M.B pp qp) ^ 2 ≤ (a * b) ^ 2 := by
    rw [hpp_sq, hqp_sq] at hcs; linarith
  have ha_nn : 0 ≤ a := posUnit_dot_nonneg M hxn hp_sq_nn hp_pos.2.2
  have hb_nn_p : 0 ≤ b := by
    change 0 ≤ M.B (S.hPush p) (S.xSeq n)
    have h1 : M.B (S.hPush p) (S.xSeq n) = M.B p (S.hStar (S.xSeq n)) := by
      rw [M.symm (S.hPush p) (S.xSeq n), ← S.hStar_adj (S.xSeq n) p, M.symm (S.hStar (S.xSeq n)) p]
    have h2 : M.B p (S.hStar (S.xSeq n)) = Real.sqrt (δ : ℝ) * M.B p (S.T (S.xSeq n)) := by
      rw [S.T_apply, M.dot_smul_right, ← mul_assoc, mul_inv_cancel₀ hsqδ_pos.ne', one_mul]
    rw [h1, h2]
    have hdist1 := (pos_dot_bounds_of_hypDist_le M hxn hTxn hp_sq_nn hp_pos.2.2 hd).1
    have hT_nn : 0 ≤ M.B p (S.T (S.xSeq n)) := by
      rw [M.symm p (S.T (S.xSeq n))]
      exact le_trans (mul_nonneg (Real.exp_pos (-R)).le ha_nn) hdist1
    exact mul_nonneg hsqδ_pos.le hT_nn
  have hpp_qp_le : M.B pp qp ≤ a * b := by
    have h1 : M.B pp qp ≤ |M.B pp qp| := le_abs_self _
    have h2 : |M.B pp qp| ≤ a * b := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((M.B pp qp) ^ 2) ≤ Real.sqrt ((a * b) ^ 2) := Real.sqrt_le_sqrt hcs2
        _ = a * b := Real.sqrt_sq (mul_nonneg ha_nn hb_nn_p)
    exact h1.trans h2
  have hdot_bd : M.B p (S.hPush p) ≤ 2 * (a * b) := by linarith
  have hdot_bd2 : M.B p (S.hPush p) ≤ 2 * C * Real.sqrt (δ : ℝ) * a ^ 2 := by
    have h1 : a * b ≤ a * (C * Real.sqrt (δ : ℝ) * a) :=
      mul_le_mul_of_nonneg_left hpush_dot ha_nn
    linarith
  have hhStar_sq : M.B (S.hStar p) (S.hStar p) = 0 := by rw [S.hStar_iso, hp_sq, mul_zero]
  have hhStar_H : 0 < M.B (S.hStar p) M.Hvec := by
    have hTp : 0 < M.B (S.T p) M.Hvec := pos_Hvec_of_isometry M S.T_iso S.T_Hvec_pos hp_sq_nn hp_pos.2.2
    rw [S.T_apply, M.dot_smul_left] at hTp
    exact pos_of_mul_pos_right hTp (inv_nonneg.mpr hsqδ_pos.le)
  have hhStar_p_pos : 0 ≤ M.B p (S.hStar p) := by
    rcases isotropic_pair_dichotomy M hp_sq hp_pos.2.2 hhStar_sq hhStar_H with hgt | ⟨c, _, hpeq⟩
    · exact hgt.le
    · have h0 : M.B p (S.hStar p) = 0 := by
        conv_lhs => arg 1; rw [hpeq]
        rw [M.dot_smul_left, hhStar_sq, mul_zero]
      linarith
  have hgap : ε ≤ M.B (S.xSeq n) p := by
    by_contra hlt
    push Not at hlt
    have ha_lt : a < ε := hlt
    have hsq_lt : a ^ 2 < ε ^ 2 := sq_lt_sq' (by linarith) ha_lt
    have hprod_lt : 2 * C * Real.sqrt (δ : ℝ) * a ^ 2 < 1 := by
      have h1 : ε ^ 2 * (2 * C * Real.sqrt (δ : ℝ)) = 1 := by
        dsimp only [ε]
        rw [inv_pow, Real.sq_sqrt hden_pos.le, inv_mul_cancel₀ hden_pos.ne']
      nlinarith
    have hdot_lt1 : M.B p (S.hStar p) < 1 := by linarith
    obtain ⟨k, hk⟩ := M.int_pair hp_int (S.hStar_int_pres p hp_int)
    have hk0 : k = 0 := by
      have hk_lt : (k : ℝ) < 1 := by linarith
      have hk_lt_int : k < 1 := by exact_mod_cast hk_lt
      have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by linarith
      have hk_ge_int : 0 ≤ k := by exact_mod_cast hk_ge
      omega
    have hdot0 : M.B p (S.hStar p) = 0 := by rw [hk, hk0]; simp
    have hrig := M.closed_positive_cone_rigidity hp_sq hp_pos.2.2
      (by linarith : 0 ≤ M.B (S.hStar p) (S.hStar p)) hhStar_H (by rw [M.symm (S.hStar p) p]; exact hdot0)
    set t := M.B (S.hStar p) M.Hvec / M.B p M.Hvec
    have ht_pos : 0 < t := div_pos hhStar_H hp_pos.2.2
    have hpush_eq : S.hPush p = ((δ : ℝ) / t) • p := by
      have h1 : (δ : ℝ) • p = t • S.hPush p := by
        rw [← S.hPush_hStar p, hrig, map_smul]
      have hne : t ≠ 0 := ht_pos.ne'
      calc S.hPush p = (t⁻¹ * t) • S.hPush p := by rw [inv_mul_cancel₀ hne, one_smul]
        _ = t⁻¹ • (t • S.hPush p) := by rw [smul_smul]
        _ = t⁻¹ • ((δ : ℝ) • p) := by rw [← h1]
        _ = ((δ : ℝ) / t) • p := by rw [smul_smul, div_eq_inv_mul]
    rcases isotropic_pair_dichotomy M hp_sq hp_pos.2.2 S.hu_sq S.hu_pos.2.2 with hpu_pos | ⟨c, hc, hpeq⟩
    · have hpair : (δ : ℝ) * M.B p S.u = ((δ : ℝ) / t) * M.B p S.u := by
        calc (δ : ℝ) * M.B p S.u = M.B p ((δ : ℝ) • S.u) := (M.dot_smul_right _ _ _).symm
          _ = M.B p (S.hStar S.u) := by rw [S.hStar_u]
          _ = M.B (S.hPush p) S.u := by
              rw [M.symm p (S.hStar S.u), S.hStar_adj S.u p, M.symm S.u (S.hPush p)]
          _ = M.B (((δ : ℝ) / t) • p) S.u := by rw [hpush_eq]
          _ = ((δ : ℝ) / t) * M.B p S.u := M.dot_smul_left _ _ _
      have hδ_ne : (δ : ℝ) ≠ 0 := hδ_pos.ne'
      have hpu_ne : M.B p S.u ≠ 0 := hpu_pos.ne'
      have ht1 : t = 1 := by
        have h1 : (δ : ℝ) = (δ : ℝ) / t := mul_right_cancel₀ hpu_ne hpair
        have h2 : (δ : ℝ) * t = (δ : ℝ) := by
          have := (div_eq_iff ht_pos.ne').mp h1.symm
          linarith
        exact mul_left_cancel₀ hδ_ne (h2.trans (mul_one _).symm)
      have hstar_p_eq : S.hStar p = p := by rw [hrig, ht1, one_smul]
      have hiter_star_p : ∀ k : ℕ, (S.hStar^[k]) p = p := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply', ih, hstar_p_eq]
      have hconst : ∀ k : ℕ, ((δ : ℝ) ^ k)⁻¹ * M.B (S.hPush^[k] H) p = ((δ : ℝ) ^ k)⁻¹ * M.B H p := by
        intro k
        congr 1
        have hcomm_star : ∀ m (x : M.V), (S.hStar^[m]) (S.hStar x) = S.hStar ((S.hStar^[m]) x) := by
          intro m x
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
        have hadj : ∀ m (a : M.V), M.B (S.hPush^[m] H) a = M.B H ((S.hStar^[m]) a) := by
          intro m; induction m with
          | zero => intro a; simp
          | succ m ihm =>
            intro a
            calc M.B (S.hPush^[m + 1] H) a
                = M.B (S.hPush (S.hPush^[m] H)) a := by rw [Function.iterate_succ_apply']
              _ = M.B (S.hStar a) (S.hPush^[m] H) := by
                  rw [M.symm (S.hPush (S.hPush^[m] H)) a, ← S.hStar_adj a (S.hPush^[m] H),
                    M.symm (S.hStar a) (S.hPush^[m] H)]
              _ = M.B (S.hPush^[m] H) (S.hStar a) := M.symm (S.hStar a) (S.hPush^[m] H)
              _ = M.B H (S.hStar^[m] (S.hStar a)) := ihm (S.hStar a)
              _ = M.B H (S.hStar (S.hStar^[m] a)) := by rw [hcomm_star]
              _ = M.B H (S.hStar^[m + 1] a) := by rw [Function.iterate_succ_apply']
        rw [hadj k p, hiter_star_p k]
      have hlim0 : Tendsto (fun k : ℕ => ((δ : ℝ) ^ k)⁻¹ * M.B (S.hPush^[k] H) p) atTop (nhds 0) := by
        have hfun : (fun k : ℕ => ((δ : ℝ) ^ k)⁻¹ * M.B (S.hPush^[k] H) p) =
            (fun k : ℕ => ((δ : ℝ) ^ k)⁻¹ * M.B H p) := funext hconst
        rw [hfun]
        have hinv : Tendsto (fun k : ℕ => ((δ : ℝ) ^ k)⁻¹) atTop (nhds 0) := by
          have hpow : Tendsto (fun k : ℕ => (δ : ℝ) ^ k) atTop atTop :=
            tendsto_pow_atTop_atTop_of_one_lt S.δ_gt_one_real
          exact tendsto_inv_atTop_zero.comp hpow
        simpa using hinv.mul_const (M.B H p)
      have hlim_v : Tendsto (fun k : ℕ => ((δ : ℝ) ^ k)⁻¹ * M.B (S.hPush^[k] H) p) atTop
          (nhds (M.B H S.u * M.B S.v p)) := S.hBFJ_push_pair p
      have heq0 : M.B H S.u * M.B S.v p = 0 := tendsto_nhds_unique hlim_v hlim0
      have hvp0 : M.B S.v p = 0 := (mul_eq_zero.mp heq0).resolve_left S.hHu_pos.ne'
      have hp0 : p = 0 :=
        M.eq_zero_of_perp_pos_of_sq_zero S.hv_sq_pos S.hv_pos.2.2 (by rw [M.symm p S.v]; exact hvp0) hp_sq
      exact hp_pos.1 hp0
    · apply S.hu_not_cartier p hp_int hp_pos.1
      refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
      rw [hpeq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  exact ⟨hε_pos, hhStar_p_pos, by linarith, hgap⟩

/-- **Simultaneous bounded plane markings (`eq:boundedmarking`, `main.tex`, lines 3513–3520)**:
given plane models `L n` (`PosUnit M (L n)`) obtained from `lem_planeclass` on `x_n`
(so `B (xSeq n) (L n) ≤ C_L` with the uniform `C_L = planeClassBound ε` from `uniform_null_gap`),
there exist constants `M₀, M₁` independent of `n` such that for all `n` with `0 < b_n²`:
- `∀ g ∈ Γ_n, B (L n) (γ^* (L n)) ≤ M₀`, and
- `B (L n) (h^* (L n)) ≤ M₁`. -/
theorem simultaneous_bounded_markings
    (hb_nn : ∀ n, 0 ≤ M.B (S.bSeq n) (S.bSeq n))
    (hb_H_pos : ∀ n, 0 < M.B (S.bSeq n) M.Hvec)
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n)
    (L : ℕ → M.V) (hL_unit : ∀ n, PosUnit M (L n))
    {C_L : ℝ} (hCL_ge1 : 1 ≤ C_L)
    (hL_xn : ∀ n, 0 < M.B (S.bSeq n) (S.bSeq n) → M.B (S.xSeq n) (L n) ≤ C_L) :
    ∃ M₀ M₁ : ℝ,
      ∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) →
        (∀ g : S.Γ n, M.B (L n) (S.γAct n g (L n)) ≤ M₀) ∧
        M.B (L n) (S.hStar (L n)) ≤ M₁ := by
  obtain ⟨M_z, hMz_ge1, hMz⟩ := S.xSeq_dot_zSeq_bounded hb_nn hfix
  set R := 2 * arcosh M_z + hypDist M H (S.T H)
  set R_L := arcosh C_L
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ arcosh M_z := arcosh_nonneg (by linarith)
    have h2 : 0 ≤ hypDist M H (S.T H) :=
      arcosh_nonneg (one_le_dot_of_posUnit M S.hH_unit (posUnit_of_isometry M S.T_iso S.T_Hvec_pos S.hH_unit))
    dsimp only [R]; linarith
  have hRL_nn : 0 ≤ R_L := arcosh_nonneg (by linarith)
  refine ⟨Real.exp (2 * R_L), Real.sqrt (δ : ℝ) * Real.exp (2 * R_L + R), fun n hb_pos => ?_⟩
  have hxn : PosUnit M (S.xSeq n) := S.xSeq_posUnit hb_pos (hb_H_pos n)
  have hLn : PosUnit M (L n) := hL_unit n
  have hd_xL : hypDist M (S.xSeq n) (L n) ≤ R_L :=
    arcosh_mono (one_le_dot_of_posUnit M hxn hLn) (hL_xn n hb_pos)
  have hd_Lx : hypDist M (L n) (S.xSeq n) ≤ R_L := by
    rwa [hypDist_symm M hxn hLn] at hd_xL
  constructor
  · intro g
    have hγL : PosUnit M (S.γAct n g (L n)) :=
      posUnit_of_isometry M (S.hγ_iso n g) (S.hγ_pos n g) hLn
    have hd_xγL : hypDist M (S.xSeq n) (S.γAct n g (L n)) ≤ R_L := by
      have h1 : hypDist M (S.xSeq n) (S.γAct n g (L n)) =
          hypDist M (S.γAct n g (S.xSeq n)) (S.γAct n g (L n)) := by
        rw [S.xSeq_gamma_inv n g]
      rw [h1, hypDist_isometry M (S.hγ_iso n g) (S.hγ_pos n g) hxn hLn]
      exact hd_xL
    have htri : hypDist M (L n) (S.γAct n g (L n)) ≤
        hypDist M (L n) (S.xSeq n) + hypDist M (S.xSeq n) (S.γAct n g (L n)) :=
      hypDist_triangle M hLn hxn hγL
    exact unit_dot_le_exp_of_hypDist_le M hLn hγL (by linarith)
  · have hTxn : PosUnit M (S.T (S.xSeq n)) := posUnit_of_isometry M S.T_iso S.T_Hvec_pos hxn
    have hTLn : PosUnit M (S.T (L n)) := posUnit_of_isometry M S.T_iso S.T_Hvec_pos hLn
    have hd_TxTL : hypDist M (S.T (S.xSeq n)) (S.T (L n)) ≤ R_L := by
      rw [hypDist_isometry M S.T_iso S.T_Hvec_pos hxn hLn]
      exact hd_xL
    have htri1 : hypDist M (L n) (S.T (L n)) ≤
        hypDist M (L n) (S.xSeq n) + hypDist M (S.xSeq n) (S.T (L n)) :=
      hypDist_triangle M hLn hxn hTLn
    have htri2 : hypDist M (S.xSeq n) (S.T (L n)) ≤
        hypDist M (S.xSeq n) (S.T (S.xSeq n)) + hypDist M (S.T (S.xSeq n)) (S.T (L n)) :=
      hypDist_triangle M hxn hTxn hTLn
    have hd_Txn : hypDist M (S.xSeq n) (S.T (S.xSeq n)) ≤ R :=
      S.hypDist_TXn_bounded hfix hMz_ge1 hMz hb_pos (hb_H_pos n)
    have hL_TL : M.B (L n) (S.T (L n)) ≤ Real.exp (2 * R_L + R) :=
      unit_dot_le_exp_of_hypDist_le M hLn hTLn (by linarith)
    have hhStar_eq : M.B (L n) (S.hStar (L n)) = Real.sqrt (δ : ℝ) * M.B (L n) (S.T (L n)) := by
      rw [S.T_apply, M.dot_smul_right, ← mul_assoc, mul_inv_cancel₀ S.sqrt_δ_pos.ne', one_mul]
    rw [hhStar_eq]
    exact mul_le_mul_of_nonneg_left hL_TL S.sqrt_δ_pos.le

end CoverDynamicsSystem

end NonIsotropicSimultaneous

end DML.PlaneModelsCover
