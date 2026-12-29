import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# From the Valuation to a Pencil (§8.3 `prop:pencil` and §8.4 `lem:linepencil`)
Formalization of Section 8.3 (`prop:pencil`, `main.tex` lines 1477–1620) and
Section 8.4 (`lem:linepencil` + periodic-return reduction for Theorem 1.5, lines 1622–1684).
-/

noncomputable section
namespace DML.ValuationToPencil
open scoped BigOperators Matrix
open Matrix Filter Topology MvPolynomial

/-! ## Part 1: Negative-Definite Exceptional Lattice and Unimodular Integrality -/

/-- Negative-definite intersection lattice of `t + 1` exceptional primes `E_0, …, E_t` (`E_t = E`)
with unimodular `U, V` relating strict transforms `{E_i}` to orthonormal total transforms `{B_i}`. -/
structure ExceptionalLattice (t : ℕ) where
  G : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ
  symm : Gᵀ = G
  offdiag_nonneg : ∀ i j, i ≠ j → 0 ≤ G i j
  neg_def : ∀ x : Fin (t + 1) → ℝ, x ≠ 0 → (x ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)).mulVec x) < 0
  U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ
  V : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ
  UV : U * V = 1
  VU : V * U = 1
  ortho : G = -(Vᵀ * V)

/-- Real Néron–Severi classes `ℝ H ⊕ ⨁_i ℝ E_i` on `S`. -/
abbrev NS (t : ℕ) := ℝ × (Fin (t + 1) → ℝ)

namespace ExceptionalLattice
variable {t : ℕ} (L : ExceptionalLattice t)

def GReal : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := L.G.map (Int.cast : ℤ → ℝ)
def UReal : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := L.U.map (Int.cast : ℤ → ℝ)
def VReal : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := L.V.map (Int.cast : ℤ → ℝ)
private lemma map_int_mul (A B : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext a b; simp [Matrix.mul_apply]
lemma GReal_symm : L.GRealᵀ = L.GReal := by
  ext i j; simpa [GReal, Matrix.transpose_apply] using congr_fun (congr_fun L.symm i) j
lemma neg_GReal_eq : -L.GReal = L.VRealᵀ * L.VReal := by
  ext i j
  have hmap : (L.Vᵀ * L.V).map (Int.cast : ℤ → ℝ) = L.VRealᵀ * L.VReal := by
    ext a b; simp [VReal, Matrix.mul_apply, Matrix.transpose_apply]
  have hneg : (-L.GReal) i j = ((L.Vᵀ * L.V).map (Int.cast : ℤ → ℝ) i j) := by
    rw [Matrix.neg_apply, GReal, Matrix.map_apply, L.ortho, Matrix.neg_apply, Int.cast_neg, neg_neg, Matrix.map_apply]
  rw [hneg, hmap]
lemma U_mul_V_real : L.UReal * L.VReal = 1 := by
  unfold UReal VReal; rw [← map_int_mul, L.UV]; ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
lemma V_mul_U_real : L.VReal * L.UReal = 1 := by
  unfold VReal UReal; rw [← map_int_mul, L.VU]; ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
lemma neg_GReal_mul_UUt : (-L.GReal) * (L.UReal * L.URealᵀ) = 1 := calc
  (-L.GReal) * (L.UReal * L.URealᵀ) = L.VRealᵀ * (L.VReal * L.UReal) * L.URealᵀ := by rw [L.neg_GReal_eq]; simp [Matrix.mul_assoc]
  _ = (L.UReal * L.VReal)ᵀ := by rw [L.V_mul_U_real, Matrix.mul_one, Matrix.transpose_mul]
  _ = 1 := by rw [L.U_mul_V_real, Matrix.transpose_one]
lemma UUt_mul_neg_GReal : (L.UReal * L.URealᵀ) * (-L.GReal) = 1 := mul_eq_one_comm.mp L.neg_GReal_mul_UUt

def excInter (A B : Fin (t + 1) → ℝ) : ℝ := A ⬝ᵥ L.GReal.mulVec B
lemma excInter_symm (A B : Fin (t + 1) → ℝ) : L.excInter A B = L.excInter B A := by
  unfold excInter; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, L.GReal_symm, dotProduct_comm]
lemma excInter_sub_left (A B D : Fin (t + 1) → ℝ) : L.excInter (A - B) D = L.excInter A D - L.excInter B D := by unfold excInter; rw [sub_dotProduct]
lemma excInter_sub_right (A B D : Fin (t + 1) → ℝ) : L.excInter A (B - D) = L.excInter A B - L.excInter A D := by unfold excInter; rw [Matrix.mulVec_sub, dotProduct_sub]
lemma excInter_smul_left (c : ℝ) (A B : Fin (t + 1) → ℝ) : L.excInter (c • A) B = c * L.excInter A B := by unfold excInter; rw [smul_dotProduct, smul_eq_mul]
lemma excInter_smul_right (c : ℝ) (A B : Fin (t + 1) → ℝ) : L.excInter A (c • B) = c * L.excInter A B := by unfold excInter; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
lemma excInter_single_right (A : Fin (t + 1) → ℝ) (i : Fin (t + 1)) : L.excInter A (Pi.single (M := fun _ => ℝ) i 1) = L.GReal.mulVec A i := by
  unfold excInter; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, L.GReal_symm, dotProduct_comm]; simp [dotProduct, Pi.single_apply]
lemma excInter_self_neg {A : Fin (t + 1) → ℝ} (hA : A ≠ 0) : L.excInter A A < 0 := L.neg_def A hA

/-- Dual exceptional divisor `Z` satisfying `-Z · E_i = δ_{it}` and `Z = (U Uᵀ) e_t ∈ ℤ^{t+1}`. -/
def dualVec : Fin (t + 1) → ℝ := (L.UReal * L.URealᵀ).mulVec (Pi.single (M := fun _ => ℝ) (Fin.last t) 1)
lemma neg_GReal_mulVec_dualVec : -(L.GReal.mulVec L.dualVec) = Pi.single (M := fun _ => ℝ) (Fin.last t) 1 := by
  unfold dualVec; rw [← Matrix.neg_mulVec, Matrix.mulVec_mulVec, L.neg_GReal_mul_UUt, Matrix.one_mulVec]
lemma dualVec_eq (i : Fin (t + 1)) : L.GReal.mulVec L.dualVec i = -Pi.single (M := fun _ => ℝ) (Fin.last t) 1 i := by
  have h := congr_fun L.neg_GReal_mulVec_dualVec i; rw [Pi.neg_apply] at h; linarith
def dualVecInt : Fin (t + 1) → ℤ := (L.U * L.Uᵀ).mulVec (Pi.single (Fin.last t) 1)
lemma dualVec_eq_int (i : Fin (t + 1)) : (L.dualVecInt i : ℝ) = L.dualVec i := by
  unfold dualVecInt dualVec
  have hmap : (L.U * L.Uᵀ).map (Int.cast : ℤ → ℝ) = L.UReal * L.URealᵀ := by
    ext a b; simp [UReal, Matrix.mul_apply, Matrix.transpose_apply]
  have hsingle : ∀ j, ((Pi.single (M := fun _ => ℤ) (Fin.last t) 1 j : ℤ) : ℝ) =
      Pi.single (M := fun _ => ℝ) (Fin.last t) 1 j := fun j => by by_cases hj : j = Fin.last t <;> simp [hj]
  simp only [Matrix.mulVec, dotProduct]; rw [← hmap]; simp only [Matrix.map_apply, Int.cast_sum, Int.cast_mul, hsingle]

/-- `β = -Z² = coeff_E Z ∈ ℤ_{>0}` and `s = √β`. -/
def beta : ℝ := -(L.excInter L.dualVec L.dualVec)
lemma beta_eq_last : L.beta = L.dualVec (Fin.last t) := by
  unfold beta excInter
  have h1 : -(L.dualVec ⬝ᵥ L.GReal.mulVec L.dualVec) = L.dualVec ⬝ᵥ Pi.single (M := fun _ => ℝ) (Fin.last t) 1 := by
    rw [← dotProduct_neg, L.neg_GReal_mulVec_dualVec]
  simpa [dotProduct, Pi.single_apply] using h1
lemma beta_pos_int : ∃ b : ℤ, 0 < b ∧ (b : ℝ) = L.beta ∧ b = L.dualVecInt (Fin.last t) := by
  refine ⟨L.dualVecInt (Fin.last t), ?_, ?_, rfl⟩
  · have hne : L.dualVec ≠ 0 := fun h0 => by
      have h1 := L.neg_GReal_mulVec_dualVec; rw [h0, Matrix.mulVec_zero, neg_zero] at h1; have h2 := congr_fun h1 (Fin.last t); simp at h2
    have hpos : 0 < L.beta := by unfold beta excInter GReal; linarith [L.neg_def L.dualVec hne]
    rw [L.beta_eq_last, ← L.dualVec_eq_int (Fin.last t)] at hpos; exact_mod_cast hpos
  · rw [L.beta_eq_last, L.dualVec_eq_int]
lemma beta_pos : 0 < L.beta := by obtain ⟨b, hb, hbr, _⟩ := L.beta_pos_int; rw [← hbr]; exact_mod_cast hb
def s : ℝ := Real.sqrt L.beta
lemma s_pos : 0 < L.s := Real.sqrt_pos.mpr L.beta_pos
lemma s_sq : L.s ^ 2 = L.beta := Real.sq_sqrt L.beta_pos.le

/-- Intersection pairing on `NS(S)` with `H² = 1`, `H · E_i = 0`, `E_i · E_j = G_{ij}`. -/
def inter (x y : NS t) : ℝ := x.1 * y.1 + L.excInter x.2 y.2
lemma inter_symm (x y : NS t) : L.inter x y = L.inter y x := by unfold inter; rw [mul_comm x.1 y.1, L.excInter_symm]
lemma inter_sub_left (x y z : NS t) : L.inter (x - y) z = L.inter x z - L.inter y z := by simp only [inter, Prod.fst_sub, Prod.snd_sub, L.excInter_sub_left]; ring
lemma inter_sub_right (x y z : NS t) : L.inter x (y - z) = L.inter x y - L.inter x z := by simp only [inter, Prod.fst_sub, Prod.snd_sub, L.excInter_sub_right]; ring
lemma inter_smul_left (c : ℝ) (x y : NS t) : L.inter (c • x) y = c * L.inter x y := by simp only [inter, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, L.excInter_smul_left]; ring
lemma inter_smul_right (c : ℝ) (x y : NS t) : L.inter x (c • y) = c * L.inter x y := by simp only [inter, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, L.excInter_smul_right]; ring
def classH : NS t := (1, 0)
def classE (i : Fin (t + 1)) : NS t := (0, Pi.single (M := fun _ => ℝ) i 1)
def classZ : NS t := (0, L.dualVec)
def classF : NS t := (L.s, -L.dualVec)
lemma F_inter_E (i : Fin (t + 1)) : L.inter L.classF (classE i) = if i = Fin.last t then 1 else 0 := by
  simp only [inter, classF, classE, mul_zero, zero_add, L.excInter_single_right, Pi.neg_apply, Matrix.mulVec_neg]
  rw [L.dualVec_eq i]; by_cases hi : i = Fin.last t <;> simp [hi]
lemma F_inter_F : L.inter L.classF L.classF = 0 := by
  unfold inter classF excInter; rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hbeta : L.dualVec ⬝ᵥ L.GReal.mulVec L.dualVec = -L.beta := by unfold beta excInter; ring
  have hsq : L.s * L.s = L.beta := by rw [← sq]; exact L.s_sq
  linarith
end ExceptionalLattice

/-! ## Part 2: Bézout Bound (`eq:bezout`), Effectiveness of `W_C`, and Nefness of `F` -/

open ExceptionalLattice
variable {t : ℕ} (L : ExceptionalLattice t)

/-- Numerical data of an integral plane curve `C` on `π : S → ℙ²` (`π^* C = C̃ + V_C`). -/
structure PlaneCurveClass (L : ExceptionalLattice t) where
  deg : ℝ
  deg_pos : 0 < deg
  V : Fin (t + 1) → ℝ
  strict_nonneg : ∀ i, 0 ≤ -(L.GReal.mulVec V i)

namespace PlaneCurveClass
def val (C : PlaneCurveClass L) : ℝ := -(L.excInter C.V L.dualVec)
def strictClass (C : PlaneCurveClass L) : NS t := (C.deg, -C.V)
def W (L : ExceptionalLattice t) (C : PlaneCurveClass L) : Fin (t + 1) → ℝ := C.V - (C.val / L.beta) • L.dualVec
lemma val_eq_last (C : PlaneCurveClass L) : C.val = C.V (Fin.last t) := by
  unfold val excInter
  have h1 : -(C.V ⬝ᵥ L.GReal.mulVec L.dualVec) = C.V ⬝ᵥ Pi.single (M := fun _ => ℝ) (Fin.last t) 1 := by
    rw [← dotProduct_neg, L.neg_GReal_mulVec_dualVec]
  simpa [dotProduct, Pi.single_apply] using h1
lemma F_inter_strict (C : PlaneCurveClass L) : L.inter L.classF C.strictClass = L.s * C.deg - C.val := by
  simp only [inter, classF, strictClass, val, excInter]
  have hsym : L.dualVec ⬝ᵥ L.GReal *ᵥ C.V = C.V ⬝ᵥ L.GReal *ᵥ L.dualVec := L.excInter_symm L.dualVec C.V
  rw [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg]; linarith
lemma W_last_zero (L : ExceptionalLattice t) (C : PlaneCurveClass L) : W L C (Fin.last t) = 0 := by
  unfold W; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← L.beta_eq_last, ← C.val_eq_last]; field_simp [L.beta_pos.ne']; ring
lemma W_inter_Z (L : ExceptionalLattice t) (C : PlaneCurveClass L) : L.excInter (W L C) L.dualVec = 0 := by
  unfold W; rw [L.excInter_sub_left, L.excInter_smul_left, show L.excInter L.dualVec L.dualVec = -L.beta by unfold beta; ring]
  unfold val; field_simp [L.beta_pos.ne']; ring
lemma W_inter_E_lt (L : ExceptionalLattice t) (C : PlaneCurveClass L) (i : Fin (t + 1)) (hi : i ≠ Fin.last t) :
    L.excInter (W L C) (Pi.single (M := fun _ => ℝ) i 1) ≤ 0 := by
  unfold W; rw [L.excInter_sub_left, L.excInter_smul_left, L.excInter_single_right,
    show L.excInter L.dualVec (Pi.single (M := fun _ => ℝ) i 1) = 0 by
      rw [L.excInter_single_right, L.dualVec_eq i, neg_eq_zero, Pi.single_eq_of_ne hi], mul_zero, sub_zero]
  linarith [C.strict_nonneg i]
lemma neg_W_inter_W (L : ExceptionalLattice t) (C D : PlaneCurveClass L) :
    -(L.excInter (W L C) (W L D)) = -(L.excInter C.V D.V) - C.val * D.val / L.beta := by
  have h1 : L.excInter (W L C) (W L D) = L.excInter (W L C) D.V - (D.val / L.beta) * L.excInter (W L C) L.dualVec := by unfold W; rw [L.excInter_sub_right, L.excInter_smul_right]
  have hsub2 : L.excInter (W L C) D.V = L.excInter C.V D.V - (C.val / L.beta) * L.excInter L.dualVec D.V := by unfold W; rw [L.excInter_sub_left, L.excInter_smul_left]
  have hV : L.excInter L.dualVec D.V = -D.val := by rw [L.excInter_symm]; unfold val; ring
  rw [h1, W_inter_Z L C, mul_zero, sub_zero, hsub2, hV]; ring

/-- **Effectiveness of `W_C`** (`main.tex` lines 1518–1524). -/
theorem W_nonneg (L : ExceptionalLattice t) (C : PlaneCurveClass L) : ∀ i, 0 ≤ W L C i := by
  let w := W L C; let wp : Fin (t + 1) → ℝ := fun i => max (w i) 0; let wm : Fin (t + 1) → ℝ := fun i => max (-w i) 0
  have hdecomp : w = wp - wm := by
    ext i; simp only [wp, wm, Pi.sub_apply]; rcases le_total (w i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hdisj : 0 ≤ L.excInter wp wm := by
    unfold excInter; simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_nonneg fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have h0 : wp i * wm i = 0 := by
        rcases le_total (w i) 0 with h | h
        · simp [wp, max_eq_right h]
        · simp [wm, max_eq_right (by linarith : -w i ≤ 0)]
      rw [show wp i * (L.GReal i i * wm i) = (wp i * wm i) * L.GReal i i by ring, h0, zero_mul]
    · have hG : 0 ≤ L.GReal i j := by simp only [GReal, Matrix.map_apply]; exact_mod_cast L.offdiag_nonneg i j hij
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hG (le_max_right _ _))
  have hW_wm : L.excInter w wm ≤ 0 := by
    have hsum : L.excInter w wm = ∑ i : Fin (t + 1), wm i * L.excInter w (Pi.single (M := fun _ => ℝ) i 1) := by
      rw [L.excInter_symm]; show wm ⬝ᵥ L.GReal.mulVec w = _; rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [L.excInter_single_right]
    rw [hsum]; refine Finset.sum_nonpos fun i _ => ?_
    by_cases hlast : i = Fin.last t
    · subst hlast; rw [show wm (Fin.last t) = 0 by simp [wm, w, W_last_zero L C], zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (W_inter_E_lt L C i hlast)
  have hwm_zero : wm = 0 := by
    by_contra hne
    have h1 : L.excInter w wm = L.excInter wp wm - L.excInter wm wm := by conv_lhs => rw [hdecomp]; exact L.excInter_sub_left wp wm wm
    linarith [L.excInter_self_neg hne]
  intro i; have hi' : w i = wp i := by have := congr_fun hdecomp i; simp only [Pi.sub_apply, congr_fun hwm_zero i, Pi.zero_apply, sub_zero] at this; exact this
  change 0 ≤ w i; rw [hi']; exact le_max_right _ _

/-- **Full Bézout bound `eq:bezout`** (`main.tex` lines 1511–1525). -/
theorem bezout_second (L : ExceptionalLattice t) (C D : PlaneCurveClass L) :
    C.val * D.val / L.beta ≤ -(L.excInter C.V D.V) := by
  have h1 : 0 ≤ -(L.excInter (W L C) (W L D)) := by
    have hsum : -(L.excInter (W L C) (W L D)) = ∑ i : Fin (t + 1), W L C i * (-(L.excInter (W L D) (Pi.single (M := fun _ => ℝ) i 1))) := by
      have hdef : -(L.excInter (W L C) (W L D)) = -(∑ i : Fin (t + 1), W L C i * L.GReal.mulVec (W L D) i) := rfl
      rw [hdef, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [L.excInter_single_right]; ring
    rw [hsum]; refine Finset.sum_nonneg fun i _ => ?_
    by_cases hlast : i = Fin.last t
    · subst hlast; rw [W_last_zero L C, zero_mul]
    · refine mul_nonneg (W_nonneg L C i) ?_
      unfold W; rw [L.excInter_sub_left, L.excInter_smul_left, L.excInter_single_right,
        show L.excInter L.dualVec (Pi.single (M := fun _ => ℝ) i 1) = 0 by rw [L.excInter_single_right, L.dualVec_eq i, neg_eq_zero, Pi.single_eq_of_ne hlast], mul_zero, sub_zero]
      linarith [D.strict_nonneg i]
  rw [neg_W_inter_W L C D] at h1; linarith

theorem bezout (C D : PlaneCurveClass L) (hstrict : 0 ≤ L.inter C.strictClass D.strictClass) :
    C.deg * D.deg ≥ -(L.excInter C.V D.V) ∧ -(L.excInter C.V D.V) ≥ C.val * D.val / L.beta := by
  refine ⟨?_, bezout_second L C D⟩
  have hexp : L.inter C.strictClass D.strictClass = C.deg * D.deg + L.excInter C.V D.V := by
    simp only [inter, strictClass, excInter]; rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  linarith

/-- **Uniqueness of maximal ratio curve** (`main.tex` lines 1527–1528). -/
theorem unique_maximal_ratio_curve {Curve : Type*} (cClass : Curve → PlaneCurveClass L)
    (hdistinct : ∀ {A B : Curve}, A ≠ B → 0 ≤ L.inter (cClass A).strictClass (cClass B).strictClass)
    {C D : Curve} (hC : L.s < (cClass C).val / (cClass C).deg) (hD : L.s < (cClass D).val / (cClass D).deg) : C = D := by
  by_contra hne
  have hb := (div_le_iff₀ L.beta_pos).mp ((bezout L (cClass C) (cClass D) (hdistinct hne)).2.trans (bezout L (cClass C) (cClass D) (hdistinct hne)).1)
  have h1 : L.s * (cClass C).deg < (cClass C).val := (lt_div_iff₀ (cClass C).deg_pos).mp hC
  have h2 : L.s * (cClass D).deg < (cClass D).val := (lt_div_iff₀ (cClass D).deg_pos).mp hD
  have hmul : L.s ^ 2 * ((cClass C).deg * (cClass D).deg) < (cClass C).val * (cClass D).val := by
    have := mul_lt_mul'' h1 h2 (mul_nonneg L.s_pos.le (cClass C).deg_pos.le) (mul_nonneg L.s_pos.le (cClass D).deg_pos.le); linarith
  rw [L.s_sq] at hmul; linarith

/-- **Eigenvaluation ratio identity `eq:ratio`** (`main.tex` lines 1528–1533). -/
theorem eigen_ratio_eq {ι : Type*} (sFin : Finset ι) (m : ι → ℕ)
    (C : ι → PlaneCurveClass L) (C₀ : PlaneCurveClass L) {d : ℕ} (hd : 0 < d)
    (hdeg : ∑ α ∈ sFin, (m α : ℝ) * (C α).deg = (d : ℝ) * C₀.deg)
    (hval : ∑ α ∈ sFin, (m α : ℝ) * (C α).val = (d : ℝ) * C₀.val) :
    (∑ α ∈ sFin, (m α : ℝ) * (C α).val) / (∑ α ∈ sFin, (m α : ℝ) * (C α).deg) = C₀.val / C₀.deg := by
  rw [hval, hdeg, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- **Nefness of `F` and global ratio upper bound `v(C) ≤ s · deg C`** (`main.tex` lines 1527–1536). -/
theorem nef_of_pullback_no_totally_invariant {Curve : Type*} (cClass : Curve → PlaneCurveClass L)
    (hdistinct : ∀ {A B : Curve}, A ≠ B → 0 ≤ L.inter (cClass A).strictClass (cClass B).strictClass) {d : ℕ}
    (hpull : ∀ C₀ : Curve, ∃ (ι : Type) (_ : Fintype ι) (sFin : Finset ι) (m : ι → ℕ) (comp : ι → Curve),
      sFin.Nonempty ∧ (∀ α ∈ sFin, 0 < m α) ∧
      (∑ α ∈ sFin, (m α : ℝ) * (cClass (comp α)).deg = (d : ℝ) * (cClass C₀).deg) ∧
      (∑ α ∈ sFin, (m α : ℝ) * (cClass (comp α)).val = (d : ℝ) * (cClass C₀).val))
    (hno_inv : ∀ C₀ : Curve, ∀ m : ℕ, 0 < m → (m : ℝ) * (cClass C₀).deg = (d : ℝ) * (cClass C₀).deg →
      (m : ℝ) * (cClass C₀).val = (d : ℝ) * (cClass C₀).val → False) :
    ∀ C : Curve, 0 ≤ L.inter L.classF (cClass C).strictClass ∧ (cClass C).val ≤ L.s * (cClass C).deg := by
  have hno_gt : ∀ C₀ : Curve, ¬ (L.s < (cClass C₀).val / (cClass C₀).deg) := by
    intro C₀ hgt; obtain ⟨ι, _, sFin, m, comp, hne, hmpos, hdeg, hval⟩ := hpull C₀
    have hall_eq : ∀ α ∈ sFin, comp α = C₀ := fun α hα => by
      have hcancel : (cClass C₀).deg * ((cClass C₀).val / (cClass C₀).deg) = (cClass C₀).val := by field_simp [(cClass C₀).deg_pos.ne']
      have hα_gt : L.s < (cClass (comp α)).val / (cClass (comp α)).deg := by
        by_contra hle; push Not at hle
        have hsum_lt : ∑ β ∈ sFin, (m β : ℝ) * (cClass (comp β)).val <
            (∑ β ∈ sFin, (m β : ℝ) * (cClass (comp β)).deg) * ((cClass C₀).val / (cClass C₀).deg) := by
          rw [Finset.sum_mul]; refine Finset.sum_lt_sum ?_ ⟨α, hα, ?_⟩
          · intro β _; by_cases hβ : L.s < (cClass (comp β)).val / (cClass (comp β)).deg
            · rw [unique_maximal_ratio_curve L cClass hdistinct hβ hgt, mul_assoc, hcancel]
            · push Not at hβ; have h1 := (div_le_iff₀ (cClass (comp β)).deg_pos).mp (hβ.trans hgt.le); nlinarith [Nat.cast_nonneg (α := ℝ) (m β)]
          · have h1 := (div_lt_iff₀ (cClass (comp α)).deg_pos).mp (lt_of_le_of_lt hle hgt)
            have hmα : (0 : ℝ) < (m α : ℝ) := Nat.cast_pos.mpr (hmpos α hα); nlinarith
        rw [hdeg, hval, mul_assoc, hcancel] at hsum_lt; exact lt_irrefl _ hsum_lt
      exact unique_maximal_ratio_curve L cClass hdistinct hα_gt hgt
    have hsum_eq : ∀ f : PlaneCurveClass L → ℝ,
        ∑ α ∈ sFin, (m α : ℝ) * f (cClass (comp α)) = ((∑ α ∈ sFin, m α : ℕ) : ℝ) * f (cClass C₀) := fun f => by
      rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun α hα => by rw [hall_eq α hα]
    exact hno_inv C₀ (∑ α ∈ sFin, m α) (Finset.sum_pos hmpos hne) (by rw [← hsum_eq _, hdeg]) (by rw [← hsum_eq _, hval])
  intro C; have h1 := (div_le_iff₀ (cClass C).deg_pos).mp (not_lt.mp (hno_gt C))
  refine ⟨?_, h1⟩; rw [(cClass C).F_inter_strict]; linarith
end PlaneCurveClass

/-! ## Part 3: Canonical Intersection `K_S · F = -3s + a_t ≤ -1` -/

/-- Canonical class `K_S = -3 H + ∑_i a_i E_i` on `S`, `K_S · F = -3 s + a_t ≤ -1` (`main.tex` line 1553). -/
def canonicalClass {t : ℕ} (a : Fin (t + 1) → ℝ) : NS t := (-3, a)
theorem canonical_inter_F (L : ExceptionalLattice t) (a : Fin (t + 1) → ℝ) :
    L.inter (canonicalClass a) L.classF = -3 * L.s + a (Fin.last t) := by
  have h1 : a ⬝ᵥ L.GReal.mulVec (-L.dualVec) = a (Fin.last t) := by
    rw [Matrix.mulVec_neg, L.neg_GReal_mulVec_dualVec]; simp [dotProduct, Pi.single_apply]
  unfold inter canonicalClass classF excInter; rw [h1]
theorem canonical_intersection_le_neg_one (L : ExceptionalLattice t) (a : Fin (t + 1) → ℝ) {d : ℕ} (hd : 2 ≤ d)
    (vRf : ℝ) (hjac : a (Fin.last t) + vRf = ((d : ℝ) - 1) + (d : ℝ) * a (Fin.last t))
    (hvRf : vRf ≤ L.s * (3 * ((d : ℝ) - 1))) : L.inter (canonicalClass a) L.classF ≤ -1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd]
  have ha : a (Fin.last t) + 1 ≤ 3 * L.s := le_of_mul_le_mul_left (by linarith : ((d : ℝ) - 1) * (a (Fin.last t) + 1) ≤ ((d : ℝ) - 1) * (3 * L.s)) hd_pos
  rw [canonical_inter_F L a]; linarith

/-! ## Part 4: Diophantine Approximation, Irrationality Contradiction, and Linear Growth of `h^0(mF)` -/

/-- Fractional part `x - ⌊x⌋`. -/
def fracPart (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ)
lemma fracPart_pos_of_irrational_mul {s : ℝ} (hs : Irrational s) {k : ℕ} (hk : 0 < k) : 0 < fracPart ((k : ℝ) * s) := by
  unfold fracPart; refine lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _)) fun heq => ?_
  exact hs ⟨((⌊(k : ℝ) * s⌋ : ℤ) : ℚ) / (k : ℚ), by have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; push_cast; rw [div_eq_iff hk0]; linarith⟩
lemma inv_fracPart_irrational_mul {s : ℝ} (hs : Irrational s) {k : ℕ} (hk : 0 < k) :
    ∀ n : ℤ, (1 : ℝ) / fracPart ((k : ℝ) * s) ≠ (n : ℝ) := by
  intro n heq; have hpos := fracPart_pos_of_irrational_mul hs hk
  have hn0 : n ≠ 0 := fun h0 => by subst h0; simp at heq; exact hpos.ne' heq
  have hn0R : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
  have hε : fracPart ((k : ℝ) * s) = 1 / (n : ℝ) := by
    have := congr_arg (fun x => x * (n : ℝ)) heq; field_simp [hpos.ne', hn0R] at this; rw [eq_div_iff hn0R]; exact this.symm
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine hs ⟨(((n : ℤ) * ⌊(k : ℝ) * s⌋ + 1 : ℤ) : ℚ) / ((n * (k : ℤ) : ℤ) : ℚ), ?_⟩
  push_cast; field_simp [hn0R, hk0]; have : (n : ℝ) * fracPart ((k : ℝ) * s) = 1 := by rw [hε]; field_simp [hn0R]
  unfold fracPart at this; linarith

lemma fracPart_next_step {s : ℝ} (hs : Irrational s) {k : ℕ} (hk : 0 < k) :
    let b : ℕ := ⌈(1 : ℝ) / fracPart ((k : ℝ) * s)⌉₊
    2 ≤ b ∧ (b : ℝ) - 1 < (1 : ℝ) / fracPart ((k : ℝ) * s) ∧
    fracPart (((k * b : ℕ) : ℝ) * s) = (b : ℝ) * fracPart ((k : ℝ) * s) - 1 ∧
    0 < fracPart (((k * b : ℕ) : ℝ) * s) ∧ fracPart (((k * b : ℕ) : ℝ) * s) < fracPart ((k : ℝ) * s) := by
  set ε := fracPart ((k : ℝ) * s); have hε_pos : 0 < ε := fracPart_pos_of_irrational_mul hs hk
  have hε_lt1 : ε < 1 := by unfold ε fracPart; linarith [Int.lt_floor_add_one ((k : ℝ) * s)]
  set b : ℕ := ⌈(1 : ℝ) / ε⌉₊
  have hb_ge2 : 2 ≤ b := by
    have : (1 : ℕ) < b := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; exact lt_of_lt_of_le ((one_lt_div hε_pos).mpr hε_lt1) (Nat.le_ceil _)
    omega
  have hlt_ceil : (1 : ℝ) / ε < (b : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil _) (fun heq => inv_fracPart_irrational_mul hs hk b (by simpa using heq))
  have hfloor_le : ((b : ℝ) - 1) < (1 : ℝ) / ε := by have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ε); linarith
  have h1_lt : 1 < (b : ℝ) * ε := by linarith [(div_lt_iff₀ hε_pos).mp hlt_ceil]
  have hb1_lt : ((b : ℝ) - 1) * ε < 1 := by linarith [(lt_div_iff₀ hε_pos).mp hfloor_le]
  have hks : ((k * b : ℕ) : ℝ) * s = (b : ℝ) * (⌊(k : ℝ) * s⌋ : ℝ) + (b : ℝ) * ε := by
    have hdef : ε = (k : ℝ) * s - (⌊(k : ℝ) * s⌋ : ℝ) := rfl; push_cast; nlinarith
  have hfl : ⌊((k * b : ℕ) : ℝ) * s⌋ = (b : ℤ) * ⌊(k : ℝ) * s⌋ + 1 := by
    rw [Int.floor_eq_iff]; constructor <;> rw [hks] <;> simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    · linarith
    · have : 0 < (b : ℝ) * (1 - ε) := mul_pos (by positivity : (0 : ℝ) < b) (sub_pos.mpr hε_lt1)
      rw [mul_sub, mul_one] at this; linarith
  have hval : fracPart (((k * b : ℕ) : ℝ) * s) = (b : ℝ) * ε - 1 := by
    unfold fracPart; rw [hfl, hks]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]; ring
  dsimp only; rw [hval]; exact ⟨hb_ge2, hfloor_le, rfl, by linarith, by linarith⟩

private def approxSeq (s : ℝ) : ℕ → ℕ → ℕ
  | m₀, 0 => m₀
  | m₀, n + 1 => let k := approxSeq s m₀ n; k * ⌈(1 : ℝ) / fracPart ((k : ℝ) * s)⌉₊

private lemma exists_forall_ge_forall_mem_not_mem {α : Type*} {P : ℕ → α → Prop} :
    ∀ S : Finset α, (∀ a ∈ S, ∃ N : ℕ, ∀ n ≥ N, ¬ P n a) → ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ S, ¬ P n a
  | S, hS => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ _ ha => (Finset.notMem_empty _ ha).elim⟩
    | @insert a T _ ih =>
      obtain ⟨N₁, hN₁⟩ := hS a (Finset.mem_insert_self a T)
      obtain ⟨N₂, hN₂⟩ := ih fun b hb => hS b (Finset.mem_insert_of_mem hb)
      exact ⟨max N₁ N₂, fun n hn b hb => (Finset.mem_insert.mp hb).elim
        (fun h => h ▸ hN₁ n (le_trans (le_max_left _ _) hn)) (fun hbT => hN₂ n (le_trans (le_max_right _ _) hn) b hbT)⟩

/-- **Diophantine approximation sequence** (`main.tex` lines 1558–1559). -/
theorem exists_seq_frac_tendsto_zero {s : ℝ} (hs_irr : Irrational s) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧ (∀ n, m n < m (n + 1)) ∧
      (∀ n, 0 < fracPart ((m n : ℝ) * s)) ∧ Tendsto (fun n => fracPart ((m n : ℝ) * s)) atTop (nhds 0) := by
  let m : ℕ → ℕ := approxSeq s 1
  have hm_rec : ∀ n, m (n + 1) = m n * ⌈(1 : ℝ) / fracPart ((m n : ℝ) * s)⌉₊ := fun _ => rfl
  have hgood : ∀ n, 0 < m n ∧ 0 < fracPart ((m n : ℝ) * s) := fun n => by
    induction n with
    | zero => exact ⟨Nat.one_pos, by change 0 < fracPart (((1 : ℕ) : ℝ) * s); exact fracPart_pos_of_irrational_mul hs_irr Nat.one_pos⟩
    | succ n ih => have hst := fracPart_next_step hs_irr ih.1; rw [hm_rec n]; exact ⟨Nat.mul_pos ih.1 (by have := hst.1; omega), hst.2.2.2.1⟩
  have hinc : ∀ n, m n < m (n + 1) := fun n => by have hst := fracPart_next_step hs_irr (hgood n).1; rw [hm_rec n]; exact lt_mul_of_one_lt_right (hgood n).1 (by have := hst.1; omega)
  have hdec : ∀ n, fracPart ((m (n + 1) : ℝ) * s) < fracPart ((m n : ℝ) * s) := fun n => by simpa [hm_rec n] using (fracPart_next_step hs_irr (hgood n).1).2.2.2.2
  have hlt1 : ∀ n, fracPart ((m n : ℝ) * s) < 1 := fun n => by unfold fracPart; linarith [Int.lt_floor_add_one ((m n : ℝ) * s)]
  have htend : Tendsto (fun n => fracPart ((m n : ℝ) * s)) atTop (nhds (⨅ n, fracPart ((m n : ℝ) * s))) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => (hdec n).le) ⟨0, by rintro _ ⟨n, rfl⟩; exact (hgood n).2.le⟩
  refine ⟨m, fun n => (hgood n).1, hinc, fun n => (hgood n).2, ?_⟩
  suffices h0 : (⨅ n, fracPart ((m n : ℝ) * s)) = 0 by rwa [h0] at htend
  set L := ⨅ n, fracPart ((m n : ℝ) * s)
  have hL_nonneg : 0 ≤ L := le_ciInf fun n => (hgood n).2.le
  have hL_le : ∀ n, L ≤ fracPart ((m n : ℝ) * s) := fun n => ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (hgood k).2.le⟩ n
  have hL_lt : ∀ n, L < fracPart ((m n : ℝ) * s) := fun n => lt_of_le_of_lt (hL_le (n + 1)) (hdec n)
  by_contra hne; have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne); let B : ℕ := ⌈(1 : ℝ) / L⌉₊
  have hbound : ∀ n, ⌈(1 : ℝ) / fracPart ((m n : ℝ) * s)⌉₊ ∈ Finset.Icc 2 B := fun n => by
    rw [Finset.mem_Icc]; refine ⟨?_, Nat.ceil_mono (one_div_le_one_div_of_le hL_pos (hL_le n))⟩
    have : (1 : ℕ) < ⌈(1 : ℝ) / fracPart ((m n : ℝ) * s)⌉₊ := by rw [← Nat.cast_lt (α := ℝ)]; push_cast; exact lt_of_lt_of_le ((one_lt_div (hgood n).2).mpr (hlt1 n)) (Nat.le_ceil _)
    omega
  have hev_b : ∀ b ∈ Finset.Icc 2 B, ∃ N : ℕ, ∀ n ≥ N, ⌈(1 : ℝ) / fracPart ((m n : ℝ) * s)⌉₊ ≠ b := fun b hb => by
    by_contra hnot; push Not at hnot; choose seq hseq_ge hseq_eq using hnot
    have hseq_top : Tendsto seq atTop atTop := tendsto_atTop_mono hseq_ge tendsto_id
    have h1 := htend.comp hseq_top
    have h2 : Tendsto (fun k => fracPart ((m (seq k + 1) : ℝ) * s)) atTop (nhds L) := (htend.comp (tendsto_add_atTop_nat 1)).comp hseq_top
    have heq_fn : (fun k => fracPart ((m (seq k + 1) : ℝ) * s)) = fun k => (b : ℝ) * fracPart ((m (seq k) : ℝ) * s) - 1 := by
      ext k; have hst := (fracPart_next_step hs_irr (hgood (seq k)).1).2.2.1; rw [← hm_rec (seq k), hseq_eq k] at hst; exact hst
    rw [heq_fn] at h2
    have hlim : ((b : ℝ) - 1) * L = 1 := by have hL2 : L = (b : ℝ) * L - 1 := tendsto_nhds_unique h2 ((h1.const_mul (b : ℝ)).sub tendsto_const_nhds); linarith
    have hst := (fracPart_next_step hs_irr (hgood (seq 0)).1).2.1
    have hε0 := fracPart_pos_of_irrational_mul hs_irr (hgood (seq 0)).1
    have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (b : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hb).1]
    have hgt1 : 1 < ((b : ℝ) - 1) * fracPart ((m (seq 0) : ℝ) * s) := by have := mul_lt_mul_of_pos_left (hL_lt (seq 0)) hb1; linarith
    have hlt1' : ((b : ℝ) - 1) * fracPart ((m (seq 0) : ℝ) * s) < 1 := by rw [hseq_eq 0] at hst; exact (lt_div_iff₀ hε0).mp hst
    linarith
  obtain ⟨N, hN⟩ := exists_forall_ge_forall_mem_not_mem (Finset.Icc 2 B) hev_b
  exact (hN N le_rfl _ (hbound N)) rfl

/-- Integral divisor class `c H - ∑_i (z i) E_i` in `NS(S)`. -/
def intDivClass {t : ℕ} (c : ℤ) (z : Fin (t + 1) → ℤ) : NS t := ((c : ℝ), fun i => -(z i : ℝ))

/-- Surface cohomology package isolating ONLY Serre duality vanishing, surface Riemann–Roch,
and nefness of `F` on effective divisors. -/
structure SurfaceCohomology {t : ℕ} (L : ExceptionalLattice t) where
  a : Fin (t + 1) → ℝ
  K_inter_F_le : L.inter (canonicalClass a) L.classF ≤ -1
  chi0 : ℝ
  h0 : ℤ → (Fin (t + 1) → ℤ) → ℕ
  h1 : ℤ → (Fin (t + 1) → ℤ) → ℕ
  h2 : ℤ → (Fin (t + 1) → ℤ) → ℕ
  serre_vanish : ∀ (c : ℤ) (z : Fin (t + 1) → ℤ), L.inter (canonicalClass a - intDivClass c z) classH < 0 → h2 c z = 0
  riemann_roch : ∀ (c : ℤ) (z : Fin (t + 1) → ℤ),
    ((h0 c z : ℝ) - (h1 c z : ℝ) + (h2 c z : ℝ)) = chi0 + (L.inter (intDivClass c z) (intDivClass c z) - L.inter (canonicalClass a) (intDivClass c z)) / 2
  nef_effective : ∀ (c : ℤ) (z : Fin (t + 1) → ℤ), 0 < h0 c z → 0 ≤ L.inter L.classF (intDivClass c z)

/-- Intersections of `L_m = ⌊m s⌋ H - m Z = m F - ε_m H` (`main.tex` lines 1559–1565). -/
theorem irrational_Lm_identities (L : ExceptionalLattice t) (a : Fin (t + 1) → ℝ)
    (hKF : L.inter (canonicalClass a) L.classF ≤ -1) (m : ℕ) :
    let a_m : ℤ := ⌊(m : ℝ) * L.s⌋; let eps : ℝ := fracPart ((m : ℝ) * L.s)
    let Lm : NS t := intDivClass a_m (fun i => (m : ℤ) * L.dualVecInt i)
    L.inter L.classF Lm = -L.s * eps ∧ L.inter (canonicalClass a - Lm) classH = -(3 + (a_m : ℝ)) ∧
    Lm = (m : ℝ) • L.classF - eps • classH ∧
    L.inter Lm Lm - L.inter (canonicalClass a) Lm ≥ (m : ℝ) * (1 - 2 * L.s * eps) + eps ^ 2 - 3 * eps := by
  intro a_m eps Lm
  have h1 : Lm = (m : ℝ) • L.classF - eps • classH := Prod.ext
    (by change (a_m : ℝ) = (m : ℝ) * L.s - eps * 1; simp only [eps, fracPart, a_m]; ring)
    (by ext i; change -((m : ℤ) * L.dualVecInt i : ℤ) = (m : ℝ) * (-L.dualVec i) - eps * 0; push_cast; rw [L.dualVec_eq_int]; ring)
  have hFH : L.inter L.classF classH = L.s := by unfold inter classF classH excInter; simp
  have hHF : L.inter classH L.classF = L.s := by rw [L.inter_symm, hFH]
  have hHH : L.inter classH classH = 1 := by unfold inter classH excInter; simp
  have hKH : L.inter (canonicalClass a) classH = -3 := by unfold inter canonicalClass classH excInter; simp
  have hFLm : L.inter L.classF Lm = -L.s * eps := by rw [h1]; simp only [L.inter_sub_right, L.inter_smul_right, L.F_inter_F, hFH]; ring
  have hKLm : L.inter (canonicalClass a - Lm) classH = -(3 + (a_m : ℝ)) := by
    rw [L.inter_sub_left, hKH, show L.inter Lm classH = (a_m : ℝ) by unfold inter Lm intDivClass classH excInter; simp]; ring
  have hchi : L.inter Lm Lm - L.inter (canonicalClass a) Lm ≥ (m : ℝ) * (1 - 2 * L.s * eps) + eps ^ 2 - 3 * eps := by
    have hLm2 : L.inter Lm Lm = -2 * (m : ℝ) * L.s * eps + eps ^ 2 := by
      rw [h1]; simp only [L.inter_sub_left, L.inter_sub_right, L.inter_smul_left, L.inter_smul_right, L.F_inter_F, hFH, hHF, hHH]; ring
    have hKL : L.inter (canonicalClass a) Lm = (m : ℝ) * L.inter (canonicalClass a) L.classF - eps * L.inter (canonicalClass a) classH := by
      rw [h1, L.inter_sub_right, L.inter_smul_right, L.inter_smul_right]
    rw [hLm2, hKL, hKH]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨hFLm, hKLm, h1, hchi⟩

/-- Along the Diophantine sequence, `L_{m_n}² - K_S · L_{m_n} → +∞` (`main.tex` line 1564). -/
theorem irrational_Lm_chi_tendsto_atTop (L : ExceptionalLattice t) (a : Fin (t + 1) → ℝ)
    (hKF : L.inter (canonicalClass a) L.classF ≤ -1) (hs_irr : Irrational L.s) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧ Tendsto (fun n =>
      let Lm : NS t := intDivClass ⌊(m n : ℝ) * L.s⌋ (fun i => ((m n : ℤ) * L.dualVecInt i))
      L.inter Lm Lm - L.inter (canonicalClass a) Lm) atTop atTop := by
  obtain ⟨m, hm_pos, hm_inc, _, htend_eps⟩ := exists_seq_frac_tendsto_zero hs_irr; refine ⟨m, hm_pos, ?_⟩
  have hm_top : Tendsto (fun n : ℕ => (m n : ℝ)) atTop atTop := by
    have hge : ∀ n : ℕ, n ≤ m n := fun n => by induction n with | zero => exact Nat.zero_le _ | succ n ih => have := hm_inc n; omega
    exact tendsto_atTop_mono (fun n => by exact_mod_cast hge n) tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n in atTop, (m n : ℝ) / 4 - 1 ≤
      let Lm : NS t := intDivClass ⌊(m n : ℝ) * L.s⌋ (fun i => ((m n : ℤ) * L.dualVecInt i))
      L.inter Lm Lm - L.inter (canonicalClass a) Lm := by
    have hs := L.s_pos
    have hsmall : ∀ᶠ n in atTop, fracPart ((m n : ℝ) * L.s) < 1 / (4 * L.s + 6) :=
      htend_eps.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * L.s + 6)))
    filter_upwards [hsmall] with n hn; set eps := fracPart ((m n : ℝ) * L.s)
    have hε0 : 0 < eps := fracPart_pos_of_irrational_mul hs_irr (hm_pos n)
    have hprod : eps * (4 * L.s + 6) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * L.s + 6)).mp hn
    have hε_half : 1 / 2 ≤ 1 - 2 * L.s * eps := by nlinarith [hs, hε0]
    have hε_small : eps ≤ 1 / 6 := by nlinarith [hs, hε0]
    have hlow := (irrational_Lm_identities L a hKF (m n)).2.2.2
    have h1 := mul_le_mul_of_nonneg_left hε_half (Nat.cast_nonneg (α := ℝ) (m n)); dsimp only; nlinarith
  have hlow_top : Tendsto (fun n : ℕ => (m n : ℝ) / 4 - 1) atTop atTop := by
    have hdiv : Tendsto (fun n : ℕ => (m n : ℝ) / 4) atTop atTop := hm_top.atTop_div_const (by norm_num : (0 : ℝ) < 4)
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hdiv
  exact tendsto_atTop_mono' atTop hev hlow_top

/-- **Integrality of `s = √β ∈ ℕ₊`** (`main.tex` lines 1558–1569). -/
theorem s_is_pos_nat (L : ExceptionalLattice t) (C : SurfaceCohomology L) :
    ¬ Irrational L.s ∧ ∃ k : ℕ, 0 < k ∧ (k : ℝ) = L.s := by
  have hnot : ¬ Irrational L.s := by
    intro hirr; obtain ⟨m, hm_pos, htop⟩ := irrational_Lm_chi_tendsto_atTop L C.a C.K_inter_F_le hirr
    have hpos_ev := (tendsto_atTop_add_const_right _ C.chi0
      (htop.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually (eventually_gt_atTop 0)
    obtain ⟨n, hn⟩ := hpos_ev.exists; dsimp only at hn
    set a_m : ℤ := ⌊(m n : ℝ) * L.s⌋; set z_m : Fin (t + 1) → ℤ := fun i => (m n : ℤ) * L.dualVecInt i
    have hid := irrational_Lm_identities L C.a C.K_inter_F_le (m n)
    have hFL : L.inter L.classF (intDivClass a_m z_m) < 0 := by rw [hid.1]; nlinarith [L.s_pos, fracPart_pos_of_irrational_mul hirr (hm_pos n)]
    have h2zero : C.h2 a_m z_m = 0 := C.serre_vanish a_m z_m (by
      rw [hid.2.1]; have ha0 : (0 : ℝ) ≤ (a_m : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) L.s_pos.le)
      linarith)
    have hrr := C.riemann_roch a_m z_m; rw [h2zero] at hrr
    have hh0_pos : 0 < C.h0 a_m z_m := by
      have : (0 : ℝ) < C.h0 a_m z_m := by linarith [Nat.cast_nonneg (α := ℝ) (C.h1 a_m z_m)]
      exact_mod_cast this
    linarith [C.nef_effective a_m z_m hh0_pos]
  obtain ⟨b, _, hb_eq, _⟩ := L.beta_pos_int
  have hrat : ∃ q : ℚ, (q : ℝ) = L.s := by by_contra h; exact hnot (fun ⟨q, hq⟩ => h ⟨q, hq⟩)
  obtain ⟨q, hq⟩ := hrat
  have hpos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact L.s_pos
    exact_mod_cast this
  have hsq_q : (q.num : ℤ) ^ 2 = b * (q.den : ℤ) ^ 2 := by
    have hsq : (q : ℝ) ^ 2 = (b : ℝ) := by rw [hq, L.s_sq, hb_eq]
    rw [Rat.cast_def, div_pow, div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz))] at hsq; exact_mod_cast hsq
  have hden1 : q.den = 1 := by
    have hcopZ : IsCoprime (q.num : ℤ) (q.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using q.reduced)
    have hcop2 : IsCoprime ((q.num : ℤ) ^ 2) ((q.den : ℤ) ^ 2) := hcopZ.pow
    obtain ⟨u, v, huv⟩ := hcop2
    have hle : (q.den : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd one_pos ⟨u * b + v, by linear_combination u * hsq_q - huv⟩
    have : q.den ^ 2 ≤ 1 := by exact_mod_cast hle
    nlinarith [q.pos]
  have hk_pos : 0 < q.num := Rat.num_pos.mpr hpos
  exact ⟨hnot, q.num.toNat, by omega, by
    have h1 : (q.num.toNat : ℝ) = ((q.num : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
    rw [h1, ← hq]; simp [Rat.cast_def, hden1]⟩

/-- **Linear growth of `h⁰(m F)`** (`main.tex` lines 1569–1570). -/
theorem h0_mF_linear_growth (L : ExceptionalLattice t) (C : SurfaceCohomology L)
    {k : ℕ} (hks : (k : ℝ) = L.s) (m : ℕ) :
    C.h2 ((m * k : ℕ) : ℤ) (fun i => (m : ℤ) * L.dualVecInt i) = 0 ∧
    C.chi0 + (m : ℝ) / 2 ≤ (C.h0 ((m * k : ℕ) : ℤ) (fun i => (m : ℤ) * L.dualVecInt i) : ℝ) := by
  set z_m : Fin (t + 1) → ℤ := fun i => (m : ℤ) * L.dualVecInt i
  have hclass : intDivClass ((m * k : ℕ) : ℤ) z_m = (m : ℝ) • L.classF := Prod.ext
    (by change ((m * k : ℕ) : ℝ) = (m : ℝ) * L.s; rw [← hks]; push_cast; ring)
    (by ext i; change -((m : ℤ) * L.dualVecInt i : ℤ) = (m : ℝ) * (-L.dualVec i); push_cast; rw [L.dualVec_eq_int]; ring)
  have hKH : L.inter (canonicalClass C.a) classH = -3 := by unfold inter canonicalClass classH excInter; simp
  have hFH : L.inter L.classF classH = L.s := by unfold inter classF classH excInter; simp
  have h2zero : C.h2 ((m * k : ℕ) : ℤ) z_m = 0 := C.serre_vanish _ _
    (by rw [L.inter_sub_left, hKH, hclass, L.inter_smul_left, hFH]; nlinarith [Nat.cast_nonneg (α := ℝ) m, L.s_pos])
  have hrr := C.riemann_roch ((m * k : ℕ) : ℤ) z_m; rw [h2zero] at hrr
  have hchi : L.inter (intDivClass ((m * k : ℕ) : ℤ) z_m) (intDivClass ((m * k : ℕ) : ℤ) z_m) -
      L.inter (canonicalClass C.a) (intDivClass ((m * k : ℕ) : ℤ) z_m) ≥ (m : ℝ) := by
    rw [hclass, L.inter_smul_left, L.inter_smul_right, L.F_inter_F, L.inter_smul_right]; nlinarith [Nat.cast_nonneg (α := ℝ) m, C.K_inter_F_le]
  exact ⟨h2zero, by linarith [Nat.cast_nonneg (α := ℝ) (C.h1 ((m * k : ℕ) : ℤ) z_m)]⟩

/-! ## Part 5: Hodge Index on `F^⊥`, Pencil `|M|`, Invariance, Dabija–Jonsson, and `prop_pencil` -/

/-- **Hodge index theorem on `F^⊥`** (`main.tex` lines 1574–1576). -/
theorem hodge_index_F_perp (L : ExceptionalLattice t) (M : NS t) (hFM : L.inter L.classF M = 0) :
    L.inter M M ≤ 0 ∧ (L.inter M M = 0 ↔ ∃ c : ℝ, M = (c * L.s, -(c • L.dualVec))) := by
  rcases M with ⟨a, W⟩
  set z := L.excInter L.dualVec W; set dZ := L.excInter L.dualVec L.dualVec; set dW := L.excInter W W
  set B := -dZ; have hB : 0 < B := L.beta_pos
  have hBs : B = L.s ^ 2 := by rw [L.s_sq]; change -dZ = -(L.excInter L.dualVec L.dualVec); rfl
  have hdZ : L.excInter L.dualVec L.dualVec = -B := by change dZ = -(-dZ); exact (neg_neg dZ).symm
  have hdZ_def : dZ = -B := by change dZ = -(-dZ); exact (neg_neg dZ).symm
  have hZ : L.dualVec ⬝ᵥ L.GReal *ᵥ L.dualVec = dZ := rfl
  have hW : W ⬝ᵥ L.GReal *ᵥ W = dW := rfl
  have hZW : L.dualVec ⬝ᵥ L.GReal *ᵥ W = z := rfl
  have hsymW : W ⬝ᵥ L.GReal *ᵥ L.dualVec = z := (L.excInter_symm L.dualVec W).symm
  have hFM' : L.s * a = z := by
    simp only [inter, classF, excInter] at hFM; have hneg : -L.dualVec ⬝ᵥ L.GReal *ᵥ W = -z := by rw [neg_dotProduct]; rfl
    linarith
  let u : Fin (t + 1) → ℝ := z • L.dualVec + B • W
  have hu : L.excInter u u ≤ 0 := by
    by_cases h : u = 0
    · rw [h]; simp [excInter]
    · exact (L.excInter_self_neg h).le
  have hexp : L.excInter u u = B * (z ^ 2 - B * (-dW)) := by
    have h1 : L.excInter u u = z ^ 2 * dZ + 2 * z * B * z + B ^ 2 * dW := by
      simp only [u, excInter, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]; rw [hZ, hW, hZW, hsymW]; ring
    rw [h1, hdZ_def]; ring
  have hCS : z ^ 2 ≤ B * (-dW) := by nlinarith [hB, hu, hexp]
  have hle0 : L.inter (a, W) (a, W) ≤ 0 := by
    have hsq_le : L.s ^ 2 * L.inter (a, W) (a, W) ≤ 0 := by
      have h1 : L.s ^ 2 * L.inter (a, W) (a, W) = z ^ 2 - B * (-dW) := by change L.s ^ 2 * (a * a + dW) = _; rw [← hBs, ← hFM']; nlinarith [hBs]
      linarith
    exact nonpos_of_mul_nonpos_right hsq_le (sq_pos_of_pos L.s_pos)
  refine ⟨hle0, ⟨fun heq0 => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
  · set c := z / B
    have hquad : L.excInter (W + c • L.dualVec) (W + c • L.dualVec) = 0 := by
      have h1 : L.excInter (W + c • L.dualVec) (W + c • L.dualVec) = dW + 2 * c * z + c ^ 2 * dZ := by
        simp only [excInter, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]; rw [hW, hZW, hsymW, hZ]; ring
      have hprod : z ^ 2 + B * dW = 0 := by
        have h0 : B * (a * a + dW) = 0 := by have : a * a + dW = 0 := heq0; rw [this, mul_zero]
        have : B * (a * a + dW) = z ^ 2 + B * dW := by rw [← hFM']; nlinarith [hBs]
        linarith
      have h2 : dW + 2 * (z / B) * z + (z / B) ^ 2 * (-B) = (z ^ 2 + B * dW) / B := by field_simp [hB.ne']; ring
      rw [h1, hdZ_def, show c = z / B from rfl, h2, hprod, zero_div]
    have hzero_vec : W + c • L.dualVec = 0 := by by_contra hne; linarith [L.excInter_self_neg hne]
    have hW_eq : W = (-c) • L.dualVec := by
      ext i; have hi := congr_fun hzero_vec i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
    have ha_eq : a = c * L.s := by
      have hZW : z = c * L.s ^ 2 := by change L.excInter L.dualVec W = _; rw [hW_eq, L.excInter_smul_right, hdZ, hBs]; ring
      exact mul_left_cancel₀ L.s_pos.ne' (by rw [hFM', hZW]; ring)
    exact ⟨c, Prod.ext ha_eq (by dsimp only; rw [hW_eq, neg_smul])⟩
  · rcases hc with ⟨c, rfl⟩
    change (c * L.s) * (c * L.s) + L.excInter (-(c • L.dualVec)) (-(c • L.dualVec)) = 0
    have hneg : L.excInter (-(c • L.dualVec)) (-(c • L.dualVec)) = c ^ 2 * (-B) := by
      have : -(c • L.dualVec) = (-c) • L.dualVec := by ext i; simp
      rw [this, L.excInter_smul_left, L.excInter_smul_right, hdZ]; ring
    rw [hneg, hBs]; ring

/-- **Moving part `|M|` of `|m F|`** (`main.tex` lines 1572–1577). -/
theorem moving_part_class (L : ExceptionalLattice t) (M A : NS t) {m : ℝ}
    (hsum : m • L.classF = (M.1 + A.1, M.2 + A.2)) (hFM : 0 ≤ L.inter L.classF M)
    (hFA : 0 ≤ L.inter L.classF A) (hM2 : 0 ≤ L.inter M M) (hMH : 0 < L.inter M classH) :
    L.inter M M = 0 ∧ L.inter L.classF M = 0 ∧ L.inter L.classF A = 0 ∧
      ∃ k : ℝ, 0 < k ∧ M = (k * L.s, -(k • L.dualVec)) := by
  have hFM_add : L.inter L.classF M + L.inter L.classF A = 0 := by
    have h1 := congr_arg (L.inter L.classF) hsum.symm
    have hlin : L.inter L.classF (M.1 + A.1, M.2 + A.2) = L.inter L.classF M + L.inter L.classF A := by unfold inter excInter; simp only [Matrix.mulVec_add, dotProduct_add]; ring
    have hFm : L.inter L.classF (m • L.classF) = 0 := by rw [L.inter_smul_right, L.F_inter_F, mul_zero]
    linarith
  have hFM0 : L.inter L.classF M = 0 := by linarith
  have hFA0 : L.inter L.classF A = 0 := by linarith
  have hM20 : L.inter M M = 0 := le_antisymm (hodge_index_F_perp L M hFM0).1 hM2
  obtain ⟨k, hk⟩ := (hodge_index_F_perp L M hFM0).2.mp hM20
  have hk_pos : 0 < k := by
    have hMH_eq : L.inter M classH = k * L.s := by rw [hk]; unfold inter classH excInter; simp
    rw [hMH_eq] at hMH; exact pos_of_mul_pos_left hMH L.s_pos.le
  exact ⟨hM20, hFM0, hFA0, k, hk_pos, hk⟩

/-- General fiber ratio `v(C) / deg C = s` and `f^*`-components lie in `F^⊥`. -/
theorem general_fiber_and_pullback_in_F_perp (L : ExceptionalLattice t) {Curve : Type*}
    (cClass : Curve → PlaneCurveClass L) {ι : Type*} (sFin : Finset ι) (m : ι → ℕ)
    (C₀ : Curve) (comp : ι → Curve) (hmpos : ∀ α ∈ sFin, 0 < m α)
    (hF0 : L.inter L.classF (cClass C₀).strictClass = 0)
    (hv_sum : ∑ α ∈ sFin, (m α : ℝ) * (cClass (comp α)).val = ∑ α ∈ sFin, (m α : ℝ) * ((cClass (comp α)).deg * L.s))
    (hle : ∀ C : Curve, (cClass C).val ≤ L.s * (cClass C).deg) :
    (cClass C₀).val / (cClass C₀).deg = L.s ∧
    ∀ α ∈ sFin, (cClass (comp α)).val / (cClass (comp α)).deg = L.s ∧ L.inter L.classF (cClass (comp α)).strictClass = 0 := by
  refine ⟨?_, fun α hα => ?_⟩
  · have h1 : (cClass C₀).val = L.s * (cClass C₀).deg := by have := (cClass C₀).F_inter_strict; linarith
    rw [h1, mul_div_cancel_right₀ _ (cClass C₀).deg_pos.ne']
  · have hsum_eq : ∑ β ∈ sFin, (m β : ℝ) * (L.s * (cClass (comp β)).deg - (cClass (comp β)).val) = 0 := by
      have : ∑ β ∈ sFin, (m β : ℝ) * (L.s * (cClass (comp β)).deg - (cClass (comp β)).val) =
          (∑ β ∈ sFin, (m β : ℝ) * ((cClass (comp β)).deg * L.s)) - ∑ β ∈ sFin, (m β : ℝ) * (cClass (comp β)).val := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun β _ => by ring
      linarith
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun β _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hle (comp β)))).mp hsum_eq α hα
    have hval_α : (cClass (comp α)).val = L.s * (cClass (comp α)).deg := by
      rcases mul_eq_zero.mp hterm0 with h | h
      · exact (Nat.cast_ne_zero.mpr (hmpos α hα).ne' h).elim
      · linarith
    exact ⟨by rw [hval_α, mul_div_cancel_right₀ _ (cClass (comp α)).deg_pos.ne'], by rw [(cClass (comp α)).F_inter_strict]; linarith⟩

/-- Degree comparison in coprime representations `ρ ∘ f = h ∘ ρ` (`main.tex` lines 1598–1600). -/
theorem invariance_degree_eq {d degRho degH : ℕ} (hRho : 0 < degRho)
    (hcomp1 : degRho * d = degH * degRho) : degH = d := by nlinarith
/-- Vertex identification (`main.tex` lines 1617–1619): indeterminacy `⊆ {p}` and `= {q}` ⇒ `q = p`. -/
theorem vertex_eq_p {α : Type*} {p q : α}
    (hind_sub : ∀ x, x ∈ ({q} : Set α) → x ∈ ({p} : Set α)) : q = p := hind_sub q (Set.mem_singleton q)

/-- **Proposition 8.3 (`prop:pencil`, `main.tex` lines 1478–1620)**. -/
theorem prop_pencil_full (L : ExceptionalLattice t) (C : SurfaceCohomology L)
    {α : Type*} {p : α} (BinomialPencil : Prop) (LinePencilAt : α → Prop)
    (hDJ : BinomialPencil ∨ ∃ q : α, LinePencilAt q) (hno_inv_curve : ¬ BinomialPencil)
    (hline_indet : ∀ q : α, LinePencilAt q → ∀ x, x ∈ ({q} : Set α) → x ∈ ({p} : Set α)) :
    (∃ k : ℕ, 0 < k ∧ (k : ℝ) = L.s ∧ ∀ m : ℕ, C.chi0 + (m : ℝ) / 2 ≤
      (C.h0 ((m * k : ℕ) : ℤ) (fun i => (m : ℤ) * L.dualVecInt i) : ℝ)) ∧ LinePencilAt p := by
  obtain ⟨_, k₀, hk₀, hk₀s⟩ := s_is_pos_nat L C
  refine ⟨⟨k₀, hk₀, hk₀s, fun m => (h0_mF_linear_growth L C hk₀s m).2⟩, ?_⟩
  rcases hDJ with hbin | ⟨q, hq⟩
  · exact (hno_inv_curve hbin).elim
  · exact (vertex_eq_p (hline_indet q hq)) ▸ hq

/-! ## Part 6: §8.4 Completion of the Plane Case (`lem:linepencil` and Theorem 1.5 Reduction) -/

/-- Homogeneous `3 × 3` Jacobian matrix of `[P, Q, A]` with respect to `(X 0, X 1, X 2)`. -/
def homJacobian {K : Type*} [CommRing K] (P Q A : MvPolynomial (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
  Matrix.of ![![pderiv 0 P, pderiv 1 P, pderiv 2 P],
              ![pderiv 0 Q, pderiv 1 Q, pderiv 2 Q],
              ![pderiv 0 A, pderiv 1 A, pderiv 2 A]]

/-- **Block-determinant identity** (`main.tex` line 1649). -/
theorem homJacobian_det_binary {K : Type*} [CommRing K] (P Q A : MvPolynomial (Fin 3) K)
    (hPz : pderiv 2 P = 0) (hQz : pderiv 2 Q = 0) :
    (homJacobian P Q A).det = (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q) * pderiv 2 A := by
  rw [Matrix.det_fin_three]; simp only [homJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hPz, hQz, mul_zero, zero_mul, sub_zero, add_zero]; ring

/-- **Euler's homogeneous identity for the Jacobian** (`main.tex` lines 1651–1652). -/
theorem homJacobian_euler {K : Type*} [CommRing K] {d : ℕ} (P Q A : MvPolynomial (Fin 3) K)
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hA : A.IsHomogeneous d) :
    (homJacobian P Q A).mulVec ![X 0, X 1, X 2] = (d : MvPolynomial (Fin 3) K) • ![P, Q, A] := by
  have heuler : ∀ F : MvPolynomial (Fin 3) K, F.IsHomogeneous d →
      pderiv 0 F * X 0 + pderiv 1 F * X 1 + pderiv 2 F * X 2 = (d : MvPolynomial (Fin 3) K) * F := fun F hF => by
    have h := hF.sum_X_mul_pderiv; rw [Fin.sum_univ_three] at h; simpa [nsmul_eq_mul, mul_comm] using h
  funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply]; fin_cases i
  · change (pderiv 0 P) * X 0 + (pderiv 1 P) * X 1 + (pderiv 2 P) * X 2 = (d : MvPolynomial (Fin 3) K) * P; exact heuler P hP
  · change (pderiv 0 Q) * X 0 + (pderiv 1 Q) * X 1 + (pderiv 2 Q) * X 2 = (d : MvPolynomial (Fin 3) K) * Q; exact heuler Q hQ
  · change (pderiv 0 A) * X 0 + (pderiv 1 A) * X 1 + (pderiv 2 A) * X 2 = (d : MvPolynomial (Fin 3) K) * A; exact heuler A hA

/-- **Euler's identity for `A_z` at `p = [0 : 0 : 1]`** (`main.tex` line 1654). -/
theorem euler_Az_at_vertex {K : Type*} [CommRing K] {d : ℕ}
    (A : MvPolynomial (Fin 3) K) (hA : A.IsHomogeneous d) :
    eval ![0, 0, 1] (pderiv 2 A) = (d : K) * eval ![0, 0, 1] A := by
  have h := congr_arg (eval ![0, 0, 1]) (hA.sum_X_mul_pderiv); rw [Fin.sum_univ_three] at h
  simpa [map_add, map_mul, eval_X, zero_mul, one_mul, map_nsmul, nsmul_eq_mul] using h

lemma eval_homJacobian_det {K : Type*} [CommRing K] (P Q A : MvPolynomial (Fin 3) K) (v : Fin 3 → K) :
    eval v (homJacobian P Q A).det = Matrix.det (Matrix.of
      ![![eval v (pderiv 0 P), eval v (pderiv 1 P), eval v (pderiv 2 P)],
        ![eval v (pderiv 0 Q), eval v (pderiv 1 Q), eval v (pderiv 2 Q)],
        ![eval v (pderiv 0 A), eval v (pderiv 1 A), eval v (pderiv 2 A)]]) := by
  trans ((eval v).mapMatrix (homJacobian P Q A)).det
  · exact RingHom.map_det (eval v) (homJacobian P Q A)
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Full projective rank vs vanishing of the homogeneous Jacobian** (`main.tex` lines 1647–1652). -/
theorem jacobian_det_ne_zero_implies_nonzero_eval {K : Type*} [Field K] {d : ℕ}
    (P Q A : MvPolynomial (Fin 3) K) (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hA : A.IsHomogeneous d)
    {v : Fin 3 → K} (hv : v ≠ 0) (hdet : eval v (homJacobian P Q A).det ≠ 0) :
    eval v P ≠ 0 ∨ eval v Q ≠ 0 ∨ eval v A ≠ 0 := by
  by_contra hall; push Not at hall; rcases hall with ⟨h0, h1, h2⟩
  let J : Matrix (Fin 3) (Fin 3) K := Matrix.of
    ![![eval v (pderiv 0 P), eval v (pderiv 1 P), eval v (pderiv 2 P)],
      ![eval v (pderiv 0 Q), eval v (pderiv 1 Q), eval v (pderiv 2 Q)],
      ![eval v (pderiv 0 A), eval v (pderiv 1 A), eval v (pderiv 2 A)]]
  have hJdet : J.det ≠ 0 := by rw [← eval_homJacobian_det]; exact hdet
  have hmul0 : J.mulVec v = 0 := by
    have hev := fun i => congr_arg (eval v) (congr_fun (homJacobian_euler P Q A hP hQ hA) i)
    funext i; have hi := hev i
    fin_cases i <;> simp [J, homJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2] at hi ⊢ <;> exact hi
  have hv0 : v = 0 := by
    have hinv := congr_arg (J⁻¹).mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJdet), Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  exact hv hv0

/-- Independence of `X 2` when `pderiv 2 F = 0` in characteristic zero. -/
lemma eval_eq_eval_zero_of_pderiv2_zero {K : Type*} [Field K] [CharZero K]
    (F : MvPolynomial (Fin 3) K) (hFz : pderiv 2 F = 0) (v : Fin 3 → K) :
    eval v F = eval ![v 0, v 1, 0] F := by
  have hcoeff_step : ∀ s : Fin 3 →₀ ℕ, F.coeff (s + Finsupp.single 2 1) = 0 := fun s => by
    have hc : (pderiv 2 F).coeff s = 0 := by rw [hFz]; rfl
    rw [F.as_sum, map_sum, MvPolynomial.coeff_sum] at hc
    have hterm : ∀ n ∈ F.support, (pderiv 2 (monomial n (F.coeff n))).coeff s =
        if n = s + Finsupp.single 2 1 then F.coeff n * ((s 2 + 1 : ℕ) : K) else 0 := fun n _ => by
      rw [pderiv_monomial, MvPolynomial.coeff_monomial]
      by_cases hn2 : n 2 = 0
      · have hne : n ≠ s + Finsupp.single 2 1 := fun h => by have := congr_fun (congr_arg DFunLike.coe h) 2; simp [hn2] at this
        rw [hn2, Nat.cast_zero, mul_zero]; simp [hne]
      · have hadd : (s + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = s 2 + 1 := by simp
        by_cases hns : n = s + Finsupp.single 2 1
        · rw [show n - Finsupp.single 2 1 = s by rw [hns, add_tsub_cancel_right], hns, hadd]; simp
        · simp only [hns, ↓reduceIte]
          have hne : n - Finsupp.single 2 1 ≠ s := fun h => hns (by
            ext i; have hi := congr_fun (congr_arg DFunLike.coe h) i; by_cases hi2 : i = 2
            · subst hi2; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hi; omega
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi2, tsub_zero] at hi; simpa [Finsupp.single_eq_of_ne hi2] using hi)
          simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc
    by_cases hmem : s + Finsupp.single 2 1 ∈ F.support
    · simp only [hmem, ↓reduceIte] at hc; rcases mul_eq_zero.mp hc with h0 | h1
      · exact h0
      · exact ((Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) h1).elim
    · exact Finsupp.notMem_support_iff.mp hmem
  have hsupp : ∀ m ∈ F.support, m 2 = 0 := fun m hm => by
    cases hm2 : m 2 with
    | zero => rfl
    | succ k =>
      let s : Fin 3 →₀ ℕ := m - Finsupp.single 2 1
      have hsm : s + Finsupp.single 2 1 = m := by
        ext i; by_cases hi : i = 2
        · subst hi; simp [s]; omega
        · simp [s, hi]
      have h0 := hcoeff_step s; rw [hsm] at h0; exact ((Finsupp.notMem_support_iff.mpr h0) hm).elim
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsupp m hm, pow_zero, mul_one]

private lemma isHomogeneous_eval_smul {K : Type*} [CommRing K] {d : ℕ}
    (F : MvPolynomial (Fin 3) K) (hF : F.IsHomogeneous d) (c : K) (v : Fin 3 → K) : eval (c • v) F = c ^ d * eval v F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro _; simp), Fin.sum_univ_three] at h; simpa using h
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]; rw [← hdeg, pow_add, pow_add]; ring

private lemma eval_aeval_line_poly {K : Type*} [CommRing K] (r : K) (F : MvPolynomial (Fin 3) K) :
    Polynomial.eval r (aeval ![Polynomial.X, (1 : Polynomial K), 0] F) = eval ![r, 1, 0] F := by
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [aeval_monomial, eval_monomial]
    simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.algebraMap_eq,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero]
  | add p q ihp ihq => simp [map_add, ihp, ihq]

/-- **Total invariance of `p = [0 : 0 : 1]`** (`main.tex` lines 1635–1637). -/
theorem binary_forms_coprime_vertex_singleton {K : Type*} [Field K] [CharZero K] {d : ℕ} (_hd : 1 ≤ d)
    (P Q : MvPolynomial (Fin 3) K) (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hPz : pderiv 2 P = 0) (hQz : pderiv 2 Q = 0) (hcop : IsCoprime P Q)
    (hbase : eval ![1, 0, 0] P ≠ 0 ∨ eval ![1, 0, 0] Q ≠ 0)
    {v : Fin 3 → K} (hPv : eval v P = 0) (hQv : eval v Q = 0) : v 0 = 0 ∧ v 1 = 0 := by
  by_contra hnot; by_cases hy0 : v 1 = 0
  · have hx0 : v 0 ≠ 0 := fun hx => hnot ⟨hx, hy0⟩
    have hv_sc : v = v 0 • ![1, 0, v 2 / v 0] := by ext i; fin_cases i <;> simp [hy0, mul_div_cancel₀ _ hx0]
    have hzero : ∀ F : MvPolynomial (Fin 3) K, F.IsHomogeneous d → pderiv 2 F = 0 → eval v F = 0 → eval ![1, 0, 0] F = 0 := fun F hF hFz hFv => by
      have h1 : eval ![1, 0, v 2 / v 0] F = 0 := by rw [hv_sc, isHomogeneous_eval_smul F hF] at hFv; exact (mul_eq_zero.mp hFv).resolve_left (pow_ne_zero d hx0)
      have h2 := eval_eq_eval_zero_of_pderiv2_zero F hFz ![1, 0, v 2 / v 0]
      rw [show (![![1, 0, v 2 / v 0] 0, ![1, 0, v 2 / v 0] 1, 0] : Fin 3 → K) = ![1, 0, 0] by ext i; fin_cases i <;> rfl, h1] at h2; exact h2.symm
    exact hbase.elim (fun h => h (hzero P hP hPz hPv)) (fun h => h (hzero Q hQ hQz hQv))
  · let r : K := v 0 / v 1; obtain ⟨a, b, hab⟩ := hcop; let sub1 : Fin 3 → Polynomial K := ![Polynomial.X, 1, 0]
    have hbez1 : aeval sub1 a * aeval sub1 P + aeval sub1 b * aeval sub1 Q = 1 := by simpa [map_add, map_mul] using congr_arg (aeval sub1) hab
    have hv_sc : v = v 1 • ![r, 1, v 2 / v 1] := by ext i; fin_cases i <;> simp [r, mul_div_cancel₀ _ hy0]
    have hroot : ∀ F : MvPolynomial (Fin 3) K, F.IsHomogeneous d → pderiv 2 F = 0 → eval v F = 0 → Polynomial.eval r (aeval sub1 F) = 0 := fun F hF hFz hFv => by
      rw [eval_aeval_line_poly r F]
      have h1 : eval ![r, 1, v 2 / v 1] F = 0 := by rw [hv_sc, isHomogeneous_eval_smul F hF] at hFv; exact (mul_eq_zero.mp hFv).resolve_left (pow_ne_zero d hy0)
      have h2 := eval_eq_eval_zero_of_pderiv2_zero F hFz ![r, 1, v 2 / v 1]
      rw [show (![![r, 1, v 2 / v 1] 0, ![r, 1, v 2 / v 1] 1, 0] : Fin 3 → K) = ![r, 1, 0] by ext i; fin_cases i <;> rfl, h1] at h2; exact h2.symm
    have hdvd1 : Polynomial.X - Polynomial.C r ∣ (1 : Polynomial K) := by
      rw [← hbez1]; exact dvd_add (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr (hroot P hP hPz hPv)) _)
        (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr (hroot Q hQ hQz hQv)) _)
    rcases hdvd1 with ⟨u, hu⟩; have h1 := congr_arg (Polynomial.eval r) hu; simp at h1

/-- **Total invariance of `ρ(ℰ₂(f) \ {p})`** (`main.tex` lines 1642–1647). -/
theorem exceptional_pushforward_total_invariant {α β : Type*}
    {p : α} {ρ : α → β} {f : α → α} {h : β → β} {E : Set α}
    (hsurj_line : ∀ (q : α) (w' : β), h w' = ρ q → ∃ x : α, ρ x = w' ∧ f x = q)
    (hcomm : ∀ x, h (ρ x) = ρ (f x))
    (hinvE_fwd : ∀ x, x ∈ E \ {p} → f x ∈ E \ {p}) (hinvE_back : ∀ x, f x ∈ E \ {p} → x ∈ E \ {p}) :
    (h ⁻¹' (ρ '' (E \ {p})) ⊆ ρ '' (E \ {p})) ∧ (h '' (ρ '' (E \ {p})) ⊆ ρ '' (E \ {p})) ∧
    (f ⁻¹' (E \ {p}) ⊆ E \ {p}) := by
  refine ⟨fun w' ⟨q, hqE, hρq⟩ => ?_, ?_, hinvE_back⟩
  · obtain ⟨x, hρx, hfx⟩ := hsurj_line q w' hρq.symm; exact ⟨x, hinvE_back x (hfx.symm ▸ hqE), hρx⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨f x, hinvE_fwd x hx, (hcomm x).symm⟩

/-- Homogeneous coordinate normal form of a degree-`d ≥ 2` endomorphism preserving the pencil
of lines through `p = [0 : 0 : 1]` (`main.tex` lines 1630–1639). -/
structure LinePencilNormalForm (K : Type*) [Field K] [CharZero K] (d : ℕ) where
  P : MvPolynomial (Fin 3) K
  Q : MvPolynomial (Fin 3) K
  A : MvPolynomial (Fin 3) K
  hd : 2 ≤ d
  hP : P.IsHomogeneous d
  hQ : Q.IsHomogeneous d
  hA : A.IsHomogeneous d
  hPz : pderiv 2 P = 0
  hQz : pderiv 2 Q = 0
  hcop : IsCoprime P Q
  hbase : eval ![1, 0, 0] P ≠ 0 ∨ eval ![1, 0, 0] Q ≠ 0
  hAp : eval ![0, 0, 1] A ≠ 0

/-- External §8.1–§8.2 dynamical exclusion inputs for `lem:linepencil`. -/
structure LinePencilExclusionInput {K : Type*} [Field K] [CharZero K] {d : ℕ} (N : LinePencilNormalForm K d) where
  hIsPCF : Prop
  nonPCF_base_exclusion : ¬ hIsPCF → False
  pcf_second_factor_exclusion : hIsPCF → eval ![0, 0, 1] (pderiv 2 N.A) ≠ 0 → False

/-- **Lemma 8.4 (`lem:linepencil`, `main.tex` lines 1623–1658)**. -/
theorem lem_linepencil {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (N : LinePencilNormalForm K d) (E : LinePencilExclusionInput N) :
    eval ![0, 0, 1] (pderiv 2 N.A) ≠ 0 ∧
    (∀ v : Fin 3 → K, v ≠ 0 → eval v N.P = 0 → eval v N.Q = 0 → v 0 = 0 ∧ v 1 = 0) ∧ False := by
  have hAz : eval ![0, 0, 1] (pderiv 2 N.A) ≠ 0 := by
    rw [euler_Az_at_vertex N.A N.hA]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := N.hd; omega)) N.hAp
  refine ⟨hAz, fun v _ hPv hQv =>
    binary_forms_coprime_vertex_singleton (by have := N.hd; omega) N.P N.Q
      N.hP N.hQ N.hPz N.hQz N.hcop N.hbase hPv hQv, ?_⟩
  by_cases h : E.hIsPCF
  · exact E.pcf_second_factor_exclusion h hAz
  · exact E.nonPCF_base_exclusion h

/-- **Periodic-return reduction for Theorem 1.5 (`th:plane`, `main.tex` lines 1672–1683)**. -/
theorem thm15_periodic_return_reduction {α : Type*} (f : α → α) (a : ℕ) (ha : 0 < a)
    (Z : Set α) (hZg : (f^[a]) ⁻¹' Z ⊆ Z) :
    (∀ x, f x ∈ (⋃ j ∈ Finset.range a, (f^[j]) ⁻¹' Z) → x ∈ (⋃ j ∈ Finset.range a, (f^[j]) ⁻¹' Z)) ∧
    (∀ (C : ℕ → α), (∀ i, f (C (i + 1)) = C i) → ∀ k, f^[a] (C (a * (k + 1))) = C (a * k)) := by
  refine ⟨fun x hx => ?_, fun C hC k => ?_⟩
  · simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_preimage] at hx ⊢
    rcases hx with ⟨j, hj, hfx⟩; by_cases hja : j + 1 < a
    · exact ⟨j + 1, hja, by simpa [Function.iterate_succ_apply] using hfx⟩
    · refine ⟨0, ha, ?_⟩; rw [Function.iterate_zero_apply]
      have hiter : f^[j + 1] x ∈ Z := by simpa [Function.iterate_succ_apply] using hfx
      exact hZg (by show f^[a] x ∈ Z; rwa [← show j + 1 = a by omega])
  · have hstep : ∀ n m, f^[n] (C (m + n)) = C m := fun n m => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply, show m + (n + 1) = (m + n) + 1 by omega, hC (m + n)]; exact ih
    simpa [Nat.mul_succ] using hstep a (a * k)

end DML.ValuationToPencil
