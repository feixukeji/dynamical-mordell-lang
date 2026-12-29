import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Algebra.MvPolynomial.PDeriv
import ReturnCycleLinearAlgebra

open scoped TensorProduct

/-!
# §19.2: Two Contracting Directions (`main.tex` lines 4002–4163)

Formalizes the non-archimedean analytic dynamics of `main.tex` §19.2:
1. **Non-archimedean `p`-adic norms, Jordan-block & `N`-jet asymptotics (`eq:radii`)**:
   - `norm_nat_le_one_of_ultra`, `norm_nat_lt_one_iff_dvd`, `norm_nat_eq_one_of_not_dvd`,
     `not_dvd_choose_add_mul_pow`, `norm_choose_add_mul_pow_eq_one`,
     `unipotent_pow_eq_sum`, `unipotent_pow_inv_eq_sum`, `unipotent_jordan_pow_norm_le`,
     `jordanBlock_pow_bounds`, `exists_nilpotent_jordan_chains`, `exists_jordan_block_bounds`,
     `jet_iterate_bounds`, `radius_two_sided_estimate`.
2. **Branch-value counting (`lem:radius`)**:
   - `exists_block_step_strict_drop`, `branch_values_card_lower_bound`.
3. **Stable dimension zero (`main.tex` lines 4098–4105)**:
   - `strict_contraction_unique_fixed_point`, `backward_divisible_eq_fixed_point`,
     `isolated_zero_algebraic_of_invertible_jacobian`.
4. **Rank-1 contracting direction `0 < |η| < 1` (`main.tex` lines 4120–4150)**:
   - `analytic_linearization_first_coord`,
     `formal_invariant_graph_exists_unique`,
     `formal_graph_truncation_error`,
     `visited_curve_vanishes_on_formal_graph`.
5. **Nilpotent return differential (`main.tex` lines 4152–4162)**:
   - `nilpotent_two_sq_eq_zero`, `nilpotent_return_doubles_order`,
     `nilpotent_forces_infinitely_many_ramifications`.
-/

noncomputable section

namespace DML.ReturnResidueClass

open Module Module.End Finset Filter Topology
open scoped Classical Matrix

/-! ### Part 1: Non-archimedean `p`-adic norms, binomials, and Jordan-block asymptotics -/

/-- Ultrametric triangle inequality for subtraction. -/
private theorem norm_sub_le_max_ultra {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (by rw [norm_neg])

/-- Ultrametric finite-sum norm bound for nonempty `Finset`. -/
theorem norm_sum_le_ultra {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → K) :
    ‖∑ i ∈ s, f i‖ ≤ s.sup' hs (fun i => ‖f i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp only [Finset.sum_empty, add_zero]
      have hsup : (insert a (∅ : Finset ι)).sup' hs (fun i => ‖f i‖) = ‖f a‖ := by simp
      rw [hsup]
    · refine (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)).trans ?_
      rw [Finset.sup'_insert hs']
      exact max_le (le_max_left _ _) ((ih hs').trans (le_max_right _ _))

/-- In any non-archimedean normed field `K`, every natural number has norm `≤ 1`. -/
theorem norm_nat_le_one_of_ultra {K : Type*} [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max (n : K) 1).trans (max_le ih (by simp))

/-- In any non-archimedean normed field `K`, every integer has norm `≤ 1`. -/
theorem norm_int_le_one {K : Type*} [NormedField K] [IsUltrametricDist K] (z : ℤ) :
    ‖(z : K)‖ ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [Int.cast_natCast]; exact norm_nat_le_one_of_ultra n
  · rw [Int.cast_neg, Int.cast_natCast, norm_neg]; exact norm_nat_le_one_of_ultra n

/-- In a non-archimedean normed field `K` where `‖(p : K)‖ < 1` for a prime `p`,
we have `‖(n : K)‖ < 1 ↔ p ∣ n`, and hence `¬ p ∣ n → ‖(n : K)‖ = 1`. -/
theorem norm_nat_lt_one_iff_dvd {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1) (n : ℕ) :
    ‖(n : K)‖ < 1 ↔ p ∣ n := by
  classical
  let P (m : ℕ) : Prop := 0 < m ∧ ‖(m : K)‖ < 1
  have hPp : P p := ⟨hp.pos, hpK⟩
  let m₀ := Nat.find ⟨p, hPp⟩
  have hm₀_spec : P m₀ := Nat.find_spec ⟨p, hPp⟩
  have hm₀_le_p : m₀ ≤ p := Nat.find_min' ⟨p, hPp⟩ hPp
  have hm₀_dvd : ∀ n : ℕ, ‖(n : K)‖ < 1 → m₀ ∣ n := by
    intro n hn
    by_contra hndvd
    have hr_pos : 0 < n % m₀ := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hr_lt : n % m₀ < m₀ := Nat.mod_lt n hm₀_spec.1
    have hr_norm : ‖((n % m₀ : ℕ) : K)‖ = 1 := by
      by_contra hne
      have hlt1 : ‖((n % m₀ : ℕ) : K)‖ < 1 :=
        lt_of_le_of_ne (norm_nat_le_one_of_ultra _) hne
      exact Nat.find_min ⟨p, hPp⟩ hr_lt ⟨hr_pos, hlt1⟩
    have hdiv_eq : n = m₀ * (n / m₀) + n % m₀ := (Nat.div_add_mod n m₀).symm
    have hq_lt : ‖((m₀ * (n / m₀) : ℕ) : K)‖ < 1 := by
      rw [Nat.cast_mul, norm_mul]
      calc ‖(m₀ : K)‖ * ‖((n / m₀ : ℕ) : K)‖
          ≤ ‖(m₀ : K)‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_nat_le_one_of_ultra _) (norm_nonneg _)
        _ = ‖(m₀ : K)‖ := mul_one _
        _ < 1 := hm₀_spec.2
    have hn_eq1 : ‖(n : K)‖ = 1 := by
      apply le_antisymm (norm_nat_le_one_of_ultra n)
      have hadd : ((n % m₀ : ℕ) : K) = (n : K) - ((m₀ * (n / m₀) : ℕ) : K) := by
        have h' : ((m₀ * (n / m₀) : ℕ) : K) + ((n % m₀ : ℕ) : K) = (n : K) := by
          rw [← Nat.cast_add]; exact congrArg (Nat.cast (R := K)) (Nat.div_add_mod n m₀)
        exact eq_sub_of_add_eq' h'
      have hle : ‖((n % m₀ : ℕ) : K)‖ ≤ max ‖(n : K)‖ ‖((m₀ * (n / m₀) : ℕ) : K)‖ := by
        rw [hadd]; exact norm_sub_le_max_ultra _ _
      rw [hr_norm] at hle
      by_contra hlt1
      push Not at hlt1
      exact not_lt_of_ge hle (max_lt hlt1 hq_lt)
    exact absurd (hn_eq1 ▸ hn) (lt_irrefl 1)
  have hm₀_eq_p : m₀ = p := by
    have hdvd_p : m₀ ∣ p := hm₀_dvd p hpK
    rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp'
    · exfalso
      have h1norm : ‖(m₀ : K)‖ = 1 := by rw [h1]; simp
      have hlt1 : ‖(m₀ : K)‖ < 1 := hm₀_spec.2
      rw [h1norm] at hlt1
      exact lt_irrefl 1 hlt1
    · exact hp'
  constructor
  · intro hn
    rw [← hm₀_eq_p]
    exact hm₀_dvd n hn
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, norm_mul]
    calc ‖(p : K)‖ * ‖(k : K)‖
        ≤ ‖(p : K)‖ * 1 := mul_le_mul_of_nonneg_left (norm_nat_le_one_of_ultra _) (norm_nonneg _)
      _ = ‖(p : K)‖ := mul_one _
      _ < 1 := hpK

theorem norm_nat_eq_one_of_not_dvd {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1) {n : ℕ} (hndvd : ¬ p ∣ n) :
    ‖(n : K)‖ = 1 := by
  by_contra hne
  have hlt : ‖(n : K)‖ < 1 := lt_of_le_of_ne (norm_nat_le_one_of_ultra n) hne
  exact hndvd ((norm_nat_lt_one_iff_dvd hp hpK n).mp hlt)

/-- Freshman's dream in `(ZMod p)[X]`: for `p.Prime` and `k < p ^ e`, `p` does not divide
`((q * p ^ e + k).choose k)` (by Lucas's theorem via `(1 + X)^(q * p^e + k) = (1 + X^(p^e))^q * (1 + X)^k`). -/
theorem not_dvd_choose_add_mul_pow {p : ℕ} (hp : p.Prime) (q e k : ℕ) (hk : k < p ^ e) :
    ¬ p ∣ (q * p ^ e + k).choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have hbinom : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (q * p ^ e + k)).coeff k =
      ((q * p ^ e + k).choose k : ZMod p) := by
    rw [add_comm (1 : Polynomial (ZMod p)) Polynomial.X, Polynomial.coeff_X_add_one_pow]
  have hfresh : (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ e) =
      1 + Polynomial.X ^ (p ^ e) := by
    have hpow : ∀ r : ℕ, (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ r) =
        1 + Polynomial.X ^ (p ^ r) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul, ← pow_succ]
    exact hpow e
  have hsplit : (1 + Polynomial.X : Polynomial (ZMod p)) ^ (q * p ^ e + k) =
      (1 + Polynomial.X ^ (p ^ e)) ^ q * (1 + Polynomial.X) ^ k := by
    rw [pow_add, mul_comm q (p ^ e), pow_mul, hfresh]
  have hcoeff1 : (((1 : Polynomial (ZMod p)) + Polynomial.X ^ (p ^ e)) ^ q *
      (1 + Polynomial.X) ^ k).coeff k = 1 := by
    rw [add_comm (1 : Polynomial (ZMod p)) (Polynomial.X ^ (p ^ e)), add_pow, Finset.sum_mul,
      Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_pow, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one]
      rw [add_comm (1 : Polynomial (ZMod p)) Polynomial.X, Polynomial.coeff_X_add_one_pow,
        Nat.choose_self, Nat.cast_one]
    · intro i hi hi0
      have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hre : (Polynomial.X ^ (p ^ e)) ^ i * (1 : Polynomial (ZMod p)) ^ (q - i) *
          ((q.choose i : ℕ) : Polynomial (ZMod p)) * (1 + Polynomial.X) ^ k =
          Polynomial.C ((q.choose i : ℕ) : ZMod p) *
            (Polynomial.X ^ (p ^ e * i) * (1 + Polynomial.X) ^ k) := by
        rw [← Polynomial.C_eq_natCast, one_pow, mul_one, ← pow_mul]; ring
      rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      have hnot : ¬ p ^ e * i ≤ k := by
        have h1 : p ^ e ≤ p ^ e * i := Nat.le_mul_of_pos_right _ hipos
        omega
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) hnot
  have hmod1 : ((q * p ^ e + k).choose k : ZMod p) = 1 := by
    rw [← hbinom, hsplit]
    exact hcoeff1
  intro hdvd
  have h0 : ((q * p ^ e + k).choose k : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [h0] at hmod1
  exact zero_ne_one hmod1

theorem norm_choose_add_mul_pow_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1) (q e k : ℕ) (hk : k < p ^ e) :
    ‖((q * p ^ e + k).choose k : K)‖ = 1 :=
  norm_nat_eq_one_of_not_dvd hp hpK (not_dvd_choose_add_mul_pow hp q e k hk)

/-- Negative-exponent binomial coefficients `(-1)^k * C(n + k - 1, k)`. -/
def negBinom (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * ((n + k - 1).choose k : ℤ)

theorem negBinom_zero_right (n : ℕ) : negBinom n 0 = 1 := by
  simp [negBinom]

theorem negBinom_zero_left (k : ℕ) : negBinom 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [negBinom]
  | succ k => simp [negBinom]

theorem negBinom_succ_succ (n k : ℕ) :
    negBinom (n + 1) (k + 1) = negBinom n (k + 1) - negBinom (n + 1) k := by
  unfold negBinom
  have hadd : n + (k + 1) - 1 = n + k := by omega
  have hadd2 : n + 1 + k - 1 = n + k := by omega
  have hadd3 : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
  rw [hadd, hadd2, hadd3, pow_succ]
  have hpascal : ((n + k + 1).choose (k + 1) : ℤ) =
      ((n + k).choose k : ℤ) + ((n + k).choose (k + 1) : ℤ) := by
    exact_mod_cast (Nat.choose_succ_succ (n + k) k).symm
  rw [hpascal]
  ring

theorem norm_negBinom_le_one {K : Type*} [NormedField K] [IsUltrametricDist K] (n k : ℕ) :
    ‖(negBinom n k : K)‖ ≤ 1 :=
  norm_int_le_one (negBinom n k)

/-- Any strictly upper-triangular `m × m` matrix is nilpotent of order `≤ m`. -/
theorem strictUpperTriangular_pow_eq_zero {K : Type*} [Semiring K] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) K) (hN : ∀ i j : Fin m, j ≤ i → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin m, j.val < i.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h; omega
    · rfl
  | succ k ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hli : i.val < l.val
    · rw [ih l j (by omega), mul_zero]
    · rw [hN i l (by omega), zero_mul]

theorem strictUpperTriangular_nilpotent {K : Type*} [Semiring K] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) K) (hN : ∀ i j : Fin m, j ≤ i → N i j = 0) :
    N ^ m = 0 := by
  ext i j
  exact strictUpperTriangular_pow_eq_zero N hN m i j (by omega)

/-- Non-archimedean entry bound for powers of a matrix. -/
theorem matrix_pow_entry_norm_le {K : Type*} [NormedField K] [IsUltrametricDist K] {m : ℕ}
    (hm : 0 < m) (N : Matrix (Fin m) (Fin m) K) {C : ℝ} (hC : ∀ i j, ‖N i j‖ ≤ C) :
    ∀ k : ℕ, ∀ i j : Fin m, ‖(N ^ k) i j‖ ≤ C ^ k := by
  have hC0 : 0 ≤ C := (norm_nonneg (N ⟨0, hm⟩ ⟨0, hm⟩)).trans (hC _ _)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine (norm_sum_le_ultra Finset.univ Finset.univ_nonempty (fun l => (N ^ k) i l * N l j)).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun l _ => ?_)
    rw [norm_mul]
    calc ‖(N ^ k) i l‖ * ‖N l j‖
        ≤ C ^ k * C := mul_le_mul (ih i l) (hC l j) (norm_nonneg _) (pow_nonneg hC0 k)
      _ = C ^ (k + 1) := (pow_succ C k).symm

/-- Closed form for powers of a unipotent matrix `U = 1 + N` with `N ^ m = 0`. -/
theorem unipotent_pow_eq_sum {K : Type*} [CommRing K] {m : ℕ}
    (hm : 0 < m) (N : Matrix (Fin m) (Fin m) K) (hNm : N ^ m = 0) (n : ℕ) :
    (1 + N) ^ n = ∑ k ∈ Finset.range m, (n.choose k : K) • N ^ k := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction n with
  | zero =>
    rw [pow_zero, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero]
    rw [Finset.sum_eq_zero (fun k _ => by simp [Nat.choose_zero_succ])]
    simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, mul_one, Finset.sum_mul]
    have hshift : ∑ k ∈ Finset.range (m' + 1), (n.choose k : K) • N ^ k * N =
        ∑ k ∈ Finset.range (m' + 1), (n.choose k : K) • N ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mul, pow_succ]
    rw [hshift]
    have hstep : ∑ k ∈ Finset.range (m' + 1), ((n + 1).choose k : K) • N ^ k =
        ∑ k ∈ Finset.range (m' + 1), (n.choose k : K) • N ^ k +
        ∑ k ∈ Finset.range (m' + 1), (n.choose k : K) • N ^ (k + 1) := by
      rw [Finset.sum_range_succ' (fun k => ((n + 1).choose k : K) • N ^ k) m',
        Finset.sum_range_succ' (fun k => (n.choose k : K) • N ^ k) m',
        Finset.sum_range_succ (fun k => (n.choose k : K) • N ^ (k + 1)) m',
        hNm, smul_zero, add_zero]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_smul]
      conv_lhs => rw [add_comm _ (1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K)]
      conv_rhs => rw [add_comm _ (1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K), add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul,
        add_comm ((n.choose k : K) • N ^ (k + 1))]
    rw [hstep]

/-- Closed form for the inverse of `(1 + N) ^ n` when `N ^ m = 0`. -/
theorem unipotent_pow_inv_eq_sum {K : Type*} [CommRing K] {m : ℕ}
    (hm : 0 < m) (N : Matrix (Fin m) (Fin m) K) (hNm : N ^ m = 0) (n : ℕ) :
    let invU : Matrix (Fin m) (Fin m) K :=
      ∑ k ∈ Finset.range m, (negBinom n k : K) • N ^ k
    (1 + N) ^ n * invU = 1 ∧ invU * (1 + N) ^ n = 1 := by
  intro invU
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hstep : ∀ r : ℕ,
      (1 + N) * (∑ k ∈ Finset.range (m' + 1), (negBinom (r + 1) k : K) • N ^ k) =
      ∑ k ∈ Finset.range (m' + 1), (negBinom r k : K) • N ^ k := by
    intro r
    rw [add_mul, one_mul, Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range (m' + 1), N * ((negBinom (r + 1) k : K) • N ^ k) =
        ∑ k ∈ Finset.range (m' + 1), (negBinom (r + 1) k : K) • N ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, ← pow_succ']
    rw [h1, Finset.sum_range_succ (fun k => (negBinom (r + 1) k : K) • N ^ (k + 1)) m',
      hNm, smul_zero, add_zero,
      Finset.sum_range_succ' (fun k => (negBinom (r + 1) k : K) • N ^ k) m',
      Finset.sum_range_succ' (fun k => (negBinom r k : K) • N ^ k) m']
    simp only [pow_zero, negBinom_zero_right]
    have hsplit : ∑ k ∈ Finset.range m', (negBinom r (k + 1) : K) • N ^ (k + 1) =
        (∑ k ∈ Finset.range m', (negBinom (r + 1) (k + 1) : K) • N ^ (k + 1)) +
        (∑ k ∈ Finset.range m', (negBinom (r + 1) k : K) • N ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrec : (negBinom r (k + 1) : K) =
          (negBinom (r + 1) (k + 1) : K) + (negBinom (r + 1) k : K) := by
        have hK : (negBinom (r + 1) (k + 1) : K) =
            (negBinom r (k + 1) : K) - (negBinom (r + 1) k : K) := by
          rw [negBinom_succ_succ r k]; push_cast; rfl
        linear_combination -hK
      rw [hrec, add_smul]
    rw [hsplit]
    abel
  have hmul_inv : ∀ r : ℕ,
      (1 + N) ^ r * (∑ k ∈ Finset.range (m' + 1), (negBinom r k : K) • N ^ k) = 1 := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, one_mul, Finset.sum_range_succ']
      simp only [pow_zero, negBinom_zero_left, ↓reduceIte]
      rw [Finset.sum_eq_zero (fun k _ => by simp)]
      simp
    | succ r ih =>
      rw [pow_succ, mul_assoc, hstep r, ih]
  have hcomm : (1 + N) ^ n * invU = invU * (1 + N) ^ n := by
    have hU : (1 + N) ^ n = ∑ k ∈ Finset.range (m' + 1), (n.choose k : K) • N ^ k :=
      unipotent_pow_eq_sum hm N hNm n
    dsimp only [invU]
    rw [hU]
    have hsum_comm : ∀ (f : ℕ → K),
        (∑ k ∈ Finset.range (m' + 1), f k • N ^ k) * (∑ j ∈ Finset.range (m' + 1), (n.choose j : K) • N ^ j) =
        (∑ j ∈ Finset.range (m' + 1), (n.choose j : K) • N ^ j) * (∑ k ∈ Finset.range (m' + 1), f k • N ^ k) := by
      intro f
      rw [Finset.sum_mul, Finset.sum_mul]
      conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
      conv_rhs => arg 2; ext j; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        ← pow_add, ← pow_add, add_comm, smul_comm]
    exact (hsum_comm (fun k => (negBinom n k : K))).symm
  exact ⟨hmul_inv n, hcomm.symm.trans (hmul_inv n)⟩

/-- Uniform non-archimedean entry bound for `(1 + N) ^ n` and its inverse when
`N` is strictly upper-triangular with entries bounded by `C ≥ 0` (`main.tex` lines 4059–4062). -/
theorem unipotent_jordan_pow_norm_le {K : Type*} [NormedField K] [IsUltrametricDist K] {m : ℕ}
    (hm : 0 < m) (N : Matrix (Fin m) (Fin m) K)
    (hN_tri : ∀ i j : Fin m, j ≤ i → N i j = 0)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i j : Fin m, ‖N i j‖ ≤ C) (n : ℕ) :
    let U := (1 : Matrix (Fin m) (Fin m) K) + N
    let invU := ∑ k ∈ Finset.range m, (negBinom n k : K) • N ^ k
    U ^ n * invU = 1 ∧ invU * U ^ n = 1 ∧
    (∀ i j : Fin m, ‖(U ^ n) i j‖ ≤ max 1 (C ^ (m - 1))) ∧
    (∀ i j : Fin m, ‖invU i j‖ ≤ max 1 (C ^ (m - 1))) := by
  intro U invU
  have hNm : N ^ m = 0 := strictUpperTriangular_nilpotent N hN_tri
  have hinv := unipotent_pow_inv_eq_sum hm N hNm n
  have hrange_ne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  have hpow_le_max : ∀ k : ℕ, k ≤ m - 1 → C ^ k ≤ max 1 (C ^ (m - 1)) := fun k hk => by
    rcases le_or_gt C 1 with hC1 | hC1
    · exact (pow_le_one₀ hC0 hC1).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ hC1.le hk).trans (le_max_right _ _)
  refine ⟨hinv.1, hinv.2, ?_, ?_⟩
  · intro i j
    dsimp only [U]
    rw [unipotent_pow_eq_sum hm N hNm n, Matrix.sum_apply]
    refine (norm_sum_le_ultra (Finset.range m) hrange_ne
      (fun k => ((n.choose k : K) • N ^ k) i j)).trans
      (Finset.sup'_le hrange_ne _ fun k hk => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hch : ‖(n.choose k : K)‖ ≤ 1 := norm_nat_le_one_of_ultra _
    have hNpow : ‖(N ^ k) i j‖ ≤ C ^ k := matrix_pow_entry_norm_le hm N hC k i j
    calc ‖(n.choose k : K)‖ * ‖(N ^ k) i j‖
        ≤ 1 * C ^ k := mul_le_mul hch hNpow (norm_nonneg _) zero_le_one
      _ = C ^ k := one_mul _
      _ ≤ max 1 (C ^ (m - 1)) := hpow_le_max k (by omega)
  · intro i j
    dsimp only [invU]
    rw [Matrix.sum_apply]
    refine (norm_sum_le_ultra (Finset.range m) hrange_ne
      (fun k => ((negBinom n k : K) • N ^ k) i j)).trans
      (Finset.sup'_le hrange_ne _ fun k hk => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hNpow : ‖(N ^ k) i j‖ ≤ C ^ k := matrix_pow_entry_norm_le hm N hC k i j
    calc ‖(negBinom n k : K)‖ * ‖(N ^ k) i j‖
        ≤ 1 * C ^ k := mul_le_mul (norm_negBinom_le_one n k) hNpow (norm_nonneg _) zero_le_one
      _ = C ^ k := one_mul _
      _ ≤ max 1 (C ^ (m - 1)) := hpow_le_max k (by omega)

/-- The standard `m × m` nilpotent Jordan shift matrix `S i j = 1` if `j = i + 1` else `0`. -/
def jordanShift (K : Type*) [Zero K] [One K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

/-- For the standard shift `S = jordanShift K m`, `(S ^ k) i j = 1` iff `j = i + k`. -/
theorem jordanShift_pow_apply {K : Type*} [CommRing K] (m : ℕ) :
    ∀ (k : ℕ) (i j : Fin m), ((jordanShift K m) ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, add_zero, Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ l : Fin m,
        ((jordanShift K m) ^ k) i l * jordanShift K m l j =
        if l.val = i.val + k ∧ j.val = l.val + 1 then 1 else 0 := fun l => by
      rw [ih i l]
      simp only [jordanShift, Matrix.of_apply]
      split_ifs <;> simp_all
    simp_rw [hterm]
    by_cases hj : j.val = i.val + (k + 1)
    · have hlt : i.val + k < m := by omega
      simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val + k, hlt⟩]
      · dsimp only
        have h1 : i.val + k = i.val + k ∧ i.val + (k + 1) = i.val + k + 1 := ⟨rfl, by omega⟩
        rw [ite_eq_left h1]
      · intro l _ hne
        have hne' : l.val ≠ i.val + k := fun h => hne (Fin.ext h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnot : ¬ (l.val = i.val + k ∧ j.val = l.val + 1) := fun ⟨h1, h2⟩ => hj (by omega)
      simp [hnot]

theorem jordanShift_strictUpper {K : Type*} [Zero K] [One K] (m : ℕ)
    (i j : Fin m) (h : j ≤ i) : jordanShift K m i j = 0 := by
  simp only [jordanShift, Matrix.of_apply]
  have hne : j.val ≠ i.val + 1 := by omega
  simp [hne]

/-- For a Jordan block `J = μ • (1 + S)` of size `m ≥ 1` over a non-archimedean field with
residue characteristic `p` (`p.Prime`, `‖(p : K)‖ < 1`):
- Every entry of `J ^ n` has norm `≤ ‖μ‖ ^ n` (for all `n`).
- For `e` with `m - 1 < p ^ e` and every `n = q * p ^ e + (m - 1)`, the `(0, m - 1)` entry
  has exact norm `‖μ‖ ^ n`!
- Consequently, when `μ ≠ 0`, there exist `c₁ > 0, c₂ > 0` such that
  `c₁ * ‖μ‖ ^ n ≤ max_{i j} ‖(J ^ n) i j‖ ≤ c₂ * ‖μ‖ ^ n` for ALL `n : ℕ`! -/
theorem jordanBlock_pow_bounds {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p m : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1) (hm : 0 < m)
    {μ : K} (hμ : μ ≠ 0) :
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let J : Matrix (Fin m) (Fin m) K := μ • (1 + jordanShift K m)
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ,
      c₁ * ‖μ‖ ^ n ≤
        (Finset.univ.product Finset.univ).sup' (⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
          (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) ∧
      (Finset.univ.product Finset.univ).sup' (⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
          (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) ≤ c₂ * ‖μ‖ ^ n := by
  intro _ J
  have hprod_ne : (Finset.univ.product Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hpow : ∀ n : ℕ, J ^ n = (μ ^ n) • (1 + jordanShift K m) ^ n := fun n => by
    dsimp only [J]; rw [smul_pow]
  have hupper : ∀ n (i j : Fin m), ‖(J ^ n) i j‖ ≤ ‖μ‖ ^ n := by
    intro n i j
    rw [hpow n, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow,
      unipotent_pow_eq_sum hm _ (strictUpperTriangular_nilpotent _ (jordanShift_strictUpper m)) n,
      Matrix.sum_apply]
    have hrange_ne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
    have hsum1 : ‖∑ k ∈ Finset.range m, ((n.choose k : K) • (jordanShift K m) ^ k) i j‖ ≤ 1 := by
      refine (norm_sum_le_ultra (Finset.range m) hrange_ne _).trans
        (Finset.sup'_le hrange_ne _ fun k _ => ?_)
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      have hch : ‖(n.choose k : K)‖ ≤ 1 := norm_nat_le_one_of_ultra _
      have hS : ‖((jordanShift K m) ^ k) i j‖ ≤ 1 := by
        rw [jordanShift_pow_apply]; split_ifs <;> simp
      calc ‖(n.choose k : K)‖ * ‖((jordanShift K m) ^ k) i j‖
          ≤ 1 * 1 := mul_le_mul hch hS (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖μ‖ ^ n * ‖∑ k ∈ Finset.range m, ((n.choose k : K) • (jordanShift K m) ^ k) i j‖
        ≤ ‖μ‖ ^ n * 1 := mul_le_mul_of_nonneg_left hsum1 (pow_nonneg (norm_nonneg _) n)
      _ = ‖μ‖ ^ n := mul_one _
  have hsup_le : ∀ n : ℕ,
      (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) ≤
      ‖μ‖ ^ n := fun n =>
    Finset.sup'_le hprod_ne _ fun ⟨i, j⟩ _ => hupper n i j
  have hentry_eq : ∀ (q e : ℕ), m - 1 < p ^ e →
      ‖(J ^ (q * p ^ e + (m - 1))) ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩‖ =
      ‖μ‖ ^ (q * p ^ e + (m - 1)) := by
    intro q e he
    apply le_antisymm (hupper _ _ _)
    rw [hpow, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow,
      unipotent_pow_eq_sum hm _ (strictUpperTriangular_nilpotent _ (jordanShift_strictUpper m)),
      Matrix.sum_apply]
    have hterm_eq : (∑ k ∈ Finset.range m, (((q * p ^ e + (m - 1)).choose k : K) •
        (jordanShift K m) ^ k) ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
        ((q * p ^ e + (m - 1)).choose (m - 1) : K) := by
      rw [Finset.sum_eq_single (m - 1)]
      · simp only [Matrix.smul_apply, smul_eq_mul, jordanShift_pow_apply]
        have hidx : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).val =
            (⟨0, hm⟩ : Fin m).val + (m - 1) := by simp
        rw [ite_eq_left hidx, mul_one]
      · intro k hk hne
        have hkm : k < m := Finset.mem_range.mp hk
        simp only [Matrix.smul_apply, smul_eq_mul, jordanShift_pow_apply]
        have hneq : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).val ≠
            (⟨0, hm⟩ : Fin m).val + k := by simp; omega
        rw [ite_eq_right hneq, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.sub_lt hm zero_lt_one)) hnot
    rw [hterm_eq, norm_choose_add_mul_pow_eq_one hp hpK q e (m - 1) he, mul_one]
  let e := m
  have he : m - 1 < p ^ e := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp2 m
    dsimp only [e]; omega
  have hrange_pe_ne : (Finset.range (2 * p ^ e + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  let B : ℝ := 1 + (Finset.range (2 * p ^ e + 1)).sup' hrange_pe_ne
    (fun d => (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ d) ij.1 ij.2‖))
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ (Finset.univ.product Finset.univ).sup' hprod_ne
        (fun ij : Fin m × Fin m => ‖(J ^ 0) ij.1 ij.2‖) :=
      le_trans (norm_nonneg ((J ^ 0) ⟨0, hm⟩ ⟨0, hm⟩))
        (Finset.le_sup' (f := fun ij : Fin m × Fin m => ‖(J ^ 0) ij.1 ij.2‖)
          (b := (⟨0, hm⟩, ⟨0, hm⟩))
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
    have h1 : 0 ≤ (Finset.range (2 * p ^ e + 1)).sup' hrange_pe_ne
        (fun d => (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ d) ij.1 ij.2‖)) :=
      h0.trans (Finset.le_sup' (f := fun d => (Finset.univ.product Finset.univ).sup' hprod_ne
        (fun ij : Fin m × Fin m => ‖(J ^ d) ij.1 ij.2‖)) (Finset.mem_range.mpr (Nat.succ_pos _)))
    dsimp only [B]; linarith
  let μ_min : ℝ := min 1 ‖μ‖
  have hμ_min_pos : 0 < μ_min := lt_min zero_lt_one (norm_pos_iff.mpr hμ)
  have hμ_min_le1 : μ_min ≤ 1 := min_le_left _ _
  have hμ_min_le : μ_min ≤ ‖μ‖ := min_le_right _ _
  have hlow_ge : ∀ n : ℕ, p ^ e ≤ n →
      (μ_min ^ (2 * p ^ e) / B) * ‖μ‖ ^ n ≤
        (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) := by
    intro n hn
    set q := n / p ^ e
    have hr_lt : n % p ^ e < p ^ e := Nat.mod_lt n (Nat.pow_pos hp.pos)
    have hdiv_mod : p ^ e * q + n % p ^ e = n := Nat.div_add_mod n (p ^ e)
    have hn_eq : n = q * p ^ e + n % p ^ e := by rw [mul_comm, hdiv_mod]
    set d := p ^ e + (m - 1) - n % p ^ e
    have hm1_le : m - 1 ≤ p ^ e := he.le
    have hd_le : d ≤ 2 * p ^ e := by
      have h1 : d ≤ p ^ e + (m - 1) := Nat.sub_le _ _
      dsimp only [d] at h1; omega
    have hn'_eq : (q + 1) * p ^ e + (m - 1) = n + d := by
      have hr_le : n % p ^ e ≤ p ^ e + (m - 1) := hr_lt.le.trans (Nat.le_add_right _ _)
      dsimp only [d]
      have h2 : n % p ^ e + (p ^ e + (m - 1) - n % p ^ e) = p ^ e + (m - 1) :=
        Nat.add_sub_of_le hr_le
      calc (q + 1) * p ^ e + (m - 1)
          = q * p ^ e + (p ^ e + (m - 1)) := by ring
        _ = q * p ^ e + (n % p ^ e + (p ^ e + (m - 1) - n % p ^ e)) := by rw [h2]
        _ = (q * p ^ e + n % p ^ e) + (p ^ e + (m - 1) - n % p ^ e) := (add_assoc _ _ _).symm
        _ = n + (p ^ e + (m - 1) - n % p ^ e) := by rw [← hn_eq]
    let i₀ : Fin m := ⟨0, hm⟩
    let j₀ : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hentry_n' : ‖(J ^ (n + d)) i₀ j₀‖ = ‖μ‖ ^ (n + d) := by
      rw [← hn'_eq]; exact hentry_eq (q + 1) e he
    have hmul_entry : (J ^ (n + d)) i₀ j₀ = ∑ l : Fin m, (J ^ n) i₀ l * (J ^ d) l j₀ := by
      rw [pow_add, Matrix.mul_apply]
    have hbound_n' : ‖μ‖ ^ (n + d) ≤
        (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) * B := by
      rw [← hentry_n', hmul_entry]
      refine (norm_sum_le_ultra Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _).trans ?_
      refine Finset.sup'_le ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _ fun l _ => ?_
      rw [norm_mul]
      have h1 : ‖(J ^ n) i₀ l‖ ≤
          (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) :=
        Finset.le_sup' (f := fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖)
          (b := (i₀, l)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      have h2 : ‖(J ^ d) l j₀‖ ≤ B := by
        have hd_le_sup : ‖(J ^ d) l j₀‖ ≤
            (Finset.range (2 * p ^ e + 1)).sup' hrange_pe_ne
              (fun d' => (Finset.univ.product Finset.univ).sup' hprod_ne
                (fun ij : Fin m × Fin m => ‖(J ^ d') ij.1 ij.2‖)) :=
          le_trans (Finset.le_sup' (f := fun ij : Fin m × Fin m => ‖(J ^ d) ij.1 ij.2‖)
            (b := (l, j₀)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
            (Finset.le_sup' (f := fun d' => (Finset.univ.product Finset.univ).sup' hprod_ne
              (fun ij : Fin m × Fin m => ‖(J ^ d') ij.1 ij.2‖)) (Finset.mem_range.mpr (by omega)))
        linarith
      exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
    have hμn_le : μ_min ^ (2 * p ^ e) * ‖μ‖ ^ n ≤ ‖μ‖ ^ (n + d) := by
      rw [pow_add, mul_comm (‖μ‖ ^ n) (‖μ‖ ^ d)]
      have hpow_le : μ_min ^ (2 * p ^ e) ≤ ‖μ‖ ^ d := by
        calc μ_min ^ (2 * p ^ e)
            ≤ μ_min ^ d := pow_le_pow_of_le_one hμ_min_pos.le hμ_min_le1 hd_le
          _ ≤ ‖μ‖ ^ d := pow_le_pow_left₀ hμ_min_pos.le hμ_min_le d
      exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (norm_nonneg μ) n)
    have hdiv : μ_min ^ (2 * p ^ e) * ‖μ‖ ^ n ≤
        (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) * B :=
      hμn_le.trans hbound_n'
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hB_pos).mpr hdiv
  have hJ_pos : ∀ n : ℕ, 0 < (Finset.univ.product Finset.univ).sup' hprod_ne
      (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) := by
    intro n
    have hdet1 : (1 + jordanShift K m).det = 1 := by
      have htri : (1 + jordanShift K m).BlockTriangular id := fun i j h => by
        have hlt : j < i := h
        simp [Matrix.one_apply_ne (ne_of_gt hlt), jordanShift_strictUpper m i j (le_of_lt hlt)]
      rw [Matrix.det_of_isUpperTriangular htri]
      simp [jordanShift]
    have hdetJ : (J ^ n).det = μ ^ (m * n) := by
      rw [hpow n, Matrix.det_smul, Matrix.det_pow, hdet1, one_pow, mul_one, Fintype.card_fin,
        ← pow_mul, mul_comm]
    have hne0 : (J ^ n).det ≠ 0 := by
      rw [hdetJ]; exact pow_ne_zero _ hμ
    have hex : ∃ ij : Fin m × Fin m, (J ^ n) ij.1 ij.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : J ^ n = 0 := by ext i j; exact hall (i, j)
      rw [h0, Matrix.det_zero] at hne0
      exact hne0 rfl
    obtain ⟨⟨i, j⟩, hij⟩ := hex
    exact lt_of_lt_of_le (norm_pos_iff.mpr hij)
      (Finset.le_sup' (f := fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖)
        (Finset.mem_product.mpr ⟨Finset.mem_univ (i, j).1, Finset.mem_univ (i, j).2⟩))
  have hrange_e_ne : (Finset.range (p ^ e)).Nonempty := Finset.nonempty_range_iff.mpr (Nat.pow_pos hp.pos).ne'
  let c_small : ℝ := (Finset.range (p ^ e)).inf' hrange_e_ne
    (fun n => (Finset.univ.product Finset.univ).sup' hprod_ne
      (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) / ‖μ‖ ^ n)
  have hc_small_pos : 0 < c_small := by
    rw [Finset.lt_inf'_iff]
    intro n _
    exact div_pos (hJ_pos n) (pow_pos (norm_pos_iff.mpr hμ) n)
  have hc_large_pos : 0 < μ_min ^ (2 * p ^ e) / B := div_pos (pow_pos hμ_min_pos _) hB_pos
  refine ⟨min c_small (μ_min ^ (2 * p ^ e) / B), 1, lt_min hc_small_pos hc_large_pos, zero_lt_one, fun n => ⟨?_, ?_⟩⟩
  · by_cases hn : n < p ^ e
    · have hle1 : c_small ≤
          (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) / ‖μ‖ ^ n :=
        Finset.inf'_le (f := fun n => (Finset.univ.product Finset.univ).sup' hprod_ne
          (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) / ‖μ‖ ^ n) (Finset.mem_range.mpr hn)
      have hle2 : min c_small (μ_min ^ (2 * p ^ e) / B) * ‖μ‖ ^ n ≤
          ((Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) / ‖μ‖ ^ n) * ‖μ‖ ^ n :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hle1) (pow_nonneg (norm_nonneg _) n)
      have hcancel : ((Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) / ‖μ‖ ^ n) * ‖μ‖ ^ n =
          (Finset.univ.product Finset.univ).sup' hprod_ne (fun ij : Fin m × Fin m => ‖(J ^ n) ij.1 ij.2‖) :=
        div_mul_cancel₀ _ (pow_ne_zero n (norm_pos_iff.mpr hμ).ne')
      rwa [hcancel] at hle2
    · push Not at hn
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (norm_nonneg _) n) |>.trans (hlow_ge n hn)
  · rw [one_mul]
    exact hsup_le n

/-! ### Part 2: Jordan chains for nilpotent & general endomorphisms -/

/-- A Jordan chain of length `len ≥ 1` for a nilpotent endomorphism `N`:
`N (vec 0) = 0`, `N (vec (j + 1)) = vec j`. -/
structure NilpotentChain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : Module.End K V) where
  len : ℕ
  len_pos : 0 < len
  vec : Fin len → V
  zero_head : N (vec ⟨0, len_pos⟩) = 0
  step : ∀ j : ℕ, (hj : j + 1 < len) → N (vec ⟨j + 1, hj⟩) = vec ⟨j, by omega⟩

/-- Flatten a family of chains into a single indexed family of vectors. -/
def chainVec {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : Module.End K V} (C : ι → NilpotentChain N) :
    (Σ k : ι, Fin (C k).len) → V :=
  fun p => (C p.1).vec p.2

/-- Extend a chain `C` by one step on the right via `w` with `N w = C.vec (len - 1)`. -/
def extendChain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : Module.End K V} (C : NilpotentChain N) (w : V)
    (hw : N w = C.vec ⟨C.len - 1, Nat.sub_lt C.len_pos zero_lt_one⟩) : NilpotentChain N where
  len := C.len + 1
  len_pos := Nat.succ_pos C.len
  vec j := if h : j.val < C.len then C.vec ⟨j.val, h⟩ else w
  zero_head := by
    have h0 : 0 < C.len := C.len_pos
    simp only [h0, ↓reduceDIte]
    exact C.zero_head
  step j hj := by
    by_cases h : j + 1 < C.len
    · have hjlt : j < C.len := by omega
      simp only [h, hjlt, ↓reduceDIte]
      exact C.step j h
    · have hjlt : j < C.len := by omega
      simp only [h, hjlt, ↓reduceDIte]
      have hj_eq : (⟨j, hjlt⟩ : Fin C.len) = ⟨C.len - 1, Nat.sub_lt C.len_pos zero_lt_one⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hj_eq]
      exact hw

/-- Linear independence of a family of chains implies `iSupIndep` of their spans. -/
private theorem iSupIndep_chainSpan_of_linearIndependent {K V ι : Type*} [Field K] [Fintype ι]
    [AddCommGroup V] [Module K V] {N : Module.End K V}
    (C : ι → NilpotentChain N) (hli : LinearIndependent K (chainVec C)) :
    iSupIndep (fun k : ι => Submodule.span K (Set.range (C k).vec)) := by
  rw [iSupIndep_def]
  intro k
  rw [disjoint_iff_inf_le]
  intro x ⟨hxk, hxrest⟩
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hxk
  obtain ⟨a, rfl⟩ := hxk
  change ∑ j : Fin (C k).len, a j • (C k).vec j = 0
  have hxrest' : (∑ j : Fin (C k).len, a j • (C k).vec j) ∈
      (⨆ j ∈ Finset.univ.erase k, Submodule.span K (Set.range (C j).vec) : Submodule K V) := by
    have hle : (⨆ j ≠ k, Submodule.span K (Set.range (C j).vec) : Submodule K V) ≤
        (⨆ j ∈ Finset.univ.erase k, Submodule.span K (Set.range (C j).vec) : Submodule K V) :=
      iSup₂_le fun j hj => le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) le_rfl
    exact hle (SetLike.mem_coe.mp hxrest)
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hxrest'
  obtain ⟨c, hc1, hc2⟩ := hxrest'
  have hcoeff : ∀ l : ι, ∃ b : Fin (C l).len → K,
      (if l = k then (0 : V) else c l) = ∑ j : Fin (C l).len, b j • (C l).vec j := fun l => by
    by_cases hlk : l = k
    · exact ⟨0, by simp [hlk]⟩
    · simp only [hlk, ↓reduceIte]
      have hcl : c l ∈ Submodule.span K (Set.range (C l).vec) := by
        by_cases hmem : l ∈ Finset.univ.erase k
        · have h := hc1 l
          rw [iSup_pos hmem] at h
          exact h
        · have h := hc1 l
          rw [iSup_neg hmem] at h
          rw [Submodule.mem_bot] at h
          rw [h]
          exact Submodule.zero_mem _
      rw [Submodule.mem_span_range_iff_exists_fun] at hcl
      exact ⟨Classical.choose hcl, (Classical.choose_spec hcl).symm⟩
  choose b hb using hcoeff
  let g : (Σ l : ι, Fin (C l).len) → K := fun p =>
    (if h : p.1 = k then a (h ▸ p.2) else 0) - b p.1 p.2
  have hg : ∑ p : Σ l : ι, Fin (C l).len, g p • chainVec C p = 0 := by
    rw [Fintype.sum_sigma]
    have hsum_eq : ∑ l : ι, ∑ j : Fin (C l).len, g ⟨l, j⟩ • chainVec C ⟨l, j⟩ =
        (∑ j : Fin (C k).len, a j • (C k).vec j) -
        ∑ l : ι, ∑ j : Fin (C l).len, b l j • (C l).vec j := by
      have h1 : ∑ l : ι, ∑ j : Fin (C l).len, (if h : l = k then a (h ▸ j) else 0) • (C l).vec j =
          ∑ j : Fin (C k).len, a j • (C k).vec j := by
        rw [Finset.sum_eq_single k
          (fun l _ hlk => Finset.sum_eq_zero fun j _ => by simp [hlk])
          (fun hnot => absurd (Finset.mem_univ k) hnot)]
        simp only [↓reduceDIte]
      have h2 : ∑ l : ι, ∑ j : Fin (C l).len, g ⟨l, j⟩ • chainVec C ⟨l, j⟩ =
          (∑ l : ι, ∑ j : Fin (C l).len, (if h : l = k then a (h ▸ j) else 0) • (C l).vec j) -
          ∑ l : ι, ∑ j : Fin (C l).len, b l j • (C l).vec j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g, chainVec]
        rw [sub_smul]
      rw [h2, h1]
    rw [hsum_eq, sub_eq_zero, ← hc2, Finsupp.sum]
    rw [Finset.sum_subset (Finset.subset_univ c.support)
      (fun l _ hl => Finsupp.notMem_support_iff.mp hl)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hbk := hb l
    by_cases hlk : l = k
    · have hbk' : (0 : V) = ∑ j : Fin (C l).len, b l j • (C l).vec j := by
        have h1 := hbk; rw [ite_eq_left hlk] at h1; exact h1
      have hk0 : c l = 0 := by
        have h := hc1 l
        have hnotmem : l ∉ Finset.univ.erase k := fun hm => (Finset.mem_erase.mp hm).1 hlk
        rw [iSup_neg hnotmem, Submodule.mem_bot] at h
        exact h
      exact hk0.trans hbk'
    · simp only [hlk, ↓reduceIte] at hbk
      exact hbk
  have ha_eq_b : ∀ j : Fin (C k).len, a j = b k j := fun j => by
    have hj0 := (Fintype.linearIndependent_iff.mp hli) g hg ⟨k, j⟩
    dsimp only [g] at hj0
    simp only [↓reduceDIte] at hj0
    exact sub_eq_zero.mp hj0
  have hbk := hb k
  simp only [↓reduceIte] at hbk
  calc ∑ j : Fin (C k).len, a j • (C k).vec j
      = ∑ j : Fin (C k).len, b k j • (C k).vec j :=
        Finset.sum_congr rfl fun j _ => by rw [ha_eq_b j]
    _ = 0 := hbk.symm

/-- Every nilpotent endomorphism `N` on a finite-dimensional vector space `V` over any
field `K` admits a basis of Jordan chains (`LinearIndependent` and spanning `⊤`). -/
theorem exists_nilpotent_jordan_chains {K : Type*} [Field K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ (N : Module.End K V), IsNilpotent N →
      ∃ (r : ℕ) (C : Fin r → NilpotentChain N),
        LinearIndependent K (chainVec C) ∧
        (⨆ k : Fin r, Submodule.span K (Set.range (C k).vec)) = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hdim N ⟨d, hd⟩
    by_cases hn0 : n = 0
    · refine ⟨0, Fin.elim0, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]; intro g hg p; exact Fin.elim0 p.1
      · have hbot : (⊥ : Submodule K V) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_bot]; exact (hdim.trans hn0).symm)
        rw [eq_top_iff]
        refine le_top.trans ?_
        rw [← hbot]
        exact bot_le
    · have hex_v0 : ∃ v₀ : V, v₀ ≠ 0 ∧ N v₀ = 0 := by
        have hex_ne : ∃ x : V, x ≠ 0 := by
          by_contra hall
          push Not at hall
          have hbot : (⊥ : Submodule K V) = ⊤ := by
            rw [eq_top_iff]; intro x _; rw [Submodule.mem_bot]; exact hall x
          have h0 : finrank K V = 0 := by rw [← finrank_top, ← hbot, finrank_bot]
          omega
        obtain ⟨x, hx0⟩ := hex_ne
        have hnot_inj : ¬ Function.Injective N := by
          intro hinj
          have hpow_inj : ∀ k : ℕ, Function.Injective (N ^ k) := fun k => by
            induction k with
            | zero => exact Function.injective_id
            | succ k ihk =>
              rw [pow_succ']
              exact hinj.comp ihk
          have hdx : (N ^ d) x = 0 := by rw [hd]; rfl
          have hxd : x = (N ^ d) x := hpow_inj d (by rw [hd]; rfl)
          exact hx0 (hxd.trans hdx)
        have hker : LinearMap.ker N ≠ ⊥ := by
          intro hbot; exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
        obtain ⟨v₀, hv₀_ker, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
        exact ⟨v₀, hv₀0, hv₀_ker⟩
      obtain ⟨v₀, hv₀0, hNv₀⟩ := hex_v0
      let L : Submodule K V := K ∙ v₀
      let π : V →ₗ[K] V ⧸ L := L.mkQ
      have hfinL : finrank K L = 1 := finrank_span_singleton hv₀0
      have hfinQ : finrank K (V ⧸ L) + 1 = n := by
        have h := LinearMap.finrank_range_add_finrank_ker π
        rw [Submodule.range_mkQ, Submodule.ker_mkQ, finrank_top, hfinL, hdim] at h
        exact h
      have hlt : finrank K (V ⧸ L) < n := by omega
      have hNL : L ≤ L.comap N := by
        rw [Submodule.span_le]
        rintro _ hx
        change _ ∈ {v₀} at hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        change N v₀ ∈ L
        rw [hNv₀]; exact Submodule.zero_mem L
      let N' : Module.End K (V ⧸ L) := Submodule.mapQ L L N hNL
      have hπN : ∀ x : V, π (N x) = N' (π x) := fun _ => rfl
      have hπNpow : ∀ (k : ℕ) (x : V), π ((N ^ k) x) = (N' ^ k) (π x) := fun k => by
        induction k with
        | zero => intro x; simp
        | succ k ihk =>
          intro x
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, hπN, ihk]
      have hN'_nil : IsNilpotent N' := ⟨d, by
        apply LinearMap.ext; intro y
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L y
        rw [← hπNpow, hd]; simp⟩
      obtain ⟨r, C', hli', htop'⟩ := ih (finrank K (V ⧸ L)) hlt rfl N' hN'_nil
      have hlift_vec : ∀ (k : Fin r) (j : Fin (C' k).len), ∃ u : V, π u = (C' k).vec j :=
        fun k j => Submodule.mkQ_surjective L ((C' k).vec j)
      choose u hu using hlift_vec
      have hmemL : ∀ x : V, π x = 0 → ∃ c : K, x = c • v₀ := fun x hx => by
        have h : x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hx
        rw [Submodule.mem_span_singleton] at h
        obtain ⟨a, ha⟩ := h
        exact ⟨a, ha.symm⟩
      have hN_u0 : ∀ k : Fin r, ∃ c : K, N (u k ⟨0, (C' k).len_pos⟩) = c • v₀ :=
        fun k => hmemL _ (by rw [hπN, hu, (C' k).zero_head])
      choose c hc using hN_u0
      have hN_step : ∀ (k : Fin r) (j : ℕ) (hj : j + 1 < (C' k).len),
          ∃ α : K, N (u k ⟨j + 1, hj⟩) = u k ⟨j, by omega⟩ + α • v₀ :=
        fun k j hj => by
          obtain ⟨α, hα⟩ := hmemL (N (u k ⟨j + 1, hj⟩) - u k ⟨j, by omega⟩)
            (by rw [map_sub, hπN, hu, hu, (C' k).step j hj, sub_self])
          exact ⟨α, by rw [← hα]; abel⟩
      choose α hα using hN_step
      let w (k : Fin r) (j : Fin (C' k).len) : V :=
        u k j + if h : j.val + 1 < (C' k).len then α k j.val h • v₀ else 0
      have hπw : ∀ (k : Fin r) (j : Fin (C' k).len), π (w k j) = (C' k).vec j := fun k j => by
        dsimp only [w]
        rw [map_add, hu]
        have hv0 : π v₀ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)
        split_ifs with h
        · rw [map_smul, hv0, smul_zero, add_zero]
        · exact add_zero _
      have hNw_step : ∀ (k : Fin r) (j : ℕ) (hj : j + 1 < (C' k).len),
          N (w k ⟨j + 1, hj⟩) = w k ⟨j, by omega⟩ := fun k j hj => by
        dsimp only [w]
        rw [map_add, hα k j hj]
        by_cases hj2 : j + 2 < (C' k).len
        · rw [dite_eq_left hj2, map_smul, hNv₀, smul_zero, add_zero, dite_eq_left hj]
        · rw [dite_eq_right hj2, map_zero, add_zero, dite_eq_left hj]
      have hNw_0 : ∀ k : Fin r, N (w k ⟨0, (C' k).len_pos⟩) = c k • v₀ := fun k => by
        dsimp only [w]
        by_cases h2 : 1 < (C' k).len
        · rw [dite_eq_left h2, map_add, hc k, map_smul, hNv₀, smul_zero, add_zero]
        · rw [dite_eq_right h2, add_zero, hc k]
      let mkChain (k : Fin r) (v : Fin (C' k).len → V)
          (h0 : N (v ⟨0, (C' k).len_pos⟩) = 0)
          (hstep : ∀ (j : ℕ) (hj : j + 1 < (C' k).len),
            N (v ⟨j + 1, hj⟩) = v ⟨j, by omega⟩) :
          NilpotentChain N :=
        { len := (C' k).len
          len_pos := (C' k).len_pos
          vec := v
          zero_head := h0
          step := fun j hj => hstep j hj }
      let C_ext (k : Fin r) (hck : c k ≠ 0) : NilpotentChain N :=
        { len := (C' k).len + 1
          len_pos := Nat.succ_pos _
          vec := fun j =>
            if h : 0 < j.val then
              (c k)⁻¹ • w k ⟨j.val - 1, by have := j.isLt; omega⟩
            else v₀
          zero_head := by
            have hnot : ¬ (0 < 0) := Nat.lt_irrefl 0
            rw [dite_eq_right hnot]; exact hNv₀
          step := fun j hj => by
            have hjlt : j < (C' k).len := by have := hj; omega
            by_cases hj0 : j = 0
            · subst hj0
              have hpos1 : 0 < 1 := Nat.zero_lt_one
              have hnot0 : ¬ (0 < 0) := Nat.lt_irrefl 0
              rw [dite_eq_left hpos1, dite_eq_right hnot0, map_smul]
              have hidx0 : (⟨1 - 1, by omega⟩ : Fin (C' k).len) = ⟨0, (C' k).len_pos⟩ := rfl
              rw [hidx0, hNw_0 k, smul_smul, inv_mul_cancel₀ hck, one_smul]
            · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
              have hj1pos : 0 < j + 1 := Nat.succ_pos j
              rw [dite_eq_left hj1pos, dite_eq_left hjpos, map_smul]
              have hst := hNw_step k (j - 1) (by omega)
              have hst' : N (w k ⟨j, by omega⟩) = w k ⟨j - 1, by omega⟩ := by
                have h2 : (⟨j - 1 + 1, by omega⟩ : Fin (C' k).len) = ⟨j, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                simpa [h2] using hst
              have hidx2 : (⟨j + 1 - 1, by omega⟩ : Fin (C' k).len) = ⟨j, by omega⟩ := rfl
              rw [hidx2, hst'] }
      let S_nz : Finset (Fin r) := Finset.univ.filter (fun k => c k ≠ 0)
      by_cases hS : S_nz.Nonempty
      · obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := S_nz.exists_max_image (fun k => (C' k).len) hS
        have hck₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
        let C : Fin r → NilpotentChain N := fun k =>
          if hck : c k ≠ 0 then
            if hk : k = k₀ then
              { len := (C' k).len + 1
                len_pos := Nat.succ_pos _
                vec := (C_ext k hck).vec
                zero_head := (C_ext k hck).zero_head
                step := (C_ext k hck).step }
            else
              have hle_len : (C' k).len ≤ (C' k₀).len :=
                hk₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)
              let v' : Fin (C' k).len → V := fun j =>
                w k j - c k • (C_ext k₀ hck₀).vec ⟨j.val + 1,
                  Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt hle_len)⟩
              mkChain k v'
                (by
                  dsimp only [v']
                  rw [map_sub, hNw_0 k, map_smul]
                  have hlt1 : 1 < (C_ext k₀ hck₀).len := Nat.succ_lt_succ (C' k₀).len_pos
                  have hlt0 : 0 < (C_ext k₀ hck₀).len := Nat.zero_lt_succ (C' k₀).len
                  have hstep1 : N ((C_ext k₀ hck₀).vec ⟨1, hlt1⟩) = v₀ := by
                    have hs := (C_ext k₀ hck₀).step 0 hlt1
                    have h0 : (C_ext k₀ hck₀).vec ⟨0, hlt0⟩ = v₀ := by
                      dsimp only [C_ext]; rw [dite_eq_right (Nat.lt_irrefl 0)]
                    exact hs.trans h0
                  have hfin : (⟨(⟨0, (C' k).len_pos⟩ : Fin (C' k).len).val + 1,
                        Nat.succ_lt_succ (Nat.lt_of_lt_of_le (C' k).len_pos hle_len)⟩ :
                      Fin (C_ext k₀ hck₀).len) = ⟨1, hlt1⟩ := by
                    apply Fin.ext; rfl
                  rw [hfin, hstep1, sub_self])
                (fun j hj => by
                  dsimp only [v']
                  rw [map_sub, map_smul, hNw_step k j hj]
                  have hj1_lt : j + 1 < (C' k₀).len := Nat.lt_of_lt_of_le hj hle_len
                  have hlt_j2 : (j + 1) + 1 < (C_ext k₀ hck₀).len := Nat.succ_lt_succ hj1_lt
                  have hs : N ((C_ext k₀ hck₀).vec ⟨(j + 1) + 1, hlt_j2⟩) =
                      (C_ext k₀ hck₀).vec ⟨j + 1, by change j + 1 < (C' k₀).len + 1; omega⟩ :=
                    (C_ext k₀ hck₀).step (j + 1) hlt_j2
                  rw [hs])
          else
            mkChain k (w k) (by rw [hNw_0 k, not_not.mp hck, zero_smul])
              (fun j hj => hNw_step k j hj)
        have hlen_k0 : (C k₀).len = (C' k₀).len + 1 := by
          dsimp only [C]; rw [dite_eq_left hck₀, dite_eq_left rfl]
        have hlen_ne : ∀ k : Fin r, k ≠ k₀ → (C k).len = (C' k).len := fun k hk => by
          dsimp only [C]; split_ifs <;> rfl
        have hlen_ne_lt : ∀ (k : Fin r), k ≠ k₀ → ∀ j : Fin (C k).len, j.val < (C' k).len :=
          fun k hk j => by have hj := j.isLt; have heq := hlen_ne k hk; exact heq ▸ hj
        let toCk (k : Fin r) (hk : k ≠ k₀) (idx : Fin (C' k).len) : Fin (C k).len :=
          idx.cast (hlen_ne k hk).symm
        have htoCk_val : ∀ (k : Fin r) (hk : k ≠ k₀) (idx : Fin (C' k).len),
            (toCk k hk idx).val = idx.val := fun _ _ _ => rfl
        have hvec_of_eq {X Y : NilpotentChain N} (h : X = Y) (j : Fin X.len) :
            X.vec j = Y.vec (j.cast (congrArg NilpotentChain.len h)) := by
          subst h; rfl
        have hC0_vec : ∀ j : Fin (C k₀).len,
            (C k₀).vec j = (C_ext k₀ hck₀).vec (j.cast hlen_k0) := fun j => by
          have hEq : C k₀ = C_ext k₀ hck₀ := by
            dsimp only [C]; rw [dite_eq_left hck₀, dite_eq_left rfl]
          exact hvec_of_eq hEq j
        have hπ_k0 : ∀ j : Fin (C k₀).len,
            π (chainVec C ⟨k₀, j⟩) =
              if hj : 0 < j.val then
                (c k₀)⁻¹ • (C' k₀).vec ⟨j.val - 1, by have hjlt : j.val < (C' k₀).len + 1 := hlen_k0 ▸ j.isLt; omega⟩
              else 0 := fun j => by
          change π ((C k₀).vec j) = _
          rw [hC0_vec j]
          dsimp only [C_ext]
          by_cases hj : 0 < j.val
          · rw [dite_eq_left hj, dite_eq_left (show 0 < (j.cast hlen_k0).val from hj), map_smul, hπw]
            congr 1
          · rw [dite_eq_right hj, dite_eq_right (show ¬ 0 < (j.cast hlen_k0).val from hj)]
            exact (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)
        have hπ_ne : ∀ (k : Fin r) (hk : k ≠ k₀) (j : Fin (C k).len),
            π (chainVec C ⟨k, j⟩) =
              (C' k).vec (j.cast (hlen_ne k hk)) -
              if hck : c k = 0 then 0 else
                (c k * (c k₀)⁻¹) • (C' k₀).vec ⟨j.val, by
                  have hle : (C' k).len ≤ (C' k₀).len :=
                    hk₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)
                  have hjlt := hlen_ne_lt k hk j
                  exact Nat.lt_of_lt_of_le hjlt hle⟩ := fun k hk j => by
          have hjlt := hlen_ne_lt k hk j
          by_cases hck : c k = 0
          · rw [dite_eq_left hck, sub_zero]
            have hEq : C k = mkChain k (w k) (by rw [hNw_0 k, hck, zero_smul]) (fun i hi => hNw_step k i hi) := by
              dsimp only [C]; rw [dite_eq_right (not_not.mpr hck)]
            have hv := hvec_of_eq hEq j
            change π ((C k).vec j) = _
            rw [hv]; change π (w k (j.cast (hlen_ne k hk))) = _; rw [hπw]
          · rw [dite_eq_right hck]
            have hle_len : (C' k).len ≤ (C' k₀).len :=
              hk₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)
            have hEq : C k = mkChain k (fun j' : Fin (C' k).len =>
                w k j' - c k • (C_ext k₀ hck₀).vec ⟨j'.val + 1,
                  Nat.succ_lt_succ (Nat.lt_of_lt_of_le j'.isLt hle_len)⟩)
                (by
                  rw [map_sub, hNw_0 k, map_smul]
                  have hlt1 : 1 < (C_ext k₀ hck₀).len := Nat.succ_lt_succ (C' k₀).len_pos
                  have hlt0 : 0 < (C_ext k₀ hck₀).len := Nat.zero_lt_succ (C' k₀).len
                  have hstep1 : N ((C_ext k₀ hck₀).vec ⟨1, hlt1⟩) = v₀ := by
                    have hs := (C_ext k₀ hck₀).step 0 hlt1
                    have h0 : (C_ext k₀ hck₀).vec ⟨0, hlt0⟩ = v₀ := by
                      dsimp only [C_ext]; rw [dite_eq_right (Nat.lt_irrefl 0)]
                    exact hs.trans h0
                  have hfin : (⟨(⟨0, (C' k).len_pos⟩ : Fin (C' k).len).val + 1,
                        Nat.succ_lt_succ (Nat.lt_of_lt_of_le (C' k).len_pos hle_len)⟩ :
                      Fin (C_ext k₀ hck₀).len) = ⟨1, hlt1⟩ := by
                    apply Fin.ext; rfl
                  rw [hfin, hstep1, sub_self])
                (fun i hi => by
                  rw [map_sub, map_smul, hNw_step k i hi]
                  have hi1_lt : i + 1 < (C' k₀).len := Nat.lt_of_lt_of_le hi hle_len
                  have hlt_i2 : (i + 1) + 1 < (C_ext k₀ hck₀).len := Nat.succ_lt_succ hi1_lt
                  have hs : N ((C_ext k₀ hck₀).vec ⟨(i + 1) + 1, hlt_i2⟩) =
                      (C_ext k₀ hck₀).vec ⟨i + 1, by change i + 1 < (C' k₀).len + 1; omega⟩ :=
                    (C_ext k₀ hck₀).step (i + 1) hlt_i2
                  rw [hs]) := by
              dsimp only [C]; rw [dite_eq_left hck, dite_eq_right hk]
            have hv := hvec_of_eq hEq j
            change π ((C k).vec j) = _
            rw [hv]
            dsimp only [mkChain]
            rw [map_sub, hπw]
            congr 1
            have hpos : 0 < (j.cast (hlen_ne k hk)).val + 1 := Nat.succ_pos _
            rw [map_smul]
            have hπ_ext : π ((C_ext k₀ hck₀).vec ⟨(j.cast (hlen_ne k hk)).val + 1,
                  Nat.succ_lt_succ (Nat.lt_of_lt_of_le (j.cast (hlen_ne k hk)).isLt hle_len)⟩) =
                (c k₀)⁻¹ • (C' k₀).vec ⟨j.val, Nat.lt_of_lt_of_le hjlt hle_len⟩ := by
              dsimp only [C_ext]
              rw [dite_eq_left hpos, map_smul, hπw]
              exact congrArg ((c k₀)⁻¹ • ·) (congrArg (C' k₀).vec (Fin.ext (by simp)))
            rw [hπ_ext, smul_smul]
        have herase_proj : ∀ (d : ∀ k : Fin r, Fin (C' k).len → K),
            π (∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
              d k.1 idx • (C k.1).vec (toCk k.1 (Finset.mem_erase.mp k.2).1 idx)) =
            (∑ k ∈ Finset.univ.erase k₀, ∑ idx : Fin (C' k).len, d k idx • (C' k).vec idx) -
            ∑ idx : Fin (C' k₀).len,
              (∑ k ∈ (Finset.univ.erase k₀).attach,
                if hck : c k.1 = 0 then 0 else
                  if hlt : idx.val < (C' k.1).len then
                    (c k.1 * (c k₀)⁻¹) * d k.1 ⟨idx.val, hlt⟩
                  else 0) • (C' k₀).vec idx := by
          intro d
          rw [map_sum]
          have hstep_k : ∀ k ∈ (Finset.univ.erase k₀).attach,
              π (∑ idx : Fin (C' k.1).len,
                d k.1 idx • (C k.1).vec (toCk k.1 (Finset.mem_erase.mp k.2).1 idx)) =
              (∑ idx : Fin (C' k.1).len, d k.1 idx • (C' k.1).vec idx) -
              ∑ idx : Fin (C' k.1).len,
                if hck : c k.1 = 0 then (0 : V ⧸ L) else
                  ((c k.1 * (c k₀)⁻¹) * d k.1 idx) •
                  (C' k₀).vec ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt
                    (hk₀_max k.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩))⟩ := by
            intro k _
            have hkne : k.1 ≠ k₀ := (Finset.mem_erase.mp k.2).1
            rw [map_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [map_smul]
            have hpe : π (chainVec C ⟨k.1, toCk k.1 hkne idx⟩) =
                (C' k.1).vec idx -
                if hck : c k.1 = 0 then 0 else
                  (c k.1 * (c k₀)⁻¹) • (C' k₀).vec ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt
                    (hk₀_max k.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩))⟩ := by
              rw [hπ_ne k.1 hkne (toCk k.1 hkne idx)]
              have hcast : (toCk k.1 hkne idx).cast (hlen_ne k.1 hkne) = idx := Fin.ext rfl
              rw [hcast]
              congr 1
            change d k.1 idx • π (chainVec C ⟨k.1, toCk k.1 hkne idx⟩) = _
            rw [hpe, smul_sub]
            congr 1
            split_ifs with hck
            · simp
            · rw [smul_smul, mul_comm]
          rw [Finset.sum_congr rfl hstep_k, Finset.sum_sub_distrib,
            Finset.sum_attach (Finset.univ.erase k₀)
              (fun k => ∑ idx : Fin (C' k).len, d k idx • (C' k).vec idx)]
          congr 1
          have hswap : ∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
                (if hck : c k.1 = 0 then (0 : V ⧸ L) else
                  ((c k.1 * (c k₀)⁻¹) * d k.1 idx) •
                  (C' k₀).vec ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt
                    (hk₀_max k.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩))⟩) =
              ∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx0 : Fin (C' k₀).len,
                (if hck : c k.1 = 0 then 0 else
                  if hlt : idx0.val < (C' k.1).len then
                    (c k.1 * (c k₀)⁻¹) * d k.1 ⟨idx0.val, hlt⟩
                  else 0) • (C' k₀).vec idx0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hck : c k.1 = 0
            · simp [hck]
            · have hle : (C' k.1).len ≤ (C' k₀).len :=
                hk₀_max k.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)
              let emb : Fin (C' k.1).len → Fin (C' k₀).len :=
                fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hle⟩
              have hemb_inj : Function.Injective emb := fun i₁ i₂ hEq =>
                Fin.ext (by simpa [emb] using congrArg Fin.val hEq)
              symm
              have hrhs_eq : ∑ idx : Fin (C' k.1).len,
                    (if hck : c k.1 = 0 then (0 : V ⧸ L) else
                      ((c k.1 * (c k₀)⁻¹) * d k.1 idx) •
                      (C' k₀).vec ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hle⟩) =
                  ∑ idx0 ∈ Finset.univ.image emb,
                    (if hlt : idx0.val < (C' k.1).len then
                      (c k.1 * (c k₀)⁻¹) * d k.1 ⟨idx0.val, hlt⟩ else 0) • (C' k₀).vec idx0 := by
                rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
                refine Finset.sum_congr rfl fun idx _ => ?_
                simp only [hck, ↓reduceDIte, emb, idx.isLt]
              have hlhs_eq : ∑ idx0 : Fin (C' k₀).len,
                    (if hck : c k.1 = 0 then 0 else
                      if hlt : idx0.val < (C' k.1).len then
                        (c k.1 * (c k₀)⁻¹) * d k.1 ⟨idx0.val, hlt⟩
                      else 0) • (C' k₀).vec idx0 =
                  ∑ idx0 : Fin (C' k₀).len,
                    (if hlt : idx0.val < (C' k.1).len then
                      (c k.1 * (c k₀)⁻¹) * d k.1 ⟨idx0.val, hlt⟩
                    else 0) • (C' k₀).vec idx0 :=
                Finset.sum_congr rfl fun _ _ => by simp only [hck, ↓reduceDIte]
              rw [hlhs_eq, hrhs_eq]
              rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
                (fun idx0 _ hnot => by
                  have hge : (C' k.1).len ≤ idx0.val := by
                    by_contra hlt
                    push Not at hlt
                    exact hnot (Finset.mem_image.mpr
                      ⟨(⟨idx0.val, hlt⟩ : Fin (C' k.1).len), Finset.mem_univ _, Fin.ext rfl⟩)
                  have hnotlt : ¬ idx0.val < (C' k.1).len := Nat.not_lt.mpr hge
                  rw [dite_eq_right hnotlt, zero_smul])]
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx0 _ => ?_
          rw [← Finset.sum_smul]
        have hli : LinearIndependent K (chainVec C) := by
          rw [Fintype.linearIndependent_iff]
          intro a ha
          have hπa : ∑ k : Fin r, ∑ j : Fin (C k).len, a ⟨k, j⟩ • π (chainVec C ⟨k, j⟩) = 0 := by
            have h := congrArg π ha
            rw [map_sum, map_zero, Fintype.sum_sigma] at h
            simpa only [map_sum, map_smul] using h
          let extra (idx : Fin (C' k₀).len) : K :=
            ∑ k ∈ (Finset.univ.erase k₀).attach,
              if hck : c k.1 = 0 then 0 else
                if hlt : idx.val < (C' k.1).len then
                  (c k.1 * (c k₀)⁻¹) * a ⟨k.1, toCk k.1 (Finset.mem_erase.mp k.2).1 ⟨idx.val, hlt⟩⟩
                else 0
          let g' : (Σ k : Fin r, Fin (C' k).len) → K := fun p =>
            if hk : p.1 = k₀ then
              (c k₀)⁻¹ * a ⟨k₀, ⟨p.2.val + 1, by
                rw [hlen_k0]; exact Nat.succ_lt_succ (hk ▸ p.2.isLt)⟩⟩ - extra (hk ▸ p.2)
            else
              a ⟨p.1, toCk p.1 hk p.2⟩
          have hg'_zero : ∑ p : Σ k : Fin r, Fin (C' k).len, g' p • chainVec C' p = 0 := by
            rw [Fintype.sum_sigma]
            have hk0_sum : ∑ idx : Fin (C' k₀).len, g' ⟨k₀, idx⟩ • (C' k₀).vec idx =
                (∑ idx : Fin (C' k₀).len, ((c k₀)⁻¹ * a ⟨k₀, ⟨idx.val + 1, by
                  rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩⟩) • (C' k₀).vec idx) -
                ∑ idx : Fin (C' k₀).len, extra idx • (C' k₀).vec idx := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun idx _ => ?_
              dsimp only [g']; rw [dite_eq_left rfl, sub_smul]
            have hrest_sum : ∑ k ∈ Finset.univ.erase k₀, ∑ idx : Fin (C' k).len, g' ⟨k, idx⟩ • (C' k).vec idx =
                ∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
                  a ⟨k.1, toCk k.1 (Finset.mem_erase.mp k.2).1 idx⟩ • (C' k.1).vec idx := by
              rw [← Finset.sum_attach (Finset.univ.erase k₀)
                (fun k => ∑ idx : Fin (C' k).len, g' ⟨k, idx⟩ • (C' k).vec idx)]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun idx _ => ?_
              have hne : k.1 ≠ k₀ := (Finset.mem_erase.mp k.2).1
              dsimp only [g']; rw [dite_eq_right hne]
            have htot : ∑ k : Fin r, ∑ idx : Fin (C' k).len, g' ⟨k, idx⟩ • (C' k).vec idx =
                (∑ idx : Fin (C' k₀).len, ((c k₀)⁻¹ * a ⟨k₀, ⟨idx.val + 1, by
                  rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩⟩) • (C' k₀).vec idx) -
                (∑ idx : Fin (C' k₀).len, extra idx • (C' k₀).vec idx) +
                ∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
                  a ⟨k.1, toCk k.1 (Finset.mem_erase.mp k.2).1 idx⟩ • (C' k.1).vec idx := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk0_sum, hrest_sum]
            change ∑ k : Fin r, ∑ idx : Fin (C' k).len, g' ⟨k, idx⟩ • (C' k).vec idx = 0
            rw [htot]
            have h1 : ∑ idx : Fin (C' k₀).len, ((c k₀)⁻¹ * a ⟨k₀, ⟨idx.val + 1, by
                  rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩⟩) • (C' k₀).vec idx =
                ∑ j : Fin (C k₀).len, a ⟨k₀, j⟩ • π (chainVec C ⟨k₀, j⟩) := by
              have hdrop : ∑ j : Fin (C k₀).len, a ⟨k₀, j⟩ • π (chainVec C ⟨k₀, j⟩) =
                  ∑ j ∈ Finset.univ.erase (⟨0, (C k₀).len_pos⟩ : Fin (C k₀).len),
                    a ⟨k₀, j⟩ • π (chainVec C ⟨k₀, j⟩) := by
                symm
                refine Finset.sum_subset (Finset.erase_subset _ _) fun j _ hj => ?_
                have hjval : j.val = 0 := by
                  by_contra hne
                  exact hj (Finset.mem_erase.mpr ⟨fun h => hne (congrArg Fin.val h), Finset.mem_univ _⟩)
                rw [hπ_k0 j, dite_eq_right (by omega), smul_zero]
              rw [hdrop]
              refine Finset.sum_bij (fun idx _ => ⟨idx.val + 1, by rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩)
                (fun idx _ => Finset.mem_erase.mpr
                  ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                    Finset.mem_univ _⟩)
                (fun idx₁ _ idx₂ _ hEq => by
                  have hv := congrArg Fin.val hEq; dsimp only at hv
                  exact Fin.ext (by omega))
                (fun j hj => by
                  have hjne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                  have hjlt : j.val < (C' k₀).len + 1 := hlen_k0 ▸ j.isLt
                  refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _,
                    Fin.ext (by dsimp only; omega)⟩)
                (fun idx _ => by
                  rw [hπ_k0, dite_eq_left (Nat.succ_pos idx.val), smul_smul, mul_comm]
                  congr 1)
            have h2 : ∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
                  a ⟨k.1, toCk k.1 (Finset.mem_erase.mp k.2).1 idx⟩ • (C' k.1).vec idx =
                (∑ k ∈ Finset.univ.erase k₀, ∑ j : Fin (C k).len, a ⟨k, j⟩ • π (chainVec C ⟨k, j⟩)) +
                (∑ idx : Fin (C' k₀).len, extra idx • (C' k₀).vec idx) := by
              let d_a (k : Fin r) (idx : Fin (C' k).len) : K :=
                if hk : k = k₀ then 0 else a ⟨k, toCk k hk idx⟩
              have ha_eq : ∑ k ∈ Finset.univ.erase k₀, ∑ j : Fin (C k).len,
                    a ⟨k, j⟩ • π (chainVec C ⟨k, j⟩) =
                  π (∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
                    d_a k.1 idx • (C k.1).vec (toCk k.1 (Finset.mem_erase.mp k.2).1 idx)) := by
                rw [map_sum, ← Finset.sum_attach (Finset.univ.erase k₀)
                  (fun k => ∑ j : Fin (C k).len, a ⟨k, j⟩ • π (chainVec C ⟨k, j⟩))]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hkne : k.1 ≠ k₀ := (Finset.mem_erase.mp k.2).1
                rw [map_sum]
                refine Finset.sum_bij (fun j _ => j.cast (hlen_ne k.1 hkne))
                  (fun _ _ => Finset.mem_univ _)
                  (fun i₁ _ i₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
                  (fun idx _ => ⟨toCk k.1 hkne idx, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun j _ => by
                    dsimp only [d_a]
                    rw [dite_eq_right hkne, map_smul]
                    rfl)
              rw [ha_eq, herase_proj d_a]
              have hsub_eq :
                  ∑ idx : Fin (C' k₀).len,
                    (∑ k ∈ (Finset.univ.erase k₀).attach,
                      if hck : c k.1 = 0 then 0 else
                        if hlt : idx.val < (C' k.1).len then
                          (c k.1 * (c k₀)⁻¹) *
                            (if hk : k.1 = k₀ then 0 else a ⟨k.1, toCk k.1 hk ⟨idx.val, hlt⟩⟩)
                        else 0) •
                      (C' k₀).vec idx =
                  ∑ idx : Fin (C' k₀).len, extra idx • (C' k₀).vec idx := by
                refine Finset.sum_congr rfl fun idx _ => congrArg₂ (· • ·) ?_ rfl
                dsimp only [extra]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hkne : k.1 ≠ k₀ := (Finset.mem_erase.mp k.2).1
                by_cases hck : c k.1 = 0
                · simp [hck]
                · by_cases hlt : idx.val < (C' k.1).len
                  · simp [hck, hlt, hkne]
                  · simp [hck, hlt]
              rw [hsub_eq]
              have hd_eq : ∑ k ∈ (Finset.univ.erase k₀).attach,
                    ∑ idx : Fin (C' k.1).len,
                      a ⟨k.1, toCk k.1 (Finset.mem_erase.mp k.2).1 idx⟩ • (C' k.1).vec idx =
                  ∑ k ∈ Finset.univ.erase k₀, ∑ idx : Fin (C' k).len, d_a k idx • (C' k).vec idx := by
                rw [← Finset.sum_attach (Finset.univ.erase k₀)
                  (fun k => ∑ idx : Fin (C' k).len, d_a k idx • (C' k).vec idx)]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun idx _ => ?_
                dsimp only [d_a]; rw [dite_eq_right (Finset.mem_erase.mp k.2).1]
              rw [hd_eq]; abel
            rw [h1, h2]
            have hcancel' : ∀ (x y z : V ⧸ L), (x - y) + (z + y) = x + z := fun _ _ _ => by abel
            rw [hcancel']
            exact (Finset.add_sum_erase Finset.univ
              (fun k => ∑ j : Fin (C k).len, a ⟨k, j⟩ • π (chainVec C ⟨k, j⟩)) (Finset.mem_univ k₀)).trans hπa
          have hne_zero : ∀ (k : Fin r) (hk : k ≠ k₀) (j : Fin (C k).len), a ⟨k, j⟩ = 0 := by
            intro k hk j
            have h0 := (Fintype.linearIndependent_iff.mp hli') g' hg'_zero
              ⟨k, j.cast (hlen_ne k hk)⟩
            dsimp only [g'] at h0
            rw [dite_eq_right hk] at h0
            have hfin : toCk k hk (j.cast (hlen_ne k hk)) = j := Fin.ext rfl
            simpa [hfin] using h0
          have hextra_zero : ∀ idx : Fin (C' k₀).len, extra idx = 0 := fun idx => by
            dsimp only [extra]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hkne : k.1 ≠ k₀ := (Finset.mem_erase.mp k.2).1
            by_cases hck : c k.1 = 0
            · simp [hck]
            · by_cases hlt : idx.val < (C' k.1).len
              · simp only [hck, ↓reduceDIte, hlt]
                rw [hne_zero k.1 hkne (toCk k.1 hkne ⟨idx.val, hlt⟩), mul_zero]
              · simp [hck, hlt]
          have hk0_pos_zero : ∀ j : Fin (C k₀).len, 0 < j.val → a ⟨k₀, j⟩ = 0 := by
            intro j hjpos
            have hjlt : j.val < (C' k₀).len + 1 := hlen_k0 ▸ j.isLt
            let idx : Fin (C' k₀).len := ⟨j.val - 1, by omega⟩
            have h0 := (Fintype.linearIndependent_iff.mp hli') g' hg'_zero ⟨k₀, idx⟩
            dsimp only [g'] at h0
            rw [dite_eq_left rfl, hextra_zero idx, sub_zero] at h0
            have hmul0 : (c k₀)⁻¹ * a ⟨k₀, j⟩ = 0 := by
              have hfin : (⟨idx.val + 1, by rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩ : Fin (C k₀).len) = j :=
                Fin.ext (by change idx.val + 1 = j.val; dsimp only [idx]; omega)
              simpa [idx, hfin] using h0
            exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hck₀)
          have hk0_0 : a ⟨k₀, ⟨0, (C k₀).len_pos⟩⟩ = 0 := by
            rw [Fintype.sum_sigma] at ha
            rw [Finset.sum_eq_single k₀
              (fun k _ hk => Finset.sum_eq_zero fun j _ => by rw [hne_zero k hk j, zero_smul])
              (fun hnot => absurd (Finset.mem_univ k₀) hnot),
              Finset.sum_eq_single ⟨0, (C k₀).len_pos⟩
                (fun j _ hj => by
                  have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
                  rw [hk0_pos_zero j hpos, zero_smul])
                (fun hnot => absurd (Finset.mem_univ _) hnot)] at ha
            have hv0_eq : chainVec C ⟨k₀, ⟨0, (C k₀).len_pos⟩⟩ = v₀ := by
              change (C k₀).vec ⟨0, (C k₀).len_pos⟩ = v₀
              rw [hC0_vec ⟨0, (C k₀).len_pos⟩]
              dsimp only [C_ext]
              have hnot : ¬ 0 < ((⟨0, (C k₀).len_pos⟩ : Fin (C k₀).len).cast hlen_k0).val :=
                Nat.lt_irrefl 0
              rw [dite_eq_right hnot]
            rw [hv0_eq] at ha
            exact (smul_eq_zero.mp ha).resolve_right hv₀0
          intro ⟨k, j⟩
          by_cases hk : k = k₀
          · subst hk
            by_cases hj0 : j.val = 0
            · have hfin : j = ⟨0, (C k).len_pos⟩ := Fin.ext hj0
              rw [hfin]; exact hk0_0
            · exact hk0_pos_zero j (Nat.pos_of_ne_zero hj0)
          · exact hne_zero k hk j
        have htop : (⨆ k : Fin r, Submodule.span K (Set.range (C k).vec)) = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hπx : π x ∈ ⨆ k : Fin r, Submodule.span K (Set.range (C' k).vec) :=
            htop' ▸ Submodule.mem_top
          rw [Submodule.mem_iSup_iff_exists_finsupp] at hπx
          obtain ⟨f, hf1, hf2⟩ := hπx
          have hcoeff : ∀ k : Fin r, ∃ b : Fin (C' k).len → K,
              f k = ∑ j : Fin (C' k).len, b j • (C' k).vec j := fun k => by
            have hfk : f k ∈ Submodule.span K (Set.range (C' k).vec) := hf1 k
            rw [Submodule.mem_span_range_iff_exists_fun] at hfk
            exact ⟨Classical.choose hfk, (Classical.choose_spec hfk).symm⟩
          choose b hb using hcoeff
          let extra_x (idx : Fin (C' k₀).len) : K :=
            ∑ k ∈ (Finset.univ.erase k₀).attach,
              if hck : c k.1 = 0 then 0 else
                if hlt : idx.val < (C' k.1).len then
                  (c k.1 * (c k₀)⁻¹) * b k.1 ⟨idx.val, hlt⟩
                else 0
          let y : V :=
            (∑ idx : Fin (C' k₀).len, (c k₀ * (b k₀ idx + extra_x idx)) •
              (C k₀).vec ⟨idx.val + 1, by rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩) +
            ∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
              b k.1 idx • (C k.1).vec (toCk k.1 (Finset.mem_erase.mp k.2).1 idx)
          have hy_mem : y ∈ ⨆ k : Fin r, Submodule.span K (Set.range (C k).vec) := by
            refine Submodule.add_mem _ ?_ ?_
            · refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
              exact le_iSup (fun k => Submodule.span K (Set.range (C k).vec)) k₀
                (Submodule.subset_span ⟨_, rfl⟩)
            · refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun idx _ =>
                Submodule.smul_mem _ _ ?_
              exact le_iSup (fun k => Submodule.span K (Set.range (C k).vec)) k.1
                (Submodule.subset_span ⟨_, rfl⟩)
          have hπy : π y = π x := by
            rw [← hf2, Finsupp.sum, map_add]
            have hy1 : π (∑ idx : Fin (C' k₀).len, (c k₀ * (b k₀ idx + extra_x idx)) •
                (C k₀).vec ⟨idx.val + 1, by rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩) =
                (∑ idx : Fin (C' k₀).len, b k₀ idx • (C' k₀).vec idx) +
                ∑ idx : Fin (C' k₀).len, extra_x idx • (C' k₀).vec idx := by
              rw [map_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [map_smul]
              have hpe : π (chainVec C ⟨k₀, ⟨idx.val + 1, by rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩⟩) =
                  (c k₀)⁻¹ • (C' k₀).vec idx := by
                rw [hπ_k0, dite_eq_left (Nat.succ_pos idx.val)]
                congr 1
              change (c k₀ * (b k₀ idx + extra_x idx)) •
                π (chainVec C ⟨k₀, ⟨idx.val + 1, by rw [hlen_k0]; exact Nat.succ_lt_succ idx.isLt⟩⟩) = _
              rw [hpe, smul_smul]
              field_simp [hck₀]
              rw [add_smul]
            have hy2 : π (∑ k ∈ (Finset.univ.erase k₀).attach, ∑ idx : Fin (C' k.1).len,
                b k.1 idx • (C k.1).vec (toCk k.1 (Finset.mem_erase.mp k.2).1 idx)) =
                (∑ k ∈ Finset.univ.erase k₀, ∑ idx : Fin (C' k).len, b k idx • (C' k).vec idx) -
                ∑ idx : Fin (C' k₀).len, extra_x idx • (C' k₀).vec idx := by
              rw [herase_proj b]
            rw [hy1, hy2]
            have hb_sum : (∑ idx : Fin (C' k₀).len, b k₀ idx • (C' k₀).vec idx) +
                ∑ k ∈ Finset.univ.erase k₀, ∑ idx : Fin (C' k).len, b k idx • (C' k).vec idx =
                ∑ k ∈ f.support, f k := by
              have h1 : (∑ idx : Fin (C' k₀).len, b k₀ idx • (C' k₀).vec idx) = f k₀ := (hb k₀).symm
              have h2 : ∑ k ∈ f.support, f k = ∑ k : Fin r, f k :=
                Finset.sum_subset (Finset.subset_univ f.support)
                  (fun k _ hk => Finsupp.notMem_support_iff.mp hk)
              rw [h1, h2, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)]
              congr 1
              refine Finset.sum_congr rfl fun k _ => (hb k).symm
            have hcancel : ∀ (a b c : V ⧸ L), (a + b) + (c - b) = a + c :=
              fun a b c => by abel
            rw [hcancel]
            exact hb_sum
          have hxy_ker : x - y ∈ L := by
            have h0 : L.mkQ (x - y) = 0 := by
              change π (x - y) = 0; rw [map_sub, hπy, sub_self]
            exact (Submodule.Quotient.mk_eq_zero L).mp h0
          rw [Submodule.mem_span_singleton] at hxy_ker
          obtain ⟨t, ht⟩ := hxy_ker
          have hx_eq : x = y + t • (C k₀).vec ⟨0, (C k₀).len_pos⟩ := by
            have h0 : (C k₀).vec ⟨0, (C k₀).len_pos⟩ = v₀ := by
              have h1 := hC0_vec ⟨0, (C k₀).len_pos⟩
              have h2 : (C_ext k₀ hck₀).vec ((⟨0, (C k₀).len_pos⟩ : Fin (C k₀).len).cast hlen_k0) = v₀ := by
                dsimp only [C_ext]; rw [dite_eq_right (by exact Nat.lt_irrefl 0)]
              exact h1.trans h2
            rw [h0, ht, add_sub_cancel]
          rw [hx_eq]
          exact Submodule.add_mem _ hy_mem (Submodule.smul_mem _ t
            (le_iSup (fun k => Submodule.span K (Set.range (C k).vec)) k₀
              (Submodule.subset_span ⟨_, rfl⟩)))
        exact ⟨r, C, hli, htop⟩
      · -- All `c k = 0`: `v₀` forms its own length-1 chain `C 0`, and each `C0 k`
        -- forms a lifted chain `C (k.succ)` of length `(C' k).len`!
        have hc0 : ∀ k : Fin r, c k = 0 := fun k => by
          by_contra hne
          exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        let C_v0 : NilpotentChain N :=
          { len := 1
            len_pos := Nat.zero_lt_one
            vec := fun _ => v₀
            zero_head := hNv₀
            step := fun j hj => by omega }
        let C0 (k : Fin r) : NilpotentChain N :=
          mkChain k (w k) (by rw [hNw_0 k, hc0 k, zero_smul]) (fun i hi => hNw_step k i hi)
        let C : Fin (r + 1) → NilpotentChain N := Fin.cons C_v0 C0
        have hC_v0 : ∀ j : Fin (C 0).len, chainVec C ⟨0, j⟩ = v₀ := fun j => by
          change C_v0.vec j = v₀; rfl
        have hπ_succ : ∀ (k : Fin r) (j : Fin (C k.succ).len),
            π (chainVec C ⟨k.succ, j⟩) = (C' k).vec ⟨j.val, j.isLt⟩ := fun k j => by
          change π (w k j) = _
          exact hπw k j
        have hli : LinearIndependent K (chainVec C) := by
          rw [Fintype.linearIndependent_iff]
          intro a ha
          have hπa : ∑ p : Σ k : Fin r, Fin (C' k).len,
              a ⟨p.1.succ, ⟨p.2.val, p.2.isLt⟩⟩ • chainVec C' p = 0 := by
            rw [Fintype.sum_sigma]
            have h := congrArg π ha
            rw [map_sum, map_zero, Fintype.sum_sigma, Fin.sum_univ_succ] at h
            rw [← h]
            have h0 : ∑ j : Fin (C 0).len, π (a ⟨0, j⟩ • chainVec C ⟨0, j⟩) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                rw [map_smul, hC_v0 j]
                have hv0 : π v₀ = 0 :=
                  (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)
                rw [hv0, smul_zero]
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hlen_s : (C k.succ).len = (C' k).len := rfl
            refine Finset.sum_bij (fun idx _ => idx.cast hlen_s)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ hEq => Fin.ext (congrArg Fin.val hEq))
              (fun idx _ => ⟨idx.cast hlen_s.symm, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun idx _ => by rw [map_smul, hπ_succ]; rfl)
          have hsucc0 : ∀ p : (Σ k : Fin r, Fin (C k.succ).len), a ⟨p.1.succ, p.2⟩ = 0 := by
            intro ⟨k, j⟩
            exact (Fintype.linearIndependent_iff.mp hli')
              (fun p => a ⟨p.1.succ, ⟨p.2.val, p.2.isLt⟩⟩) hπa ⟨k, ⟨j.val, j.isLt⟩⟩
          rw [Fintype.sum_sigma, Fin.sum_univ_succ] at ha
          have hrest0 : ∑ k : Fin r, ∑ j : Fin (C k.succ).len,
              a ⟨k.succ, j⟩ • chainVec C ⟨k.succ, j⟩ = 0 :=
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => by
              rw [hsucc0 ⟨k, j⟩, zero_smul]
          have hlen0 : (C 0).len = 1 := rfl
          let j0 : Fin (C 0).len := ⟨0, by rw [hlen0]; exact Nat.zero_lt_one⟩
          have h0 : ∑ j : Fin (C 0).len, a ⟨0, j⟩ • chainVec C ⟨0, j⟩ =
              a ⟨0, j0⟩ • v₀ := by
            rw [Finset.sum_eq_single j0
              (fun j _ hj => absurd (Fin.ext (by
                have := j.isLt; change j.val < 1 at this; dsimp only [j0]; omega)) hj)
              (fun hnot => absurd (Finset.mem_univ _) hnot), hC_v0]
          rw [hrest0, add_zero, h0] at ha
          have h00 : a ⟨0, j0⟩ = 0 :=
            (smul_eq_zero.mp ha).resolve_right hv₀0
          intro ⟨k, j⟩
          revert j
          refine Fin.cases (fun j => ?_) (fun k' j => hsucc0 ⟨k', j⟩) k
          have hj0 : j = j0 := Fin.ext (by have := j.isLt; change j.val < 1 at this; dsimp only [j0]; omega)
          rw [hj0]; exact h00
        have htop : (⨆ k : Fin (r + 1), Submodule.span K (Set.range (C k).vec)) = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hπx : π x ∈ ⨆ k : Fin r, Submodule.span K (Set.range (C' k).vec) :=
            htop' ▸ Submodule.mem_top
          rw [Submodule.mem_iSup_iff_exists_finsupp] at hπx
          obtain ⟨f, hf1, hf2⟩ := hπx
          have hcoeff : ∀ k : Fin r, ∃ b : Fin (C' k).len → K,
              f k = ∑ j : Fin (C' k).len, b j • (C' k).vec j := fun k => by
            have hfk : f k ∈ Submodule.span K (Set.range (C' k).vec) := hf1 k
            rw [Submodule.mem_span_range_iff_exists_fun] at hfk
            exact ⟨Classical.choose hfk, (Classical.choose_spec hfk).symm⟩
          choose b hb using hcoeff
          have hlen_succ : ∀ k : Fin r, (C k.succ).len = (C' k).len := fun _ => rfl
          let y : V := ∑ k : Fin r, ∑ idx : Fin (C k.succ).len,
            b k (idx.cast (hlen_succ k)) • (C k.succ).vec idx
          have hy_mem : y ∈ ⨆ k : Fin (r + 1), Submodule.span K (Set.range (C k).vec) :=
            Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun idx _ =>
              Submodule.smul_mem _ _
                ((le_iSup (fun k : Fin (r + 1) => Submodule.span K (Set.range (C k).vec)) k.succ)
                  (Submodule.subset_span ⟨idx, rfl⟩))
          have hπy : π y = π x := by
            rw [← hf2, Finsupp.sum]
            rw [Finset.sum_subset (Finset.subset_univ f.support)
              (fun k _ hk => Finsupp.notMem_support_iff.mp hk)]
            change π (∑ k : Fin r, ∑ idx : Fin (C k.succ).len,
              b k (idx.cast (hlen_succ k)) • (C k.succ).vec idx) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hb k, map_sum]
            refine Finset.sum_bij (fun idx _ => idx.cast (hlen_succ k))
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ hEq => Fin.ext (congrArg Fin.val hEq))
              (fun idx _ => ⟨idx.cast (hlen_succ k).symm, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun idx _ => by
                rw [map_smul]
                exact congrArg (b k (idx.cast (hlen_succ k)) • ·) (hπ_succ k idx))
          have hxy_ker : x - y ∈ L := by
            have h0 : L.mkQ (x - y) = 0 := by
              change π (x - y) = 0; rw [map_sub, hπy, sub_self]
            exact (Submodule.Quotient.mk_eq_zero L).mp h0
          rw [Submodule.mem_span_singleton] at hxy_ker
          obtain ⟨t, ht⟩ := hxy_ker
          have hx_eq : x = y + t • v₀ := by rw [ht, add_sub_cancel]
          rw [hx_eq]
          exact Submodule.add_mem _ hy_mem (Submodule.smul_mem _ t
            ((le_iSup (fun k : Fin (r + 1) => Submodule.span K (Set.range (C k).vec)) 0)
              (Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩)))
        exact ⟨r + 1, C, hli, htop⟩

/-- Any matrix `J = μ • (1 + N)` with `N` nilpotent and `μ ≠ 0` over a non-archimedean
normed field `K` of residue characteristic `p` has exact two-sided entry-norm bounds
`c₁ * ‖μ‖ ^ k ≤ sup_{i, j} ‖(J ^ k) i j‖ ≤ c₂ * ‖μ‖ ^ k` for all `k : ℕ`
(`main.tex` lines 4056–4062). -/
theorem exists_jordan_block_bounds {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p n : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1) (hn : 0 < n)
    (J N : Matrix (Fin n) (Fin n) K) (hN_nil : IsNilpotent N)
    {μ : K} (hμ : μ ≠ 0) (hJ : J = μ • (1 + N)) :
    have hne : (Finset.univ.product Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ,
      c₁ * ‖μ‖ ^ k ≤
        (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖(J ^ k) ij.1 ij.2‖) ∧
      (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖(J ^ k) ij.1 ij.2‖) ≤
        c₂ * ‖μ‖ ^ k := by
  intro hne
  have hne1 : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let Nlin : Module.End K (Fin n → K) := Matrix.toLin' N
  have hNlin_pow : ∀ m : ℕ, Nlin ^ m = Matrix.toLin' (N ^ m) := fun m => by
    induction m with
    | zero => ext v i; simp [Nlin]
    | succ m ih => rw [pow_succ, pow_succ, ih, Matrix.toLin'_mul]; rfl
  have hNlin_nil : IsNilpotent Nlin := by
    obtain ⟨d, hd⟩ := hN_nil
    exact ⟨d, by rw [hNlin_pow d, hd]; ext v i; simp⟩
  obtain ⟨r, C, hli, htop⟩ := exists_nilpotent_jordan_chains n (finrank_fin_fun K) Nlin hNlin_nil
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have hbot : (⊥ : Submodule K (Fin n → K)) = ⊤ := by simpa [iSup] using htop
    have hdim0 : finrank K (Fin n → K) = 0 := by rw [← finrank_top, ← hbot, finrank_bot]
    rw [Module.finrank_fin_fun] at hdim0
    omega
  have hcard : Fintype.card (Σ k : Fin r, Fin (C k).len) = n := by
    have hspan : Submodule.span K (Set.range (chainVec C)) = ⊤ := by
      have h1 : (⨆ k : Fin r, Submodule.span K (Set.range (C k).vec)) ≤
          Submodule.span K (Set.range (chainVec C)) := by
        refine iSup_le fun k => Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨⟨k, j⟩, rfl⟩
      have h2 : Submodule.span K (Set.range (chainVec C)) ≤
          ⨆ k : Fin r, Submodule.span K (Set.range (C k).vec) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨k, j⟩, rfl⟩
        exact le_iSup (fun k => Submodule.span K (Set.range (C k).vec)) k
          (Submodule.subset_span ⟨j, rfl⟩)
      exact (le_antisymm h2 h1).trans htop
    let B : Module.Basis (Σ k : Fin r, Fin (C k).len) K (Fin n → K) :=
      Module.Basis.mk (v := chainVec C) hli (le_of_eq hspan.symm)
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : (Σ k : Fin r, Fin (C k).len) ≃ Fin n :=
    Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin n).symm)
  have hP_li : LinearIndependent K (fun i : Fin n => chainVec C (e.symm i)) :=
    hli.comp e.symm e.symm.injective
  have hP_top : Submodule.span K (Set.range (fun i : Fin n => chainVec C (e.symm i))) = ⊤ := by
    have hrng : Set.range (fun i : Fin n => chainVec C (e.symm i)) = Set.range (chainVec C) := by
      ext v; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨p, hp⟩ => ⟨e p, by simpa using hp⟩⟩
    rw [hrng]
    have h1 : (⨆ k : Fin r, Submodule.span K (Set.range (C k).vec)) ≤
        Submodule.span K (Set.range (chainVec C)) := by
      refine iSup_le fun k => Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨k, j⟩, rfl⟩
    have h2 : Submodule.span K (Set.range (chainVec C)) ≤
        ⨆ k : Fin r, Submodule.span K (Set.range (C k).vec) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨k, j⟩, rfl⟩
      exact le_iSup (fun k => Submodule.span K (Set.range (C k).vec)) k
        (Submodule.subset_span ⟨j, rfl⟩)
    exact (le_antisymm h2 h1).trans htop
  let B : Module.Basis (Fin n) K (Fin n → K) :=
    Module.Basis.mk (v := fun i => chainVec C (e.symm i)) hP_li (by rw [hP_top])
  let Nblk (k : Fin r) : Matrix (Fin (C k).len) (Fin (C k).len) K := jordanShift K (C k).len
  let Jblk (k : Fin r) : Matrix (Fin (C k).len) (Fin (C k).len) K := μ • (1 + Nblk k)
  -- Change-of-basis matrix `P` (columns = `B j`) and its inverse `Q = P⁻¹`.
  let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (chainVec C (e.symm j)) i
  have hP_mulVec : ∀ v : Fin n → K, P.mulVec (B.equivFun v) = v := fun v => by
    have hv : (∑ j : Fin n, (B.repr v j) • B j) = v := B.sum_repr v
    ext i
    have hvi : (∑ j : Fin n, (B.equivFun v j) • chainVec C (e.symm j)) i = v i := by
      have h1 : (∑ j : Fin n, (B.equivFun v j) • B j) = v := hv
      simpa [B, Module.Basis.mk_apply] using congrFun h1 i
    rw [Matrix.mulVec, dotProduct, ← hvi]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hP_inj : Function.Injective (Matrix.toLin' P) := fun u v huv => by
    have h1 : P.mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr huv
    have h2 := hP_mulVec (B.equivFun.symm (u - v))
    rw [B.equivFun.apply_symm_apply, h1] at h2
    exact sub_eq_zero.mp (B.equivFun.symm.injective (h2.symm.trans (map_zero B.equivFun.symm).symm))
  have hP_bij : Function.Bijective (Matrix.toLin' P) :=
    ⟨hP_inj, LinearMap.injective_iff_surjective.mp hP_inj⟩
  let pe := LinearEquiv.ofBijective (Matrix.toLin' P) hP_bij
  let Q : Matrix (Fin n) (Fin n) K := Matrix.toLin'.symm pe.symm.toLinearMap
  have hQP : Q * P = 1 := by
    apply LinearEquiv.injective Matrix.toLin'
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    have hQ_lin : Matrix.toLin' Q = pe.symm.toLinearMap := Matrix.toLin'.apply_symm_apply _
    rw [hQ_lin]
    apply LinearMap.ext; intro v; exact pe.symm_apply_apply v
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  -- Define `Nb := Q * N * P` (the matrix of `N` in the Jordan basis `B`)!
  let Nb : Matrix (Fin n) (Fin n) K := Q * N * P
  have hPNbQ : P * Nb * Q = N := by
    dsimp only [Nb]
    calc P * (Q * N * P) * Q = (P * Q) * N * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [hPQ, one_mul, mul_one]
  have hQNP_pow : ∀ m : ℕ, Q * N ^ m * P = Nb ^ m := fun m => by
    induction m with
    | zero => simp [hQP]
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc Q * (N ^ m * N) * P
          = Q * (N ^ m * ((P * Q) * N)) * P := by rw [hPQ, one_mul]
        _ = (Q * N ^ m * P) * (Q * N * P) := by simp only [Matrix.mul_assoc]
  -- Characterize `Nb` explicitly: `Nb i j = 1` iff `(e.symm i).1 = (e.symm j).1 ∧ (e.symm j).2 = (e.symm i).2 + 1`.
  let Nb0 : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
      if (e.symm i).1 = (e.symm j).1 ∧ (e.symm j).2.val = (e.symm i).2.val + 1 then 1 else 0
  have hsigma_eq : ∀ {a b : Fin r} (hab : a = b) (x : Fin (C a).len) (y : Fin (C b).len),
      x.val = y.val → (⟨a, x⟩ : Σ k : Fin r, Fin (C k).len) = ⟨b, y⟩ := fun hab x y hxy => by
    subst hab; exact Sigma.ext rfl (heq_of_eq (Fin.ext hxy))
  have hNb_eq' : Nb = Nb0 := by
    have hNvec : ∀ (k : Fin r) (idx : Fin (C k).len),
        Nlin (chainVec C ⟨k, idx⟩) =
        if h0 : 0 < idx.val then chainVec C ⟨k, ⟨idx.val - 1, by omega⟩⟩ else 0 := by
      intro k idx
      by_cases h0 : 0 < idx.val
      · rw [dite_eq_left h0]
        have hidx : idx = ⟨(idx.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h1 : Nlin (chainVec C ⟨k, idx⟩) = Nlin (chainVec C ⟨k, ⟨(idx.val - 1) + 1, by omega⟩⟩) :=
          congrArg (fun x => Nlin (chainVec C ⟨k, x⟩)) hidx
        rw [h1]
        exact (C k).step (idx.val - 1) (by omega)
      · rw [dite_eq_right h0]
        have hidx : idx = ⟨0, (C k).len_pos⟩ := Fin.ext (by dsimp only; omega)
        have h1 : Nlin (chainVec C ⟨k, idx⟩) = Nlin (chainVec C ⟨k, ⟨0, (C k).len_pos⟩⟩) :=
          congrArg (fun x => Nlin (chainVec C ⟨k, x⟩)) hidx
        rw [h1]
        exact (C k).zero_head
    have hPNb0 : P * Nb0 = N * P := by
      ext i j
      have hRHS : (N * P) i j = (Nlin (chainVec C (e.symm j))) i := by
        simp [Matrix.mul_apply, P, Nlin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      have hLHS : (P * Nb0) i j = (∑ l : Fin n, Nb0 l j • chainVec C (e.symm l)) i := by
        simp [Matrix.mul_apply, P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hLHS, hRHS]
      let k_j := (e.symm j).1
      let idx_j := (e.symm j).2
      by_cases h0 : 0 < idx_j.val
      · have hlt_j : idx_j.val - 1 < (C k_j).len := Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx_j.isLt
        let l₀ : Fin n := e ⟨k_j, ⟨idx_j.val - 1, hlt_j⟩⟩
        have hl₀_symm : e.symm l₀ = ⟨k_j, ⟨idx_j.val - 1, hlt_j⟩⟩ := e.symm_apply_apply _
        have hNb0_eq : ∀ l : Fin n, Nb0 l j = if l = l₀ then 1 else 0 := fun l => by
          dsimp only [Nb0, Matrix.of_apply]
          by_cases hl : l = l₀
          · subst hl
            have hl1 : (e.symm l₀).1 = (e.symm j).1 := (congrArg Sigma.fst hl₀_symm).trans rfl
            have hl2 : (e.symm l₀).2.val = idx_j.val - 1 := congrArg (fun p => p.2.val) hl₀_symm
            have hcond : (e.symm l₀).1 = (e.symm j).1 ∧ (e.symm j).2.val = (e.symm l₀).2.val + 1 :=
              ⟨hl1, by change idx_j.val = (e.symm l₀).2.val + 1; omega⟩
            rw [ite_eq_left hcond, ite_eq_left rfl]
          · have hne_symm : e.symm l ≠ ⟨k_j, ⟨idx_j.val - 1, hlt_j⟩⟩ := fun h =>
              hl (e.symm.injective (h.trans hl₀_symm.symm))
            have hnot : ¬ ((e.symm l).1 = (e.symm j).1 ∧ (e.symm j).2.val = (e.symm l).2.val + 1) := by
              rintro ⟨h1, h2⟩
              apply hne_symm
              have hk : (e.symm l).1 = k_j := h1
              have h2' : (e.symm l).2.val = idx_j.val - 1 := by
                change idx_j.val = (e.symm l).2.val + 1 at h2; omega
              exact hsigma_eq hk (e.symm l).2 ⟨idx_j.val - 1, hlt_j⟩ h2'
            rw [ite_eq_right hnot, ite_eq_right hl]
        rw [Finset.sum_eq_single l₀
          (fun l _ hne => by rw [hNb0_eq l, ite_eq_right hne, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), hNb0_eq l₀, ite_eq_left rfl, one_smul]
        rw [hNvec k_j idx_j, dite_eq_left h0]
        exact congrFun (congrArg (chainVec C) hl₀_symm) i
      · have hNb0_0 : ∀ l : Fin n, Nb0 l j = 0 := fun l => by
          dsimp only [Nb0, Matrix.of_apply]
          have hnot : ¬ ((e.symm l).1 = (e.symm j).1 ∧ (e.symm j).2.val = (e.symm l).2.val + 1) := by
            rintro ⟨_, h2⟩; change idx_j.val = (e.symm l).2.val + 1 at h2; omega
          simp [hnot]
        rw [Finset.sum_eq_zero (fun l _ => by rw [hNb0_0 l, zero_smul]), hNvec k_j idx_j, dite_eq_right h0]
    have hQ_eq : Q * (N * P) = Nb0 := by rw [← hPNb0, ← Matrix.mul_assoc, hQP, one_mul]
    simpa [Nb, Matrix.mul_assoc, Nb0] using hQ_eq
  let finCast (k₁ k₂ : Fin r) (h : k₁ = k₂) (j : Fin (C k₁).len) : Fin (C k₂).len :=
    j.cast (congrArg (fun k => (C k).len) h)
  have hfinCast_val : ∀ (k₁ k₂ : Fin r) (h : k₁ = k₂) (j : Fin (C k₁).len),
      (finCast k₁ k₂ h j).val = j.val := fun _ _ _ _ => rfl
  -- Compute `Nb ^ m` explicitly: block diagonal with blocks `Nblk k`!
  have hNb_pow : ∀ m : ℕ, ∀ i j : Fin n,
      (Nb ^ m) i j = if h : (e.symm i).1 = (e.symm j).1 then
        ((Nblk (e.symm j).1) ^ m) (finCast _ _ h (e.symm i).2) (e.symm j).2 else 0 := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp only [pow_zero]
      by_cases h1 : (e.symm i).1 = (e.symm j).1
      · rw [dite_eq_left h1]
        by_cases h2 : i = j
        · subst h2
          simp only [Matrix.one_apply_eq]
          have hfc : finCast (e.symm i).1 (e.symm i).1 h1 (e.symm i).2 = (e.symm i).2 := Fin.ext rfl
          rw [hfc, Matrix.one_apply_eq]
        · simp only [Matrix.one_apply_ne h2]
          have hne2 : finCast (e.symm i).1 (e.symm j).1 h1 (e.symm i).2 ≠ (e.symm j).2 := by
            intro heq
            apply h2
            apply e.symm.injective
            have hv : (e.symm i).2.val = (e.symm j).2.val := congrArg Fin.val heq
            exact hsigma_eq h1 (e.symm i).2 (e.symm j).2 hv
          rw [Matrix.one_apply_ne hne2]
      · rw [dite_eq_right h1]
        have hne2 : i ≠ j := fun heq => h1 (by rw [heq])
        rw [Matrix.one_apply_ne hne2]
    | succ m ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      by_cases h1 : (e.symm i).1 = (e.symm j).1
      · rw [dite_eq_left h1, pow_succ', Matrix.mul_apply]
        let k := (e.symm j).1
        by_cases hnext : (e.symm i).2.val + 1 < (C k).len
        · let u₀ : Fin n := e ⟨k, ⟨(e.symm i).2.val + 1, hnext⟩⟩
          have hu₀_symm : e.symm u₀ = ⟨k, ⟨(e.symm i).2.val + 1, hnext⟩⟩ := e.symm_apply_apply _
          have hu₀_fst : (e.symm u₀).1 = k := by rw [hu₀_symm]
          have hu₀_snd : (e.symm u₀).2.val = (e.symm i).2.val + 1 := by rw [hu₀_symm]
          rw [Finset.sum_eq_single u₀
            (fun u _ hne => by
              by_cases hstep : (e.symm u).2.val = (e.symm i).2.val + 1
              · by_cases hk : k = (e.symm u).1
                · have hu_eq : u = u₀ := by
                    apply e.symm.injective
                    rw [hu₀_symm]
                    have hEq := hsigma_eq hk.symm (e.symm u).2 ⟨(e.symm i).2.val + 1, hnext⟩ hstep
                    simpa [Sigma.eta] using hEq
                  exact absurd hu_eq hne
                · have hNb0 : Nb i u = 0 := by
                    rw [hNb_eq']; dsimp only [Nb0, Matrix.of_apply]
                    have hnot : ¬ ((e.symm i).1 = (e.symm u).1 ∧ (e.symm u).2.val = (e.symm i).2.val + 1) :=
                      fun ⟨h, _⟩ => hk (h1.symm.trans h)
                    simp [hnot]
                  rw [hNb0, zero_mul]
              · have hNb0 : Nb i u = 0 := by
                  rw [hNb_eq']; dsimp only [Nb0, Matrix.of_apply]
                  have hnot : ¬ ((e.symm i).1 = (e.symm u).1 ∧ (e.symm u).2.val = (e.symm i).2.val + 1) :=
                    fun ⟨_, h⟩ => hstep h
                  simp [hnot]
                rw [hNb0, zero_mul])
            (fun hnot => absurd (Finset.mem_univ u₀) hnot)]
          · have hNb_u0 : Nb i u₀ = 1 := by
              rw [hNb_eq']; dsimp only [Nb0, Matrix.of_apply]
              have hcond : (e.symm i).1 = (e.symm u₀).1 ∧ (e.symm u₀).2.val = (e.symm i).2.val + 1 :=
                ⟨h1.trans hu₀_fst.symm, hu₀_snd⟩
              rw [ite_eq_left hcond]
            have hih_u0 : (Nb ^ m) u₀ j = ((Nblk k) ^ m) ⟨(e.symm i).2.val + 1, hnext⟩ (e.symm j).2 := by
              rw [ih u₀ j, dite_eq_left hu₀_fst]
              have hfc : finCast (e.symm u₀).1 k hu₀_fst (e.symm u₀).2 =
                  ⟨(e.symm i).2.val + 1, hnext⟩ := by
                apply Fin.ext
                change (e.symm u₀).2.val = (e.symm i).2.val + 1
                exact hu₀_snd
              rw [hfc]
            have hNblk_val : Nblk (e.symm j).1 (finCast (e.symm i).1 (e.symm j).1 h1 (e.symm i).2)
                ⟨(e.symm i).2.val + 1, hnext⟩ = 1 := by
              have hfc1 : finCast (e.symm i).1 (e.symm j).1 h1 (e.symm i).2 =
                  ⟨(e.symm i).2.val, Nat.lt_of_succ_lt hnext⟩ := Fin.ext rfl
              rw [hfc1]
              simp only [Nblk, jordanShift, Matrix.of_apply, ↓reduceIte]
            have hterm_u0 : Nb i u₀ * (Nb ^ m) u₀ j =
                ((Nblk k) ^ m) ⟨(e.symm i).2.val + 1, hnext⟩ (e.symm j).2 := by
              rw [hNb_u0, hih_u0, one_mul]
            have hNblk_step : Nblk k (finCast (e.symm i).1 k h1 (e.symm i).2)
                ⟨(e.symm i).2.val + 1, hnext⟩ = 1 := hNblk_val
            calc Nb i u₀ * (Nb ^ m) u₀ j
                = ((Nblk k) ^ m) ⟨(e.symm i).2.val + 1, hnext⟩ (e.symm j).2 := hterm_u0
              _ = ((Nblk k) ^ m) ⟨(e.symm i).2.val + 1, hnext⟩ (e.symm j).2 *
                    Nblk (e.symm j).1 (finCast (e.symm i).1 (e.symm j).1 h1 (e.symm i).2)
                      ⟨(e.symm i).2.val + 1, hnext⟩ := by
                  rw [hNblk_val, mul_one]
              _ = ∑ u : Fin (C (e.symm j).1).len,
                    Nblk (e.symm j).1 (finCast (e.symm i).1 (e.symm j).1 h1 (e.symm i).2) u *
                      ((Nblk (e.symm j).1) ^ m) u (e.symm j).2 := by
                  symm
                  rw [Finset.sum_eq_single (⟨(e.symm i).2.val + 1, hnext⟩ : Fin (C (e.symm j).1).len)
                    (fun u _ hne => by
                      have hne' : u.val ≠ (e.symm i).2.val + 1 := fun h => hne (Fin.ext h)
                      have h0 : Nblk (e.symm j).1 (finCast (e.symm i).1 (e.symm j).1 h1 (e.symm i).2) u = 0 := by
                        dsimp only [Nblk, jordanShift, Matrix.of_apply]
                        exact ite_eq_right hne'
                      rw [h0, zero_mul])
                    (fun hnot => absurd (Finset.mem_univ _) hnot), mul_comm]
        · have hzero : ∑ u : Fin n, Nb i u * (Nb ^ m) u j = 0 := by
            refine Finset.sum_eq_zero fun u _ => ?_
            by_cases h2 : (e.symm i).1 = (e.symm u).1
            · have hne_val : (e.symm u).2.val ≠ (e.symm i).2.val + 1 := by
                have huk : (e.symm u).1 = k := by
                  change (e.symm u).1 = (e.symm j).1
                  exact h2.symm.trans h1
                have hlt : (e.symm u).2.val < (C k).len :=
                  (finCast (e.symm u).1 k huk (e.symm u).2).isLt
                omega
              have hNb0 : Nb i u = 0 := by
                rw [hNb_eq']; dsimp only [Nb0, Matrix.of_apply]
                have hnot : ¬ ((e.symm i).1 = (e.symm u).1 ∧ (e.symm u).2.val = (e.symm i).2.val + 1) :=
                  fun h => hne_val h.2
                simp [hnot]
              rw [hNb0, zero_mul]
            · have hNb0 : Nb i u = 0 := by
                rw [hNb_eq']; dsimp only [Nb0, Matrix.of_apply]
                have hnot : ¬ ((e.symm i).1 = (e.symm u).1 ∧ (e.symm u).2.val = (e.symm i).2.val + 1) :=
                  fun ⟨h, _⟩ => h2 h
                simp [hnot]
              rw [hNb0, zero_mul]
          have hzero2 : ∑ u : Fin (C k).len,
              Nblk k (finCast (e.symm i).1 k h1 (e.symm i).2) u * ((Nblk k) ^ m) u (e.symm j).2 = 0 := by
            refine Finset.sum_eq_zero fun u _ => ?_
            have hne_val : u.val ≠ (e.symm i).2.val + 1 := fun h =>
              hnext (by have hlt : u.val < (C k).len := u.isLt; omega)
            have h0 : Nblk k (finCast (e.symm i).1 k h1 (e.symm i).2) u = 0 := by
              dsimp only [Nblk, jordanShift, Matrix.of_apply]
              exact ite_eq_right hne_val
            rw [h0, zero_mul]
          exact hzero.trans hzero2.symm
      · rw [dite_eq_right h1]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases h2 : (e.symm i).1 = (e.symm u).1
        · have h3 : (e.symm u).1 ≠ (e.symm j).1 := fun heq => h1 (h2.trans heq)
          rw [ih u j, dite_eq_right h3, mul_zero]
        · have hNb0 : Nb i u = 0 := by
            rw [hNb_eq']; dsimp only [Nb0, Matrix.of_apply]
            have hnot : ¬ ((e.symm i).1 = (e.symm u).1 ∧ (e.symm u).2.val = (e.symm i).2.val + 1) :=
              fun ⟨h, _⟩ => h2 h
            simp [hnot]
          rw [hNb0, zero_mul]
  -- Similarly for `Jb = μ • (1 + Nb)`!
  let Jb : Matrix (Fin n) (Fin n) K := μ • (1 + Nb)
  have hQJP : Q * J * P = Jb := by
    rw [hJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, mul_one, hQP]
  have hQJP_pow : ∀ k : ℕ, Q * J ^ k * P = Jb ^ k := fun k => by
    induction k with
    | zero => simp [hQP]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc Q * (J ^ k * J) * P
          = Q * (J ^ k * ((P * Q) * J)) * P := by rw [hPQ, one_mul]
        _ = (Q * J ^ k * P) * (Q * J * P) := by simp only [Matrix.mul_assoc]
        _ = (Q * J ^ k * P) * Jb := by rw [hQJP]
  have hJb_pow : ∀ m : ℕ, ∀ i j : Fin n,
      (Jb ^ m) i j = if h : (e.symm i).1 = (e.symm j).1 then
        ((Jblk (e.symm j).1) ^ m) (finCast _ _ h (e.symm i).2) (e.symm j).2 else 0 := by
    intro m i j
    have hJb_step : Jb ^ m = (μ ^ m) • (1 + Nb) ^ m := smul_pow μ (1 + Nb) m
    rw [hJb_step, Matrix.smul_apply, smul_eq_mul]
    have hNb_nil : Nb ^ n = 0 := by
      ext a b
      rw [hNb_pow n a b]
      by_cases h1 : (e.symm a).1 = (e.symm b).1
      · rw [dite_eq_left h1]
        let k := (e.symm b).1
        have hpow_ge : ∀ t : ℕ, (C k).len ≤ t → (Nblk k) ^ t = 0 := fun t => by
          induction t with
          | zero => intro ht; exact absurd ht (Nat.not_le_of_gt (C k).len_pos)
          | succ t ih =>
            intro ht
            by_cases hle : t + 1 = (C k).len
            · rw [hle]; exact strictUpperTriangular_nilpotent (Nblk k) (jordanShift_strictUpper _)
            · rw [pow_succ, ih (by omega), Matrix.zero_mul]
        have hle_n : (C k).len ≤ n := by
          have h := Fintype.card_le_of_injective (fun x : Fin (C k).len => e ⟨k, x⟩)
            (fun x y h => by have := e.injective h; exact eq_of_heq (Sigma.mk.inj this).2)
          simpa using h
        rw [hpow_ge n hle_n]
        simp
      · rw [dite_eq_right h1]; rfl
    have hunip : (1 + Nb) ^ m = ∑ t ∈ Finset.range n, (m.choose t : K) • Nb ^ t :=
      unipotent_pow_eq_sum hn Nb hNb_nil m
    rw [hunip, Matrix.sum_apply]
    by_cases h1 : (e.symm i).1 = (e.symm j).1
    · rw [dite_eq_left h1]
      let k := (e.symm j).1
      have hJblk_unip : (Jblk k) ^ m = (μ ^ m) • (1 + Nblk k) ^ m := smul_pow μ _ m
      have hRHS : ((1 + Nblk k) ^ m) (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2 =
          ∑ t ∈ Finset.range (C k).len, ((m.choose t : K) • (Nblk k) ^ t)
            (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2 := by
        rw [unipotent_pow_eq_sum (C k).len_pos (Nblk k)
          (strictUpperTriangular_nilpotent _ (jordanShift_strictUpper _)) m, Matrix.sum_apply]
      rw [hJblk_unip, Matrix.smul_apply, smul_eq_mul, hRHS]
      congr 1
      have hunip_eq_all : ∀ t : ℕ, ∀ a b : Fin n, (hab : (e.symm a).1 = (e.symm b).1) →
          ((1 + Nb) ^ t) a b =
          ((1 + Nblk (e.symm b).1) ^ t) (finCast _ _ hab (e.symm a).2) (e.symm b).2 := fun t => by
        induction t with
        | zero =>
          intro a b hab
          simp only [pow_zero]
          by_cases hij : a = b
          · subst hij
            have hfc : finCast (e.symm a).1 (e.symm a).1 hab (e.symm a).2 = (e.symm a).2 := Fin.ext rfl
            rw [hfc, Matrix.one_apply_eq, Matrix.one_apply_eq]
          · simp only [Matrix.one_apply_ne hij]
            have hne2 : finCast (e.symm a).1 (e.symm b).1 hab (e.symm a).2 ≠ (e.symm b).2 := fun heq => by
              have hv : (e.symm a).2.val = (e.symm b).2.val := congrArg Fin.val heq
              exact hij (e.symm.injective (hsigma_eq hab (e.symm a).2 (e.symm b).2 hv))
            rw [Matrix.one_apply_ne hne2]
        | succ t ih =>
          intro a b hab
          let kb := (e.symm b).1
          have h1Nb0_of_ne_b : ∀ u : Fin n, (e.symm u).1 ≠ kb → (1 + Nb) u b = 0 := fun u hne_k => by
            have hNb0 : Nb u b = 0 := by
              rw [hNb_eq']; dsimp only [Nb0, Matrix.of_apply]
              have hnot : ¬ ((e.symm u).1 = (e.symm b).1 ∧ (e.symm b).2.val = (e.symm u).2.val + 1) :=
                fun ⟨h, _⟩ => hne_k h
              simp [hnot]
            rw [Matrix.add_apply, hNb0, add_zero]
            exact Matrix.one_apply_ne (fun heq => hne_k (by change (e.symm u).1 = (e.symm b).1; rw [heq]))
          let S_kb : Finset (Fin n) := Finset.univ.filter (fun u => (e.symm u).1 = kb)
          have hS_kb_eq : ∑ u ∈ S_kb, ((1 + Nb) ^ t) a u * (1 + Nb) u b =
              ∑ u : Fin n, ((1 + Nb) ^ t) a u * (1 + Nb) u b :=
            Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => by
              have hne_k : (e.symm u).1 ≠ kb := by
                intro hk; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
              rw [h1Nb0_of_ne_b u hne_k, mul_zero]
          rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
          conv_lhs => rw [← hS_kb_eq]
          symm
          refine Finset.sum_bij (fun v _ => e ⟨kb, v⟩)
            (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e.symm_apply_apply]⟩)
            (fun v₁ _ v₂ _ hEq => eq_of_heq (Sigma.mk.inj (e.injective hEq)).2)
            (fun u hu => ⟨finCast (e.symm u).1 kb (Finset.mem_filter.mp hu).2 (e.symm u).2, Finset.mem_univ _,
              e.symm.injective ((e.symm_apply_apply _).trans
                (hsigma_eq (Finset.mem_filter.mp hu).2 (e.symm u).2
                  (finCast (e.symm u).1 kb (Finset.mem_filter.mp hu).2 (e.symm u).2) rfl).symm)⟩)
            (fun v _ => by
              let u := e ⟨kb, v⟩
              have hu_symm : e.symm u = ⟨kb, v⟩ := e.symm_apply_apply _
              have hu_k : (e.symm u).1 = kb := by dsimp only [u]; rw [e.symm_apply_apply]
              have hau : (e.symm a).1 = (e.symm u).1 := hab.trans hu_k.symm
              have hNblk_pow_eq : ∀ (k₁ k₂ : Fin r) (hk : k₁ = k₂) (t : ℕ)
                  (x : Fin (C k₁).len) (y : Fin (C k₁).len),
                  ((1 + Nblk k₁) ^ t) x y =
                  ((1 + Nblk k₂) ^ t) (finCast k₁ k₂ hk x) (finCast k₁ k₂ hk y) :=
                fun k₁ k₂ hk t x y => by subst hk; rfl
              have h1' : ((1 + Nb) ^ t) a u =
                  ((1 + Nblk kb) ^ t) (finCast (e.symm a).1 kb hab (e.symm a).2) v := by
                have hih := ih a u hau
                rw [hih]
                refine (hNblk_pow_eq (e.symm u).1 kb hu_k t
                  (finCast (e.symm a).1 (e.symm u).1 hau (e.symm a).2) (e.symm u).2).trans ?_
                have harg1 : finCast (e.symm u).1 kb hu_k
                    (finCast (e.symm a).1 (e.symm u).1 hau (e.symm a).2) =
                    finCast (e.symm a).1 kb hab (e.symm a).2 := Fin.ext rfl
                have hv_u : v.val = (e.symm u).2.val := by dsimp only [u]; rw [e.symm_apply_apply]
                have harg2 : finCast (e.symm u).1 kb hu_k (e.symm u).2 = v := Fin.ext hv_u.symm
                rw [harg2]
                exact congrArg (fun x => ((1 + Nblk kb) ^ t) x v) harg1
              have h2' : (1 + Nb) u b = (1 + Nblk kb) v (e.symm b).2 := by
                have hv_u : v.val = (e.symm u).2.val := by dsimp only [u]; rw [e.symm_apply_apply]
                rw [Matrix.add_apply, Matrix.add_apply, hNb_eq', Matrix.one_apply, Matrix.one_apply]
                dsimp only [Nb0, Nblk, jordanShift, Matrix.of_apply]
                by_cases hst : (e.symm b).2.val = v.val + 1
                · have hst' : (e.symm b).2.val = (e.symm u).2.val + 1 := by omega
                  have hub0 : u ≠ b := fun h => by
                    have hEq : (e.symm u).2.val = (e.symm b).2.val :=
                      congrArg (fun x => (e.symm x).2.val) h
                    omega
                  have hvb0 : v ≠ (e.symm b).2 := fun h => by
                    have : v.val = (e.symm b).2.val := congrArg Fin.val h
                    omega
                  rw [ite_eq_right hub0, ite_eq_right hvb0, zero_add, zero_add,
                    ite_eq_left ⟨hu_k, hst'⟩, ite_eq_left hst]
                · by_cases hub1 : u = b
                  · have hvb1 : v = (e.symm b).2 := Fin.ext (by
                      have hEq : (e.symm u).2.val = (e.symm b).2.val :=
                        congrArg (fun x => (e.symm x).2.val) hub1
                      omega)
                    have hst' : ¬ (e.symm b).2.val = (e.symm u).2.val + 1 := by omega
                    rw [ite_eq_left hub1, ite_eq_left hvb1,
                      ite_eq_right (fun h => hst' h.2), ite_eq_right hst]
                  · have hvb0 : v ≠ (e.symm b).2 := fun h => hub1 (e.symm.injective
                      (hsigma_eq hu_k (e.symm u).2 (e.symm b).2 (by
                        have : v.val = (e.symm b).2.val := congrArg Fin.val h
                        omega)))
                    have hst' : ¬ (e.symm b).2.val = (e.symm u).2.val + 1 := by omega
                    rw [ite_eq_right hub1, ite_eq_right hvb0,
                      ite_eq_right (fun h => hst' h.2), ite_eq_right hst]
              rw [h1', h2'])
      have hterm_eq : ∀ t : ℕ,
          ((m.choose t : K) • Nb ^ t) i j =
          ((m.choose t : K) • (Nblk k) ^ t) (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2 := fun t => by
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hNb_pow t i j, dite_eq_left h1]
      by_cases hlen_le : (C k).len ≤ n
      · have hN0 : ∀ s : ℕ, (C k).len ≤ s → (Nblk k) ^ s = 0 := fun s => by
          induction s with
          | zero => intro hs; exact absurd hs (Nat.not_le_of_gt (C k).len_pos)
          | succ s ih =>
            intro hs
            by_cases hEq : s + 1 = (C k).len
            · rw [hEq]; exact strictUpperTriangular_nilpotent (Nblk k) (jordanShift_strictUpper _)
            · rw [pow_succ, ih (by omega), Matrix.zero_mul]
        have hdrop : ∑ t ∈ Finset.range (C k).len, ((m.choose t : K) • (Nblk k) ^ t)
            (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2 =
            ∑ t ∈ Finset.range n, ((m.choose t : K) • (Nblk k) ^ t)
            (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2 := by
          refine Finset.sum_subset (Finset.range_mono hlen_le) fun t _ ht => ?_
          have hge : (C k).len ≤ t := by simp only [Finset.mem_range] at ht; omega
          have h0 := hN0 t hge
          simp [h0]
        exact (Finset.sum_congr rfl fun t _ => hterm_eq t).trans hdrop.symm
      · have hN0 : ∀ s : ℕ, n ≤ s → Nb ^ s = 0 := fun s => by
          induction s with
          | zero => intro hs; omega
          | succ s ih =>
            intro hs
            by_cases hEq : s + 1 = n
            · rw [hEq]; exact hNb_nil
            · rw [pow_succ, ih (by omega), Matrix.zero_mul]
        have hdrop : ∑ t ∈ Finset.range n, ((m.choose t : K) • (Nblk k) ^ t)
            (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2 =
            ∑ t ∈ Finset.range (C k).len, ((m.choose t : K) • (Nblk k) ^ t)
            (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2 := by
          refine Finset.sum_subset (Finset.range_mono (Nat.le_of_not_le hlen_le)) fun t _ ht => ?_
          have hge : n ≤ t := by simp only [Finset.mem_range] at ht; omega
          have h0 := hN0 t hge
          rw [← hterm_eq t]
          simp [h0]
        exact (Finset.sum_congr rfl fun t _ => hterm_eq t).trans hdrop
    · rw [dite_eq_right h1]
      have h0 : ∑ t ∈ Finset.range n, ((m.choose t : K) • Nb ^ t) i j = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, hNb_pow t i j, dite_eq_right h1, mul_zero]
      rw [h0, mul_zero]
  -- Change-of-basis bounds `M_P` on `P` and `Q`!
  have hP_sup_pos : 0 < (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖P ij.1 ij.2‖) := by
    have hex : ∃ j : Fin n, P j ⟨0, hn⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hcol0 : chainVec C (e.symm ⟨0, hn⟩) = 0 := funext fun i => hall i
      have h0 := (Fintype.linearIndependent_iff.mp hP_li) (fun j => if j = ⟨0, hn⟩ then 1 else 0)
        (by simp [hcol0]) ⟨0, hn⟩
      simp at h0
    obtain ⟨j, hj⟩ := hex
    exact lt_of_lt_of_le (norm_pos_iff.mpr hj)
      (Finset.le_sup' (f := fun ij : Fin n × Fin n => ‖P ij.1 ij.2‖)
        (b := (j, ⟨0, hn⟩)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
  have hQ_sup_pos : 0 < (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖Q ij.1 ij.2‖) := by
    have hex : ∃ j : Fin n, Q ⟨0, hn⟩ j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : (Q * P) ⟨0, hn⟩ ⟨0, hn⟩ = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ => by rw [hall l, zero_mul]
      rw [hQP, Matrix.one_apply_eq] at h1
      exact one_ne_zero h1
    obtain ⟨j, hj⟩ := hex
    exact lt_of_lt_of_le (norm_pos_iff.mpr hj)
      (Finset.le_sup' (f := fun ij : Fin n × Fin n => ‖Q ij.1 ij.2‖)
        (b := (⟨0, hn⟩, j)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
  let M_P : ℝ := max 1 (max
    ((Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖P ij.1 ij.2‖))
    ((Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖Q ij.1 ij.2‖)))
  have hMP_ge1 : 1 ≤ M_P := le_max_left _ _
  have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one hMP_ge1
  have hP_le : ∀ i j : Fin n, ‖P i j‖ ≤ M_P := fun i j =>
    (Finset.le_sup' (f := fun ij : Fin n × Fin n => ‖P ij.1 ij.2‖)
      (b := (i, j)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hQ_le : ∀ i j : Fin n, ‖Q i j‖ ≤ M_P := fun i j =>
    (Finset.le_sup' (f := fun ij : Fin n × Fin n => ‖Q ij.1 ij.2‖)
      (b := (i, j)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hblk : ∀ k : Fin r, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ m : ℕ,
      c₁ * ‖μ‖ ^ m ≤
        (Finset.univ.product Finset.univ).sup'
          (⟨(⟨0, (C k).len_pos⟩, ⟨0, (C k).len_pos⟩),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
          (fun ab : Fin (C k).len × Fin (C k).len => ‖((Jblk k) ^ m) ab.1 ab.2‖) ∧
      (Finset.univ.product Finset.univ).sup'
          (⟨(⟨0, (C k).len_pos⟩, ⟨0, (C k).len_pos⟩),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
          (fun ab : Fin (C k).len × Fin (C k).len => ‖((Jblk k) ^ m) ab.1 ab.2‖) ≤
        c₂ * ‖μ‖ ^ m := fun k => jordanBlock_pow_bounds hp hpK (C k).len_pos hμ
  choose c₁_blk c₂_blk hc₁_pos hc₂_pos hblk_bnd using hblk
  have hr_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  let c₁_b := Finset.univ.inf' hr_ne c₁_blk
  let c₂_b := Finset.univ.sup' hr_ne c₂_blk
  have hc₁_b_pos : 0 < c₁_b := (Finset.lt_inf'_iff hr_ne).mpr fun k _ => hc₁_pos k
  have hc₂_b_pos : 0 < c₂_b :=
    lt_of_lt_of_le (hc₂_pos ⟨0, hr_pos⟩) (Finset.le_sup' c₂_blk (Finset.mem_univ ⟨0, hr_pos⟩))
  have hJb_sup_bnd : ∀ m : ℕ,
      c₁_b * ‖μ‖ ^ m ≤
        (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖(Jb ^ m) ij.1 ij.2‖) ∧
      (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖(Jb ^ m) ij.1 ij.2‖) ≤
        c₂_b * ‖μ‖ ^ m := by
    intro m
    constructor
    · obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_mem_eq_inf' hr_ne c₁_blk
      have hne_k₀ : (Finset.univ.product Finset.univ : Finset (Fin (C k₀).len × Fin (C k₀).len)).Nonempty :=
        ⟨(⟨0, (C k₀).len_pos⟩, ⟨0, (C k₀).len_pos⟩),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      obtain ⟨⟨a₀, b₀⟩, _, hab₀_eq⟩ := Finset.exists_mem_eq_sup' hne_k₀
        (fun ab : Fin (C k₀).len × Fin (C k₀).len => ‖((Jblk k₀) ^ m) ab.1 ab.2‖)
      have hge : c₁_b * ‖μ‖ ^ m ≤ ‖(Jb ^ m) (e ⟨k₀, a₀⟩) (e ⟨k₀, b₀⟩)‖ := by
        rw [hJb_pow m (e ⟨k₀, a₀⟩) (e ⟨k₀, b₀⟩), e.symm_apply_apply, e.symm_apply_apply]
        have heq : k₀ = k₀ := rfl
        rw [dite_eq_left heq]
        have hfc : finCast k₀ k₀ heq a₀ = a₀ := Fin.ext rfl
        rw [hfc, ← hab₀_eq]
        calc c₁_b * ‖μ‖ ^ m
            = c₁_blk k₀ * ‖μ‖ ^ m := by rw [show c₁_b = c₁_blk k₀ from hk₀_min]
          _ ≤ (Finset.univ.product Finset.univ).sup' hne_k₀
                (fun ab : Fin (C k₀).len × Fin (C k₀).len => ‖((Jblk k₀) ^ m) ab.1 ab.2‖) := (hblk_bnd k₀ m).1
      exact hge.trans (Finset.le_sup' (f := fun ij : Fin n × Fin n => ‖(Jb ^ m) ij.1 ij.2‖)
        (b := (e ⟨k₀, a₀⟩, e ⟨k₀, b₀⟩))
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
    · refine Finset.sup'_le hne _ fun ⟨i, j⟩ _ => ?_
      rw [hJb_pow m i j]
      by_cases h1 : (e.symm i).1 = (e.symm j).1
      · rw [dite_eq_left h1]
        let k := (e.symm j).1
        have hne_k : (Finset.univ.product Finset.univ : Finset (Fin (C k).len × Fin (C k).len)).Nonempty :=
          ⟨(⟨0, (C k).len_pos⟩, ⟨0, (C k).len_pos⟩),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
        have hle1 : ‖((Jblk k) ^ m) (finCast (e.symm i).1 k h1 (e.symm i).2) (e.symm j).2‖ ≤
            (Finset.univ.product Finset.univ).sup' hne_k
              (fun ab : Fin (C k).len × Fin (C k).len => ‖((Jblk k) ^ m) ab.1 ab.2‖) :=
          Finset.le_sup' (f := fun ab : Fin (C k).len × Fin (C k).len => ‖((Jblk k) ^ m) ab.1 ab.2‖)
            (b := (finCast (e.symm i).1 k h1 (e.symm i).2, (e.symm j).2))
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        have hle2 : c₂_blk k * ‖μ‖ ^ m ≤ c₂_b * ‖μ‖ ^ m :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' c₂_blk (Finset.mem_univ k)) (pow_nonneg (norm_nonneg _) m)
        exact hle1.trans ((hblk_bnd k m).2.trans hle2)
      · rw [dite_eq_right h1, norm_zero]
        exact mul_nonneg hc₂_b_pos.le (pow_nonneg (norm_nonneg _) m)
  refine ⟨c₁_b / M_P ^ 2, M_P ^ 2 * c₂_b, div_pos hc₁_b_pos (pow_pos hMP_pos 2),
    mul_pos (pow_pos hMP_pos 2) hc₂_b_pos, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨u₀, v₀⟩, _, huv₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun ij : Fin n × Fin n => ‖(Jb ^ m) ij.1 ij.2‖)
    have hmul : (Jb ^ m) u₀ v₀ = ∑ j : Fin n, ∑ i : Fin n, Q u₀ i * (J ^ m) i j * P j v₀ := by
      have h := congrFun (congrFun (hQJP_pow m) u₀) v₀
      rw [← h, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    have hlow1 : c₁_b * ‖μ‖ ^ m ≤
        (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖) * M_P ^ 2 := by
      have hstep1 : c₁_b * ‖μ‖ ^ m ≤ ‖(Jb ^ m) u₀ v₀‖ :=
        (hJb_sup_bnd m).1.trans (le_of_eq huv₀_eq)
      have hstep2 : ‖(Jb ^ m) u₀ v₀‖ ≤
          (Finset.univ.product Finset.univ).sup' hne (fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖) * M_P ^ 2 := by
        rw [hmul]
        refine (norm_sum_le_ultra Finset.univ hne1 _).trans (Finset.sup'_le hne1 _ fun j _ => ?_)
        refine (norm_sum_le_ultra Finset.univ hne1 _).trans (Finset.sup'_le hne1 _ fun i _ => ?_)
        rw [norm_mul, norm_mul]
        have hJij : ‖(J ^ m) i j‖ ≤ (Finset.univ.product Finset.univ).sup' hne
            (fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖) :=
          Finset.le_sup' (f := fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖)
            (b := (i, j)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        have hsup_nn : 0 ≤ (Finset.univ.product Finset.univ).sup' hne
            (fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖) :=
          (norm_nonneg ((J ^ m) i j)).trans hJij
        have h1 : ‖Q u₀ i‖ * ‖(J ^ m) i j‖ * ‖P j v₀‖ ≤ M_P * (Finset.univ.product Finset.univ).sup' hne
            (fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖) * M_P :=
          mul_le_mul (mul_le_mul (hQ_le u₀ i) hJij (norm_nonneg _) hMP_pos.le) (hP_le j v₀)
            (norm_nonneg _) (mul_nonneg hMP_pos.le hsup_nn)
        have hsq : M_P * (Finset.univ.product Finset.univ).sup' hne
            (fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖) * M_P =
            (Finset.univ.product Finset.univ).sup' hne
            (fun ij : Fin n × Fin n => ‖(J ^ m) ij.1 ij.2‖) * M_P ^ 2 := by ring
        exact h1.trans_eq hsq
      exact hstep1.trans hstep2
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (pow_pos hMP_pos 2)).mpr hlow1
  · refine Finset.sup'_le hne _ fun ⟨i, j⟩ _ => ?_
    have hmul : (J ^ m) i j = ∑ v : Fin n, ∑ u : Fin n, P i u * (Jb ^ m) u v * Q v j := by
      have hPQ_pow : P * Jb ^ m * Q = J ^ m := by
        calc P * Jb ^ m * Q = P * (Q * J ^ m * P) * Q := by rw [hQJP_pow m]
          _ = (P * Q) * J ^ m * (P * Q) := by simp only [Matrix.mul_assoc]
          _ = J ^ m := by rw [hPQ, one_mul, mul_one]
      rw [← hPQ_pow, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    calc ‖(J ^ m) i j‖
        = ‖∑ v : Fin n, ∑ u : Fin n, P i u * (Jb ^ m) u v * Q v j‖ := by rw [hmul]
      _ ≤ (Finset.univ : Finset (Fin n)).sup' hne1 (fun v =>
            ‖∑ u : Fin n, P i u * (Jb ^ m) u v * Q v j‖) :=
          norm_sum_le_ultra Finset.univ hne1 _
      _ ≤ M_P ^ 2 * (c₂_b * ‖μ‖ ^ m) := by
          refine Finset.sup'_le hne1 _ fun v _ => ?_
          refine (norm_sum_le_ultra Finset.univ hne1 _).trans (Finset.sup'_le hne1 _ fun u _ => ?_)
          rw [norm_mul, norm_mul]
          have hJbuv : ‖(Jb ^ m) u v‖ ≤ c₂_b * ‖μ‖ ^ m :=
            (Finset.le_sup' (f := fun ij : Fin n × Fin n => ‖(Jb ^ m) ij.1 ij.2‖)
              (b := (u, v)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).trans
              (hJb_sup_bnd m).2
          have h1 : ‖P i u‖ * ‖(Jb ^ m) u v‖ * ‖Q v j‖ ≤ M_P * (c₂_b * ‖μ‖ ^ m) * M_P :=
            mul_le_mul (mul_le_mul (hP_le i u) hJbuv (norm_nonneg _) hMP_pos.le) (hQ_le v j)
              (norm_nonneg _) (mul_nonneg hMP_pos.le (mul_nonneg hc₂_b_pos.le (pow_nonneg (norm_nonneg _) m)))
          have hsq : M_P * (c₂_b * ‖μ‖ ^ m) * M_P = M_P ^ 2 * (c₂_b * ‖μ‖ ^ m) := by ring
          exact h1.trans_eq hsq
      _ = M_P ^ 2 * c₂_b * ‖μ‖ ^ m := by ring

/-! ### Part 3: `N`-jet two-sided radius estimate (`eq:radii`) and branch-value counting (`lem:radius`) -/

/-- Supremum norm of a vector over `Fin n` (`n > 0`). -/
def vecNorm {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) (v : Fin n → K) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖v i‖)

theorem vecNorm_zero_eq {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) :
    vecNorm hn (0 : Fin n → K) = 0 := by
  unfold vecNorm
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => by simp
  · have h0 : (0 : ℝ) = ‖(0 : Fin n → K) ⟨0, hn⟩‖ := by simp
    rw [h0]
    exact Finset.le_sup' (f := fun i : Fin n => ‖(0 : Fin n → K) i‖) (Finset.mem_univ ⟨0, hn⟩)

theorem vecNorm_zero_le {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    vecNorm hn (0 : Fin n → K) ≤ r := by
  rw [vecNorm_zero_eq]; exact hr

theorem vecNorm_nonneg {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) (v : Fin n → K) :
    0 ≤ vecNorm hn v :=
  (norm_nonneg (v ⟨0, hn⟩)).trans
    (Finset.le_sup' (f := fun i : Fin n => ‖v i‖) (Finset.mem_univ ⟨0, hn⟩))

theorem norm_le_vecNorm {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) (v : Fin n → K)
    (i : Fin n) : ‖v i‖ ≤ vecNorm hn v :=
  Finset.le_sup' (f := fun j : Fin n => ‖v j‖) (Finset.mem_univ i)

theorem exists_coord_eq_vecNorm {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) (v : Fin n → K) :
    ∃ i : Fin n, ‖v i‖ = vecNorm hn v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖v i‖)
  exact ⟨i, hi.symm⟩

theorem norm_eq_of_sub_lt_ultra {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · have htri := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel, max_eq_right h.le] at htri
    exact htri
  · have htri := IsUltrametricDist.norm_add_le_max a (b - a)
    rw [add_sub_cancel, norm_sub_rev] at htri
    rcases max_cases ‖a‖ ‖a - b‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rwa [hmax] at htri
    · rw [hmax] at htri
      exact absurd (lt_of_le_of_lt htri h) (lt_irrefl _)

theorem vecNorm_add_le {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ} (hn : 0 < n)
    (u v : Fin n → K) : vecNorm hn (u + v) ≤ max (vecNorm hn u) (vecNorm hn v) := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  exact (IsUltrametricDist.norm_add_le_max (u i) (v i)).trans
    (max_le_max (norm_le_vecNorm hn u i) (norm_le_vecNorm hn v i))

theorem vecNorm_smul_le {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) (c : K) (v : Fin n → K) :
    vecNorm hn (c • v) ≤ ‖c‖ * vecNorm hn v := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  change ‖c * v i‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_vecNorm hn v i) (norm_nonneg c)

theorem vecNorm_mulVec_le {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ} (hn : 0 < n)
    (L : Matrix (Fin n) (Fin n) K) {C : ℝ} (hL : ∀ i j, ‖L i j‖ ≤ C) (v : Fin n → K) :
    vecNorm hn (L.mulVec v) ≤ C * vecNorm hn v := by
  have hC0 : 0 ≤ C := (norm_nonneg (L ⟨0, hn⟩ ⟨0, hn⟩)).trans (hL _ _)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le_ultra Finset.univ hne _).trans (Finset.sup'_le hne _ fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hL i j) (norm_le_vecNorm hn v j) (norm_nonneg _) hC0

/-- Unrolling the linear-plus-remainder recurrence `v (j + 1) = L *ᵥ v j + y j`:
`v j = (L ^ j) *ᵥ v 0 + ∑ m ∈ Finset.range j, (L ^ (j - 1 - m)) *ᵥ y m`. -/
theorem linear_recurrence_unroll {K : Type*} [Semiring K] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) K) (v y : ℕ → Fin n → K)
    (hrec : ∀ j, v (j + 1) = L.mulVec (v j) + y j) :
    ∀ j : ℕ, v j = (L ^ j).mulVec (v 0) +
      ∑ m ∈ Finset.range j, (L ^ (j - 1 - m)).mulVec (y m) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hrec j, ih, Matrix.mulVec_add, add_assoc]
    congr 1
    · rw [Matrix.mulVec_mulVec, ← pow_succ']
    · have hmul : L.mulVec (∑ m ∈ Finset.range j, (L ^ (j - 1 - m)).mulVec (y m)) =
          ∑ m ∈ Finset.range j, L.mulVec ((L ^ (j - 1 - m)).mulVec (y m)) := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hmul]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show j + 1 - 1 - j = 0 by omega, pow_zero, Matrix.one_mulVec]
      refine congrArg (· + y j) (Finset.sum_congr rfl fun m hm => ?_)
      have hmj : m < j := Finset.mem_range.mp hm
      have hsub : j + 1 - 1 - m = (j - 1 - m) + 1 := by omega
      rw [hsub, pow_succ', Matrix.mulVec_mulVec]

/-- Non-archimedean `N`-jet / linear-plus-quadratic two-sided iterate estimate (`main.tex`
lines 4056–4074, `eq:radii`):
for `v (j + 1) = L *ᵥ v j + y j` with `‖L^m‖ ≤ c₂ * a^m` (`0 < a < 1`, `c₂ * a < 1`, `c₂ ^ 2 * a < 1`),
initial norm `vecNorm (v 0) = ε`, quadratic remainder `vecNorm (y j) ≤ B * (vecNorm (v j)) ^ 2`
with `B * ε ≤ c₂ * a` and `c₂ * B * ε < c₀ * a`, and leading lower bound
`∀ j, ∃ i, c₀ * ε * a ^ j ≤ ‖((L ^ j) *ᵥ v 0) i‖`, we obtain the two-sided asymptotic
`c₀ * ε * a ^ j ≤ vecNorm (v j) ≤ ε * (c₂ * a) ^ j` for every `j : ℕ`. -/
theorem jet_iterate_bounds {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ} (hn : 0 < n)
    (L : Matrix (Fin n) (Fin n) K) (v y : ℕ → Fin n → K)
    (hrec : ∀ j, v (j + 1) = L.mulVec (v j) + y j)
    {a c₂ B ε c₀ : ℝ} (ha0 : 0 < a) (hc₂0 : 0 ≤ c₂) (hB0 : 0 ≤ B)
    (hε0 : 0 < ε) (hc₀0 : 0 < c₀)
    (hca : c₂ * a < 1) (hca2 : c₂ ^ 2 * a < 1)
    (hLpow : ∀ m : ℕ, ∀ i j : Fin n, ‖(L ^ m) i j‖ ≤ c₂ * a ^ m)
    (hquad : ∀ j : ℕ, vecNorm hn (y j) ≤ B * (vecNorm hn (v j)) ^ 2)
    (hsmall1 : B * ε ≤ c₂ * a) (hsmall2 : c₂ * B * ε < c₀ * a)
    (hinit : vecNorm hn (v 0) = ε)
    (hlead : ∀ j : ℕ, ∃ i : Fin n, c₀ * ε * a ^ j ≤ ‖((L ^ j).mulVec (v 0)) i‖) :
    ∀ j : ℕ, c₀ * ε * a ^ j ≤ vecNorm hn (v j) ∧ vecNorm hn (v j) ≤ ε * (c₂ * a) ^ j := by
  have hupper : ∀ j : ℕ, vecNorm hn (v j) ≤ ε * (c₂ * a) ^ j := by
    intro j
    induction j with
    | zero => simp [hinit]
    | succ j ih =>
      rw [hrec j]
      refine (vecNorm_add_le hn _ _).trans (max_le ?_ ?_)
      · calc vecNorm hn (L.mulVec (v j))
            ≤ (c₂ * a) * vecNorm hn (v j) := by
              have hL1 : ∀ i k, ‖L i k‖ ≤ c₂ * a := fun i k => by
                simpa [pow_one] using hLpow 1 i k
              exact vecNorm_mulVec_le hn L hL1 (v j)
          _ ≤ (c₂ * a) * (ε * (c₂ * a) ^ j) :=
              mul_le_mul_of_nonneg_left ih (mul_nonneg hc₂0 ha0.le)
          _ = ε * (c₂ * a) ^ (j + 1) := by rw [pow_succ']; ring
      · calc vecNorm hn (y j)
            ≤ B * (vecNorm hn (v j)) ^ 2 := hquad j
          _ ≤ B * (ε * (c₂ * a) ^ j) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg hn _) ih 2) hB0
          _ = (B * ε) * ε * (c₂ * a) ^ (2 * j) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ (c₂ * a) * ε * (c₂ * a) ^ (2 * j) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall1 hε0.le)
                (pow_nonneg (mul_nonneg hc₂0 ha0.le) _)
          _ = ε * ((c₂ * a) * (c₂ * a) ^ (2 * j)) := by ring
          _ = ε * (c₂ * a) ^ (2 * j + 1) := by rw [pow_succ']
          _ ≤ ε * (c₂ * a) ^ (j + 1) := by
              have hpow_le : (c₂ * a) ^ (2 * j + 1) ≤ (c₂ * a) ^ (j + 1) :=
                pow_le_pow_of_le_one (mul_nonneg hc₂0 ha0.le) hca.le (by omega)
              exact mul_le_mul_of_nonneg_left hpow_le hε0.le
  have hrem_lt : ∀ j : ℕ, ∀ i : Fin n,
      ‖(∑ m ∈ Finset.range j, (L ^ (j - 1 - m)).mulVec (y m)) i‖ < c₀ * ε * a ^ j := by
    intro j i
    rw [Finset.sum_apply]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [hc₀0, hε0]
    · have hne : (Finset.range j).Nonempty := Finset.nonempty_range_iff.mpr hjpos.ne'
      refine lt_of_le_of_lt (norm_sum_le_ultra (Finset.range j) hne _) ?_
      refine Finset.sup'_lt_iff hne |>.mpr fun m hm => ?_
      have hmj : m < j := Finset.mem_range.mp hm
      have hvm : vecNorm hn (v m) ≤ ε * (c₂ * a) ^ m := hupper m
      have hy_m : vecNorm hn (y m) ≤ B * (ε * (c₂ * a) ^ m) ^ 2 :=
        (hquad m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg hn _) hvm 2) hB0)
      have hterm : ‖((L ^ (j - 1 - m)).mulVec (y m)) i‖ ≤
          (c₂ * a ^ (j - 1 - m)) * vecNorm hn (y m) := by
        have h1 := norm_le_vecNorm hn ((L ^ (j - 1 - m)).mulVec (y m)) i
        have h2 := vecNorm_mulVec_le hn (L ^ (j - 1 - m)) (hLpow (j - 1 - m)) (y m)
        exact h1.trans h2
      have hexp : c₂ * a ^ (j - 1 - m) * (B * (ε * (c₂ * a) ^ m) ^ 2) ≤
          (c₂ * B * ε) * ε * a ^ (j - 1) := by
        have h1 : c₂ * a ^ (j - 1 - m) * (B * (ε * (c₂ * a) ^ m) ^ 2) =
            (c₂ * B * ε) * ε * ((c₂ ^ 2 * a) ^ m * a ^ (j - 1)) := by
          have hpow_ca : ((c₂ * a) ^ m) ^ 2 = (c₂ ^ 2) ^ m * a ^ (2 * m) := by
            rw [← pow_mul, mul_pow, ← pow_mul, ← mul_comm 2 m]
          have hpow_a : a ^ (2 * m) * a ^ (j - 1 - m) = a ^ m * a ^ (j - 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [show (ε * (c₂ * a) ^ m) ^ 2 = ε ^ 2 * ((c₂ * a) ^ m) ^ 2 by rw [mul_pow, mul_pow],
            hpow_ca]
          calc c₂ * a ^ (j - 1 - m) * (B * (ε ^ 2 * ((c₂ ^ 2) ^ m * a ^ (2 * m))))
              = (c₂ * B * ε) * ε * ((c₂ ^ 2) ^ m * (a ^ (2 * m) * a ^ (j - 1 - m))) := by ring
            _ = (c₂ * B * ε) * ε * ((c₂ ^ 2) ^ m * (a ^ m * a ^ (j - 1))) := by rw [hpow_a]
            _ = (c₂ * B * ε) * ε * ((c₂ ^ 2 * a) ^ m * a ^ (j - 1)) := by rw [mul_pow]; ring
        rw [h1]
        have hle1 : (c₂ ^ 2 * a) ^ m ≤ 1 :=
          pow_le_one₀ (mul_nonneg (sq_nonneg c₂) ha0.le) hca2.le
        have hmul1 : (c₂ ^ 2 * a) ^ m * a ^ (j - 1) ≤ a ^ (j - 1) :=
          mul_le_of_le_one_left (pow_nonneg ha0.le _) hle1
        exact mul_le_mul_of_nonneg_left hmul1
          (mul_nonneg (mul_nonneg (mul_nonneg hc₂0 hB0) hε0.le) hε0.le)
      have hstep_j : (c₂ * B * ε) * ε * a ^ (j - 1) < c₀ * ε * a ^ j := by
        have ha_pow : a ^ j = a * a ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
        rw [ha_pow]
        have h1 : (c₂ * B * ε) * ε * a ^ (j - 1) = (c₂ * B * ε) * (ε * a ^ (j - 1)) := by ring
        have h2 : c₀ * ε * (a * a ^ (j - 1)) = (c₀ * a) * (ε * a ^ (j - 1)) := by ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_right hsmall2 (mul_pos hε0 (pow_pos ha0 _))
      exact lt_of_le_of_lt (hterm.trans ((mul_le_mul_of_nonneg_left hy_m (mul_nonneg hc₂0 (pow_nonneg ha0.le _))).trans hexp)) hstep_j
  intro j
  refine ⟨?_, hupper j⟩
  obtain ⟨i, hi⟩ := hlead j
  have hunroll := linear_recurrence_unroll L v y hrec j
  have hrem_i := hrem_lt j i
  have hvi : v j i = ((L ^ j).mulVec (v 0)) i +
      (∑ m ∈ Finset.range j, (L ^ (j - 1 - m)).mulVec (y m)) i := by
    have h := congrFun hunroll i
    simpa [Pi.add_apply, Finset.sum_apply] using h
  have hnorm_eq : ‖v j i‖ = ‖((L ^ j).mulVec (v 0)) i‖ := by
    have hlt : ‖v j i - ((L ^ j).mulVec (v 0)) i‖ < ‖((L ^ j).mulVec (v 0)) i‖ := by
      have hsub : v j i - ((L ^ j).mulVec (v 0)) i =
          (∑ m ∈ Finset.range j, (L ^ (j - 1 - m)).mulVec (y m)) i :=
        (eq_sub_of_add_eq' hvi.symm).symm
      rw [hsub]
      exact lt_of_lt_of_le hrem_i hi
    exact norm_eq_of_sub_lt_ultra hlt
  exact hi.trans (hnorm_eq.symm ▸ norm_le_vecNorm hn (v j) i)

/-- Inductive radius substitution estimate (`main.tex` lines 4067–4074):
if at each step `n` the terms of order `≤ N` have norm `≤ ε` (nonexpansive on the `ε`-disc)
and the terms of order `> N` have norm `≤ M * ε * ξ_inv ^ (N + 1) ≤ ε`, then the total norm
stays `≤ ε` at every step `n : ℕ`. -/
theorem jet_radius_induction_bound {R : Type*} [NormedRing R] [NormOneClass R]
    {ε M ξ_inv : ℝ}
    (N : ℕ) (htail : M * ε * ξ_inv ^ (N + 1) ≤ ε)
    (step : ℕ → R → R)
    (hstep : ∀ n x, ‖x‖ ≤ ε → ‖step n x‖ ≤ max ‖x‖ (M * ε * ξ_inv ^ (N + 1)))
    (x : ℕ → R) (hx0 : ‖x 0‖ ≤ ε) (hrec : ∀ n, x (n + 1) = step n (x n)) :
    ∀ n, ‖x n‖ ≤ ε := by
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih =>
    rw [hrec n]
    exact (hstep n (x n) ih).trans (max_le ih htail)

/-- Block-step strict drop lemma (`main.tex` lines 4091–4095):
if `ρ : ℕ → ℝ` satisfies `ρ (i + m) < ρ i` for all `i`, then every block `[k * m, (k + 1) * m]`
contains a step `j ∈ (k * m, (k + 1) * m]` with `ρ j < ρ (j - 1)`. -/
theorem exists_block_step_strict_drop (ρ : ℕ → ℝ) {m : ℕ}
    (hdrop : ∀ i : ℕ, ρ (i + m) < ρ i) (k : ℕ) :
    ∃ j : ℕ, k * m < j ∧ j ≤ (k + 1) * m ∧ ρ j < ρ (j - 1) := by
  let P (d : ℕ) : Prop := ρ (k * m + d) < ρ (k * m)
  have hPm : P m := by
    dsimp only [P]
    simpa [Nat.mul_add, one_mul] using hdrop (k * m)
  have hd_spec : P (Nat.find ⟨m, hPm⟩) := Nat.find_spec ⟨m, hPm⟩
  have hd_le : Nat.find ⟨m, hPm⟩ ≤ m := Nat.find_min' ⟨m, hPm⟩ hPm
  have hd_pos : 0 < Nat.find ⟨m, hPm⟩ := by
    by_contra h0
    have hd0 : Nat.find ⟨m, hPm⟩ = 0 := by omega
    have h : ρ (k * m + 0) < ρ (k * m) := hd0 ▸ hd_spec
    rw [add_zero] at h
    exact lt_irrefl _ h
  have hkm_le : k * m + m = (k + 1) * m := by ring
  refine ⟨k * m + Nat.find ⟨m, hPm⟩, by omega, by omega, ?_⟩
  have hprev_ge : ρ (k * m) ≤ ρ (k * m + Nat.find ⟨m, hPm⟩ - 1) := by
    have hsub : k * m + Nat.find ⟨m, hPm⟩ - 1 = k * m + (Nat.find ⟨m, hPm⟩ - 1) := by omega
    rw [hsub]
    by_contra hlt
    push Not at hlt
    exact Nat.find_min ⟨m, hPm⟩ (by omega) hlt
  exact lt_of_lt_of_le hd_spec hprev_ge

/-- Branch-value counting (`main.tex` lines 4091–4096, `lem:radius`):
if `ρ : ℕ → ℝ` is nonincreasing (`∀ i, ρ (i + 1) ≤ ρ i`) and satisfies the two-sided radius
bounds `c₁ * ξ ^ i ≤ ρ i ≤ c₂ * ξ ^ i` with `0 < c₁`, `0 < ξ < 1`, then there exists `m ≥ 1`
such that for every `l : ℕ` and every choice of strict-drop steps `step : Fin (l / m) → ℕ` in
the `⌊l / m⌋` disjoint blocks, if `bv : ℕ → β` separates strict-drop indices with distinct radii,
then the image `{bv (step k) | k : Fin (l / m)}` has cardinality at least `l / m`. -/
theorem branch_values_card_lower_bound {β : Type*} [DecidableEq β]
    {c₁ c₂ ξ : ℝ} (hc₁ : 0 < c₁) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (ρ : ℕ → ℝ) (hanti : ∀ i : ℕ, ρ (i + 1) ≤ ρ i)
    (hrad : ∀ i : ℕ, c₁ * ξ ^ i ≤ ρ i ∧ ρ i ≤ c₂ * ξ ^ i) :
    ∃ m : ℕ, 0 < m ∧
      ∀ (l : ℕ) (bv : ℕ → β),
        (∀ i j : ℕ, i < j → ρ j < ρ i → bv i ≠ bv j) →
        ∀ (step : Fin (l / m) → ℕ),
          (∀ k : Fin (l / m), k.val * m < step k ∧ step k ≤ (k.val + 1) * m ∧ ρ (step k) < ρ (step k - 1)) →
          l / m ≤ (Finset.univ.image (fun k : Fin (l / m) => bv (step k))).card := by
  have hc₂ : 0 < c₂ := by
    have h := (hrad 0).1
    have h' := (hrad 0).2
    simp only [pow_zero, mul_one] at h h'
    exact lt_of_lt_of_le hc₁ (h.trans h')
  have hex : ∃ m : ℕ, ξ ^ m < c₁ / c₂ := exists_pow_lt_of_lt_one (div_pos hc₁ hc₂) hξ1
  let m : ℕ := max 1 (Nat.find hex)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hξm : ξ ^ m < c₁ / c₂ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hξ0.le hξ1.le (le_max_right 1 _)) (Nat.find_spec hex)
  have hdrop : ∀ i : ℕ, ρ (i + m) < ρ i := fun i => by
    have h1 := (hrad (i + m)).2
    have h2 := (hrad i).1
    have hξm' : c₂ * ξ ^ m < c₁ := by
      rwa [lt_div_iff₀ hc₂, mul_comm] at hξm
    have h3 : c₂ * ξ ^ (i + m) < c₁ * ξ ^ i := by
      rw [pow_add]
      have : c₂ * (ξ ^ i * ξ ^ m) = (c₂ * ξ ^ m) * ξ ^ i := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right hξm' (pow_pos hξ0 i)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
  have hanti_le : ∀ {i j : ℕ}, i ≤ j → ρ j ≤ ρ i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step j _ ih => exact (hanti j).trans ih
  refine ⟨m, hm_pos, fun l bv hbv_inj step hstep => ?_⟩
  have hstep_inj : Function.Injective (fun k : Fin (l / m) => bv (step k)) := by
    intro k₁ k₂ hEq
    by_contra hne
    have hstep_lt : ∀ a b : Fin (l / m), a < b → step a < step b ∧ ρ (step b) < ρ (step a) := by
      intro a b hab
      have h1 : step a ≤ (a.val + 1) * m := (hstep a).2.1
      have h2 : b.val * m < step b := (hstep b).1
      have hlt_step : step a < step b := by
        have : a.val + 1 ≤ b.val := hab
        have : (a.val + 1) * m ≤ b.val * m := Nat.mul_le_mul_right m this
        omega
      have hle_prev : step a ≤ step b - 1 := by omega
      have hdrop_ba : ρ (step b) < ρ (step a) :=
        lt_of_lt_of_le (hstep b).2.2 (hanti_le hle_prev)
      exact ⟨hlt_step, hdrop_ba⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hbv_inj (step k₁) (step k₂) (hstep_lt k₁ k₂ hlt).1 (hstep_lt k₁ k₂ hlt).2) hEq
    · exact (hbv_inj (step k₂) (step k₁) (hstep_lt k₂ k₁ hgt).1 (hstep_lt k₂ k₁ hgt).2) hEq.symm
  have hcard_eq : (Finset.univ : Finset (Fin (l / m))).card =
      (Finset.univ.image (fun k : Fin (l / m) => bv (step k))).card :=
    (Finset.card_image_of_injective _ hstep_inj).symm
  exact le_of_eq (by simpa using hcard_eq)

/-! ### Part 4: Stable dimension zero (`main.tex` lines 4098–4105) -/

/-- The `Fin n → K` product metric coincides with `vecNorm hn (x - y)` (`n > 0`). -/
theorem dist_eq_vecNorm {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) (x y : Fin n → K) :
    dist x y = vecNorm hn (x - y) := by
  apply le_antisymm
  · refine (dist_pi_le_iff (vecNorm_nonneg hn (x - y))).mpr fun i => by
      simpa [dist_eq_norm] using norm_le_vecNorm hn (x - y) i
  · refine Finset.sup'_le _ _ fun i _ => by simpa [dist_eq_norm] using dist_le_pi_dist x y i

/-- The closed ultrametric ball `Metric.closedBall (0 : Fin n → K) r` coincides with
`{x | vecNorm hn x ≤ r}` and inherits `MetricSpace`, `IsUltrametricDist`, and `CompleteSpace`. -/
abbrev ClosedVecBall (K : Type*) [NormedField K] [IsUltrametricDist K] {n : ℕ} (_hn : 0 < n) (r : ℝ) :=
  Metric.closedBall (0 : Fin n → K) r

/-- Strict contraction on a closed ultrametric residue ball (`main.tex` lines 4098–4102):
if `F` maps the closed ball `‖x‖ ≤ r` into itself with Lipschitz constant `q < 1`, then:
1. `F` has a unique fixed point `y` in the ball (`F y = y`);
2. Every forward orbit `F^[m] z` (`‖z‖ ≤ r`) converges geometrically to `y` (`‖F^[m] z - y‖ ≤ q^m * ‖z - y‖`);
3. Every periodic point `z` in the ball (`F^[k] z = z` for some `k ≥ 1`) equals `y`;
4. Every periodic backward-divisible sequence `F (x (j + 1)) = x j`, `x (j + a) = x j` (`a > 0`)
   in the ball is identically equal to `y`. -/
theorem strict_contraction_unique_fixed_point {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : 0 < n) [CompleteSpace K]
    {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r)
    (F : (Fin n → K) → (Fin n → K))
    (hFmaps : ∀ x : Fin n → K, vecNorm hn x ≤ r → vecNorm hn (F x) ≤ r)
    (hFlip : ∀ x y : Fin n → K, vecNorm hn x ≤ r → vecNorm hn y ≤ r →
      vecNorm hn (F x - F y) ≤ q * vecNorm hn (x - y)) :
    ∃ y : Fin n → K, vecNorm hn y ≤ r ∧ F y = y ∧
      (∀ z : Fin n → K, vecNorm hn z ≤ r → F z = z → z = y) ∧
      (∀ z : Fin n → K, vecNorm hn z ≤ r → ∀ m : ℕ,
        vecNorm hn (F^[m] z - y) ≤ q ^ m * vecNorm hn (z - y)) ∧
      (∀ z : Fin n → K, vecNorm hn z ≤ r → ∀ k : ℕ, 0 < k → F^[k] z = z → z = y) ∧
      (∀ x : ℕ → (Fin n → K), (∀ j, vecNorm hn (x j) ≤ r) →
        (∀ j, F (x (j + 1)) = x j) → ∀ a : ℕ, 0 < a → (∀ j, x (j + a) = x j) → ∀ j, x j = y) := by
  have hmem : ∀ x : Fin n → K, vecNorm hn x ≤ r ↔ x ∈ Metric.closedBall (0 : Fin n → K) r := fun x => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h => (pi_norm_le_iff_of_nonneg hr).mpr fun i => (norm_le_vecNorm hn x i).trans h,
      fun h => Finset.sup'_le _ _ fun i _ => (pi_norm_le_iff_of_nonneg hr).mp h i⟩
  let Fb : Metric.closedBall (0 : Fin n → K) r → Metric.closedBall (0 : Fin n → K) r :=
    fun x => ⟨F x.1, (hmem (F x.1)).mp (hFmaps x.1 ((hmem x.1).mpr x.2))⟩
  have hFb_lip : ∀ x y : Metric.closedBall (0 : Fin n → K) r,
      vecNorm hn ((Fb x).1 - (Fb y).1) ≤ q * vecNorm hn (x.1 - y.1) :=
    fun x y => hFlip x.1 y.1 ((hmem x.1).mpr x.2) ((hmem y.1).mpr y.2)
  have hFb_iter : ∀ (k : ℕ) (x y : Metric.closedBall (0 : Fin n → K) r),
      vecNorm hn ((Fb^[k] x).1 - (Fb^[k] y).1) ≤ q ^ k * vecNorm hn (x.1 - y.1) := by
    intro k
    induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc vecNorm hn ((Fb (Fb^[k] x)).1 - (Fb (Fb^[k] y)).1)
          ≤ q * vecNorm hn ((Fb^[k] x).1 - (Fb^[k] y).1) := hFb_lip _ _
        _ ≤ q * (q ^ k * vecNorm hn (x.1 - y.1)) :=
            mul_le_mul_of_nonneg_left (ih x y) hq0
        _ = q ^ (k + 1) * vecNorm hn (x.1 - y.1) := by rw [pow_succ']; ring
  have hcauchy : ∀ x₀ : Metric.closedBall (0 : Fin n → K) r,
      CauchySeq (fun k : ℕ => Fb^[k] x₀) := by
    intro x₀
    refine cauchySeq_of_le_geometric q (vecNorm hn (x₀.1 - (Fb x₀).1)) hq1 fun k => ?_
    have hstep : ∀ m : ℕ,
        vecNorm hn ((Fb^[m] x₀).1 - (Fb^[m + 1] x₀).1) ≤ q ^ m * vecNorm hn (x₀.1 - (Fb x₀).1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : Fb^[m + 1] x₀ = Fb (Fb^[m] x₀) := Function.iterate_succ_apply' Fb m x₀
        have h2 : Fb^[m + 2] x₀ = Fb (Fb^[m + 1] x₀) := Function.iterate_succ_apply' Fb (m + 1) x₀
        rw [h1, h2]
        calc vecNorm hn ((Fb (Fb^[m] x₀)).1 - (Fb (Fb^[m + 1] x₀)).1)
            ≤ q * vecNorm hn ((Fb^[m] x₀).1 - (Fb^[m + 1] x₀).1) := hFb_lip _ _
          _ ≤ q * (q ^ m * vecNorm hn (x₀.1 - (Fb x₀).1)) := mul_le_mul_of_nonneg_left ih hq0
          _ = q ^ (m + 1) * vecNorm hn (x₀.1 - (Fb x₀).1) := by rw [pow_succ']; ring
    have hdist : dist (Fb^[k] x₀) (Fb^[k + 1] x₀) = vecNorm hn ((Fb^[k] x₀).1 - (Fb^[k + 1] x₀).1) :=
      Subtype.dist_eq _ _ |>.trans (dist_eq_vecNorm hn _ _)
    rw [hdist]
    have hiter_succ : Fb^[k + 1] x₀ = Fb^[k] (Fb x₀) := Function.iterate_succ_apply Fb k x₀
    rw [hiter_succ, mul_comm]
    exact hstep k
  let x₀ : Metric.closedBall (0 : Fin n → K) r := ⟨0, (hmem 0).mp (vecNorm_zero_le hn hr)⟩
  have hcauchy_val : CauchySeq (fun k : ℕ => (Fb^[k] x₀).1) :=
    uniformContinuous_subtype_val.comp_cauchySeq (hcauchy x₀)
  obtain ⟨y, hy_val⟩ := cauchySeq_tendsto_of_complete hcauchy_val
  have hyr : vecNorm hn y ≤ r := by
    have hclosed : IsClosed (Metric.closedBall (0 : Fin n → K) r) := Metric.isClosed_closedBall
    have hlim_ball : Filter.Tendsto (fun k : ℕ => (Fb^[k] x₀).1) Filter.atTop
        (nhdsWithin y (Metric.closedBall (0 : Fin n → K) r)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_val
        (Filter.Eventually.of_forall fun k => (Fb^[k] x₀).2)
    have hy_mem : y ∈ Metric.closedBall (0 : Fin n → K) r :=
      hclosed.mem_of_tendsto hy_val (Filter.Eventually.of_forall fun k => (Fb^[k] x₀).2)
    exact (hmem y).mpr hy_mem
  let yb : Metric.closedBall (0 : Fin n → K) r := ⟨y, (hmem y).mp hyr⟩
  have hyb_lim : Filter.Tendsto (fun k : ℕ => Fb^[k] x₀) Filter.atTop (nhds yb) :=
    tendsto_subtype_rng.mpr hy_val
  have hFb_cont : Continuous Fb := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
    have hy' : vecNorm hn (y.1 - x.1) < ε := by
      rw [← dist_eq_vecNorm hn y.1 x.1, ← Subtype.dist_eq]; exact hy
    have hle : vecNorm hn ((Fb y).1 - (Fb x).1) ≤ vecNorm hn (y.1 - x.1) := by
      refine (hFb_lip y x).trans ?_
      have : q * vecNorm hn (y.1 - x.1) ≤ 1 * vecNorm hn (y.1 - x.1) :=
        mul_le_mul_of_nonneg_right hq1.le (vecNorm_nonneg hn _)
      rwa [one_mul] at this
    change dist (Fb y) (Fb x) < ε
    rw [Subtype.dist_eq, dist_eq_vecNorm hn]
    exact lt_of_le_of_lt hle hy'
  have hyb_fix : Fb yb = yb := by
    have h1 : Filter.Tendsto (fun k => Fb (Fb^[k] x₀)) Filter.atTop (nhds (Fb yb)) :=
      (hFb_cont.tendsto yb).comp hyb_lim
    have h2 : Filter.Tendsto (fun k => Fb (Fb^[k] x₀)) Filter.atTop (nhds yb) := by
      have h := hyb_lim.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Function.iterate_succ_apply'] using h
    exact tendsto_nhds_unique h1 h2
  have hFb_fix_iter : ∀ m : ℕ, Fb^[m] yb = yb := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hyb_fix]
  have hgeo : ∀ z : Metric.closedBall (0 : Fin n → K) r, ∀ m : ℕ,
      vecNorm hn ((Fb^[m] z).1 - yb.1) ≤ q ^ m * vecNorm hn (z.1 - yb.1) := fun z m => by
    have h := hFb_iter m z yb
    rw [hFb_fix_iter m] at h
    exact h
  have huniq : ∀ z : Metric.closedBall (0 : Fin n → K) r, Fb z = z → z = yb := fun z hz => by
    by_contra hne
    have hpos : 0 < vecNorm hn (z.1 - yb.1) := by
      apply lt_of_le_of_ne (vecNorm_nonneg hn _)
      intro h0
      apply hne
      apply Subtype.ext
      funext i
      have hle : ‖z.1 i - yb.1 i‖ ≤ 0 := h0 ▸ norm_le_vecNorm hn (z.1 - yb.1) i
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    have hle : vecNorm hn (z.1 - yb.1) ≤ q * vecNorm hn (z.1 - yb.1) := by
      have h := hFb_lip z yb
      rw [hz, hyb_fix] at h
      exact h
    nlinarith
  have hper : ∀ z : Metric.closedBall (0 : Fin n → K) r, ∀ k : ℕ, 0 < k → Fb^[k] z = z → z = yb := by
    intro z k hk hfix
    have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0 hq1 hk.ne'
    by_contra hne
    have hpos : 0 < vecNorm hn (z.1 - yb.1) := by
      apply lt_of_le_of_ne (vecNorm_nonneg hn _)
      intro h0
      apply hne
      apply Subtype.ext
      funext i
      have hle : ‖z.1 i - yb.1 i‖ ≤ 0 := h0 ▸ norm_le_vecNorm hn (z.1 - yb.1) i
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    have hle : vecNorm hn (z.1 - yb.1) ≤ q ^ k * vecNorm hn (z.1 - yb.1) := by
      have h := hgeo z k
      rw [hfix] at h
      exact h
    nlinarith [pow_nonneg hq0 k]
  have hFb_coe : ∀ (m : ℕ) (z : Metric.closedBall (0 : Fin n → K) r), (Fb^[m] z).1 = F^[m] z.1 := fun m => by
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      have h1 : (Fb^[m + 1] z).1 = (Fb (Fb^[m] z)).1 := by rw [Function.iterate_succ_apply']
      rw [h1, Function.iterate_succ_apply']
      exact congrArg F (ih z)
  refine ⟨yb.1, (hmem yb.1).mpr yb.2, congrArg Subtype.val hyb_fix,
    fun z hz hfix => congrArg Subtype.val (huniq ⟨z, (hmem z).mp hz⟩ (Subtype.ext hfix)),
    fun z hz m => by
      have h := hgeo ⟨z, (hmem z).mp hz⟩ m
      have hcoe := hFb_coe m ⟨z, (hmem z).mp hz⟩
      dsimp only at hcoe
      rwa [hcoe] at h,
    fun z hz k hk hfix => by
      have hcoe := hFb_coe k ⟨z, (hmem z).mp hz⟩
      dsimp only at hcoe
      have h := hper ⟨z, (hmem z).mp hz⟩ k hk (Subtype.ext (hcoe.trans hfix))
      exact congrArg Subtype.val h,
    fun x hx hrec a ha hperx j => by
      have hiter_back : ∀ m i : ℕ, F^[m] (x (i + m)) = x i := fun m => by
        induction m with
        | zero => intro i; simp
        | succ m ihm =>
          intro i
          rw [Function.iterate_succ_apply', show i + (m + 1) = (i + 1) + m by omega,
            ihm (i + 1), hrec i]
      have hx0_iter : F^[a] (x j) = x j := by
        have h := hiter_back a j
        rw [hperx j] at h
        exact h
      have hx0_eq : x j = y :=
        congrArg Subtype.val (hper ⟨x j, (hmem (x j)).mp (hx j)⟩ a ha
          (Subtype.ext ((hFb_coe a _).trans hx0_iter)))
      have hx1_iter : F^[a] (x (j + 1)) = x (j + 1) := by
        have h := hiter_back a (j + 1)
        rw [hperx (j + 1)] at h
        exact h
      have hx1_eq : x (j + 1) = y :=
        congrArg Subtype.val (hper ⟨x (j + 1), (hmem (x (j + 1))).mp (hx (j + 1))⟩ a ha
          (Subtype.ext ((hFb_coe a _).trans hx1_iter)))
      have hfix_xj : F (x j) = x j := by
        calc F (x j) = F (x (j + 1)) := congrArg F (hx0_eq.trans hx1_eq.symm)
          _ = x j := hrec j
      exact congrArg Subtype.val (huniq ⟨x j, (hmem (x j)).mp (hx j)⟩ (Subtype.ext hfix_xj))⟩

/-- First-order Taylor expansion of a multivariate polynomial modulo `(m_K)^2`:
for any `g : MvPolynomial (Fin n) K` and `y : Fin n → K`,
`g - C (aeval y g) - ∑ j, C (aeval y (pderiv j g)) * (X j - C (y j)) ∈ m_K ^ 2`. -/
private theorem mvPolynomial_taylor_first_order {K : Type*} [CommRing K] {n : ℕ}
    (g : MvPolynomial (Fin n) K) (y : Fin n → K) :
    let m : Ideal (MvPolynomial (Fin n) K) :=
      RingHom.ker (MvPolynomial.aeval y : MvPolynomial (Fin n) K →ₐ[K] K)
    g - MvPolynomial.C (MvPolynomial.aeval y g) -
      ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.pderiv j g)) *
        (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ m ^ 2 := by
  intro m
  have hmem_lin : ∀ j : Fin n, MvPolynomial.X j - MvPolynomial.C (y j) ∈ m := fun j => by
    rw [RingHom.mem_ker, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hmono_1 : ∀ (j : Fin n) (d : ℕ),
      (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ d -
        MvPolynomial.C (y j ^ d) -
        MvPolynomial.C ((d : K) * y j ^ (d - 1)) * (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ m ^ 2 := by
    intro j d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsub_d : (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ d - MvPolynomial.C (y j ^ d) ∈ m := by
        rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have hterm1 : ((MvPolynomial.X j : MvPolynomial (Fin n) K) ^ d - MvPolynomial.C (y j ^ d)) *
          (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ m ^ 2 := by
        rw [sq]; exact Ideal.mul_mem_mul hsub_d (hmem_lin j)
      have hsplit : (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (d + 1) -
          MvPolynomial.C (y j ^ (d + 1)) -
          MvPolynomial.C (((d + 1 : ℕ) : K) * y j ^ d) *
            (MvPolynomial.X j - MvPolynomial.C (y j)) =
          ((MvPolynomial.X j : MvPolynomial (Fin n) K) ^ d - MvPolynomial.C (y j ^ d)) *
            (MvPolynomial.X j - MvPolynomial.C (y j)) +
          ((MvPolynomial.X j : MvPolynomial (Fin n) K) ^ d - MvPolynomial.C (y j ^ d) -
            MvPolynomial.C ((d : K) * y j ^ (d - 1)) * (MvPolynomial.X j - MvPolynomial.C (y j))) *
            MvPolynomial.C (y j) := by
        cases d with
        | zero => simp
        | succ d' =>
          push_cast
          simp only [pow_succ, map_mul, map_add, map_natCast, map_pow, map_one]
          ring
      rw [Nat.add_sub_cancel, hsplit]
      exact Ideal.add_mem _ hterm1 (Ideal.mul_mem_right _ _ ih)
  induction g using MvPolynomial.induction_on' with
  | monomial s c =>
    have hprod : ∀ (t : Finset (Fin n)),
        (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
        MvPolynomial.C (∏ j ∈ t, y j ^ (s j)) -
        ∑ j ∈ t, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) * ∏ l ∈ t.erase j, y l ^ (s l)) *
          (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ m ^ 2 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
        have hA : (MvPolynomial.X a : MvPolynomial (Fin n) K) ^ (s a) -
            MvPolynomial.C (y a ^ (s a)) -
            MvPolynomial.C ((s a : K) * y a ^ (s a - 1)) *
              (MvPolynomial.X a - MvPolynomial.C (y a)) ∈ m ^ 2 := hmono_1 a (s a)
        have hB : (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
            MvPolynomial.C (∏ j ∈ t, y j ^ (s j)) -
            ∑ j ∈ t, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) * ∏ l ∈ t.erase j, y l ^ (s l)) *
              (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ m ^ 2 := ih
        have halg : (MvPolynomial.X a : MvPolynomial (Fin n) K) ^ (s a) *
              (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
            MvPolynomial.C (y a ^ (s a) * ∏ j ∈ t, y j ^ (s j)) -
            (MvPolynomial.C ((s a : K) * y a ^ (s a - 1) * ∏ j ∈ t, y j ^ (s j)) *
                (MvPolynomial.X a - MvPolynomial.C (y a)) +
              ∑ j ∈ t, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) *
                  ∏ l ∈ (insert a t).erase j, y l ^ (s l)) *
                (MvPolynomial.X j - MvPolynomial.C (y j))) =
            ((MvPolynomial.X a : MvPolynomial (Fin n) K) ^ (s a) - MvPolynomial.C (y a ^ (s a)) -
              MvPolynomial.C ((s a : K) * y a ^ (s a - 1)) *
                (MvPolynomial.X a - MvPolynomial.C (y a))) *
              MvPolynomial.C (∏ j ∈ t, y j ^ (s j)) +
            ((∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
              MvPolynomial.C (∏ j ∈ t, y j ^ (s j)) -
              ∑ j ∈ t, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) * ∏ l ∈ t.erase j, y l ^ (s l)) *
                (MvPolynomial.X j - MvPolynomial.C (y j))) *
              MvPolynomial.C (y a ^ (s a)) +
            ((MvPolynomial.X a : MvPolynomial (Fin n) K) ^ (s a) - MvPolynomial.C (y a ^ (s a))) *
              ((∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
                MvPolynomial.C (∏ j ∈ t, y j ^ (s j))) := by
          have hsum_eq : ∑ j ∈ t, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) *
                ∏ l ∈ (insert a t).erase j, y l ^ (s l)) *
              (MvPolynomial.X j - MvPolynomial.C (y j)) =
            (∑ j ∈ t, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) * ∏ l ∈ t.erase j, y l ^ (s l)) *
                (MvPolynomial.X j - MvPolynomial.C (y j))) *
              MvPolynomial.C (y a ^ (s a)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hja : j ≠ a := fun h => ha (h ▸ hj)
            rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha])]
            simp only [map_mul]; ring
          rw [hsum_eq]
          simp only [map_mul]
          ring
        have hA0 : (MvPolynomial.X a : MvPolynomial (Fin n) K) ^ (s a) - MvPolynomial.C (y a ^ (s a)) ∈ m := by
          rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        have hB0 : (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
            MvPolynomial.C (∏ j ∈ t, y j ^ (s j)) ∈ m := by
          rw [RingHom.mem_ker, map_sub, map_prod, MvPolynomial.aeval_C,
            Algebra.algebraMap_self, RingHom.id_apply]
          simp only [map_pow, MvPolynomial.aeval_X, sub_self]
        rw [halg]
        exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hA)
          (Ideal.mul_mem_right _ _ hB)) (by rw [sq]; exact Ideal.mul_mem_mul hA0 hB0)
    have hp : (MvPolynomial.C c : MvPolynomial (Fin n) K) *
        ((∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
          MvPolynomial.C (∏ j : Fin n, y j ^ (s j)) -
          ∑ j : Fin n, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) * ∏ l ∈ Finset.univ.erase j, y l ^ (s l)) *
            (MvPolynomial.X j - MvPolynomial.C (y j))) ∈ m ^ 2 :=
      Ideal.mul_mem_left _ (MvPolynomial.C c) (hprod Finset.univ)
    have hp_eq : MvPolynomial.monomial s c - MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.monomial s c)) -
        ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.pderiv j (MvPolynomial.monomial s c))) *
          (MvPolynomial.X j - MvPolynomial.C (y j)) =
        MvPolynomial.C c *
          ((∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ (s j)) -
            MvPolynomial.C (∏ j : Fin n, y j ^ (s j)) -
            ∑ j : Fin n, MvPolynomial.C ((s j : K) * y j ^ (s j - 1) * ∏ l ∈ Finset.univ.erase j, y l ^ (s l)) *
              (MvPolynomial.X j - MvPolynomial.C (y j))) := by
      have hprodC : (MvPolynomial.C c : MvPolynomial (Fin n) K) * MvPolynomial.C (∏ j : Fin n, y j ^ s j) =
          MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.C c * ∏ j : Fin n, MvPolynomial.X j ^ s j)) := by
        simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          map_prod, map_pow, MvPolynomial.aeval_X]
      simp_rw [MvPolynomial.monomial_eq,
        Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [mul_sub, mul_sub, Finset.mul_sum, hprodC]
      congr 1
      have hpderiv_prod_erase : ∀ (i : Fin n) (t : Finset (Fin n)), i ∉ t →
          (MvPolynomial.pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
            (∏ x ∈ t, (MvPolynomial.X x : MvPolynomial (Fin n) K) ^ s x) = 0 := by
        intro i t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t ha ih =>
          intro hi
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a t)
          have hit : i ∉ t := fun h => hi (Finset.mem_insert_of_mem h)
          rw [Finset.prod_insert ha, Derivation.leibniz, ih hit,
            MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hia.symm,
            smul_zero, zero_add, mul_zero, smul_zero]
      have hpderiv_X_pow : ∀ i : Fin n,
          (MvPolynomial.pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
            ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ s i) =
          MvPolynomial.C ((s i : K)) * (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (s i - 1) := by
        intro i
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
        rfl
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.prod_erase_mul Finset.univ
        (fun x => (MvPolynomial.X x : MvPolynomial (Fin n) K) ^ s x) (Finset.mem_univ j)]
      rw [Derivation.leibniz, Derivation.leibniz, hpderiv_prod_erase j _ (Finset.notMem_erase j _),
        MvPolynomial.pderiv_C, hpderiv_X_pow j, smul_zero, smul_zero, add_zero]
      rw [← mul_assoc, ← map_mul, add_zero, smul_eq_mul, smul_eq_mul]
      simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [hp_eq]; exact hp
  | add p q hp hq =>
    have hsplit : (p + q) - MvPolynomial.C (MvPolynomial.aeval y (p + q)) -
          ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.pderiv j (p + q))) *
            (MvPolynomial.X j - MvPolynomial.C (y j)) =
        (p - MvPolynomial.C (MvPolynomial.aeval y p) -
          ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.pderiv j p)) *
            (MvPolynomial.X j - MvPolynomial.C (y j))) +
        (q - MvPolynomial.C (MvPolynomial.aeval y q) -
          ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.pderiv j q)) *
            (MvPolynomial.X j - MvPolynomial.C (y j))) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ hp hq

/-- Opaque-ring core of `zero_of_rational_fixed_point_isAlgebraic`:
working over an abstract local ring `S` with `[Algebra k S]`, `[Algebra Aq S]`,
`[IsLocalization.AtPrime S Q]` avoids unfolding `MvPolynomial` during `Field (S ⧸ mS)` synthesis. -/
private theorem fixed_point_local_unramified_opaque
    {k K Aq : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing Aq] [Algebra k Aq] [Algebra.EssFiniteType k Aq]
    {n : ℕ} (F : Fin n → MvPolynomial (Fin n) k) (y : Fin n → K)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span (Set.range F))
    (eAq : Aq ≃ₐ[k] MvPolynomial (Fin n) k ⧸ I)
    (Q : Ideal Aq) [Q.IsPrime]
    (S : Type*) [CommRing S] [IsLocalRing S] [Algebra k S] [Algebra Aq S]
    [IsScalarTower k Aq S] [Algebra.EssFiniteType k S] [IsLocalization.AtPrime S Q]
    (ev_Aq : Aq →ₐ[k] K)
    (hQ_ker : Q = RingHom.ker ev_Aq.toRingHom)
    (hev_eq : ∀ p : MvPolynomial (Fin n) k,
      ev_Aq (eAq.symm (Ideal.Quotient.mkₐ k I p)) = MvPolynomial.aeval y p)
    (hJ : (Matrix.of fun i j : Fin n =>
      MvPolynomial.aeval y (MvPolynomial.pderiv j (F i))).det ≠ 0) :
    let Lf := S ⧸ IsLocalRing.maximalIdeal S
    have : Field Lf := Ideal.Quotient.field (IsLocalRing.maximalIdeal S)
    have : Algebra.FiniteType S Lf :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ S (IsLocalRing.maximalIdeal S))
        (Ideal.Quotient.mkₐ_surjective S (IsLocalRing.maximalIdeal S))
    have : Algebra.EssFiniteType k Lf := Algebra.EssFiniteType.comp k S Lf
    ∃ ev_F : Lf →ₐ[k] K,
      Function.Injective ev_F ∧
      (∀ (a : Aq), ev_F (Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal S) (algebraMap Aq S a)) = ev_Aq a) ∧
      Module.Finite k Lf := by
  intro Lf
  let _ : Field Lf := Ideal.Quotient.field (IsLocalRing.maximalIdeal S)
  have _ : Algebra.FiniteType S Lf :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ S (IsLocalRing.maximalIdeal S))
      (Ideal.Quotient.mkₐ_surjective S (IsLocalRing.maximalIdeal S))
  have : Algebra.EssFiniteType k Lf := Algebra.EssFiniteType.comp k S Lf
  let qS : S →ₐ[k] Lf := Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal S)
  let ev_S : S →ₐ[k] K :=
    IsLocalization.liftAlgHom (M := Q.primeCompl) (f := ev_Aq) (fun u => by
      have hu0 : ev_Aq u.1 ≠ 0 := fun h0 => u.2 (hQ_ker ▸ h0)
      exact isUnit_iff_ne_zero.mpr hu0)
  let ev_F : Lf →ₐ[k] K :=
    Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal S) ev_S (fun s hs => by
      have hs' : s ∈ Q.map (algebraMap Aq S) := by
        rwa [IsLocalization.AtPrime.map_eq_maximalIdeal Q S]
      change ev_S s = 0
      clear hs
      induction hs' using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨a, haQ, rfl⟩
        have h0 : ev_Aq a = 0 := by
          change ev_Aq.toRingHom a = 0
          rw [← RingHom.mem_ker, ← hQ_ker]
          exact haQ
        rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
        exact h0
      | zero => exact map_zero ev_S
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero])
  have hev_F_inj : Function.Injective ev_F := RingHom.injective ev_F.toRingHom
  -- Prove `Algebra.FormallyUnramified k S` via `Ω[S⁄k]` and the square-zero extension `(S ⊗[k] S) ⧸ (I_K ^ 2)`!
  have hD_zero : ∀ s : S, KaehlerDifferential.D k S s = 0 := by
    let I_K : Ideal (S ⊗[k] S) := KaehlerDifferential.ideal k S
    let R := (S ⊗[k] S) ⧸ (I_K ^ 2)
    let N : Ideal R := I_K.map (Ideal.Quotient.mk (I_K ^ 2))
    have hN2 : N ^ 2 = ⊥ := by
      rw [show N ^ 2 = N * N from sq N, eq_bot_iff]
      intro x hx
      rw [Ideal.mem_bot]
      refine Submodule.mul_induction_on (C := fun x => x = 0) hx ?_ ?_
      · intro a ha b hb
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.mk_surjective)).mp ha
        obtain ⟨b', hb', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.mk_surjective)).mp hb
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, sq I_K]
        exact Ideal.mul_mem_mul ha' hb'
      · intro a b ha hb; rw [ha, hb, add_zero]
    let f₁ : S →ₐ[k] R :=
      (Ideal.Quotient.mkₐ k (I_K ^ 2)).comp (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] S)
    let f₂ : S →ₐ[k] R :=
      (Ideal.Quotient.mkₐ k (I_K ^ 2)).comp (Algebra.TensorProduct.includeRight : S →ₐ[k] S ⊗[k] S)
    have hmem_I : ∀ s : S, s ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] s ∈ I_K := fun s => by
      change Algebra.TensorProduct.lmul' k (S := S) (s ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] s) = 0
      rw [map_sub]
      change s * 1 - 1 * s = 0
      rw [mul_one, one_mul, sub_self]
    have hfg_mod : ∀ s : S, Ideal.Quotient.mk N (f₁ s) = Ideal.Quotient.mk N (f₂ s) := fun s => by
      rw [Ideal.Quotient.eq]
      change Ideal.Quotient.mk (I_K ^ 2) (s ⊗ₜ[k] (1 : S)) - Ideal.Quotient.mk (I_K ^ 2) ((1 : S) ⊗ₜ[k] s) ∈ N
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ (hmem_I s)
    have h12 : f₁ = f₂ := by
      let fAqS : Aq →ₐ[k] S := IsScalarTower.toAlgHom k Aq S
      let mkI : MvPolynomial (Fin n) k →ₐ[k] Aq :=
        eAq.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I)
      have hmkI_surj : Function.Surjective mkI :=
        eAq.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective k I)
      let G₁ : MvPolynomial (Fin n) k →ₐ[k] R :=
        MvPolynomial.aeval (fun j => f₁ (algebraMap Aq S (mkI (MvPolynomial.X j))))
      let G₂ : MvPolynomial (Fin n) k →ₐ[k] R :=
        MvPolynomial.aeval (fun j => f₂ (algebraMap Aq S (mkI (MvPolynomial.X j))))
      have hG₁_comp : ∀ p : MvPolynomial (Fin n) k, G₁ p = f₁ (algebraMap Aq S (mkI p)) := fun p => by
        have hEq : (f₁.comp fAqS).comp mkI = G₁ := by
          apply MvPolynomial.algHom_ext; intro j
          rw [AlgHom.comp_apply, AlgHom.comp_apply]
          dsimp only [G₁]
          rw [MvPolynomial.aeval_X]
          exact congrArg f₁ (by rfl)
        exact (AlgHom.congr_fun hEq p).symm
      have hG₂_comp : ∀ p : MvPolynomial (Fin n) k, G₂ p = f₂ (algebraMap Aq S (mkI p)) := fun p => by
        have hEq : (f₂.comp fAqS).comp mkI = G₂ := by
          apply MvPolynomial.algHom_ext; intro j
          rw [AlgHom.comp_apply, AlgHom.comp_apply]
          dsimp only [G₂]
          rw [MvPolynomial.aeval_X]
          exact congrArg f₂ (by rfl)
        exact (AlgHom.congr_fun hEq p).symm
      have hmkI_F : ∀ i : Fin n, mkI (F i) = 0 := fun i => by
        have hFi : F i ∈ I := by
          rw [hI]
          exact Ideal.subset_span ⟨i, rfl⟩
        change eAq.symm (Ideal.Quotient.mkₐ k I (F i)) = 0
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hFi, map_zero]
      have hG₁_zero : ∀ i : Fin n, G₁ (F i) = 0 := fun i => by
        rw [hG₁_comp (F i), hmkI_F i, map_zero, map_zero]
      have hG₂_zero : ∀ i : Fin n, G₂ (F i) = 0 := fun i => by
        rw [hG₂_comp (F i), hmkI_F i, map_zero, map_zero]
      have hG_mod : ∀ j : Fin n, G₂ (MvPolynomial.X j) - G₁ (MvPolynomial.X j) ∈ N := fun j => by
        rw [← Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub]
        have hdiff : G₂ (MvPolynomial.X j) - G₁ (MvPolynomial.X j) =
            f₂ (algebraMap Aq S (mkI (MvPolynomial.X j))) -
            f₁ (algebraMap Aq S (mkI (MvPolynomial.X j))) := by
          rw [hG₁_comp, hG₂_comp]
        rw [hdiff, map_sub, sub_eq_zero]
        exact (hfg_mod (algebraMap Aq S (mkI (MvPolynomial.X j)))).symm
      have hJ_sys : ∀ i : Fin n,
          ∑ j : Fin n, G₁ (MvPolynomial.pderiv j (F i)) * (G₂ (MvPolynomial.X j) - G₁ (MvPolynomial.X j)) = 0 := fun i => by
        let y₁ : Fin n → R := fun j => G₁ (MvPolynomial.X j)
        let y₂ : Fin n → R := fun j => G₂ (MvPolynomial.X j)
        let q : MvPolynomial (Fin n) R := MvPolynomial.map (σ := Fin n) (algebraMap k R) (F i)
        have haeval_G₁ : ∀ p : MvPolynomial (Fin n) k,
            MvPolynomial.aeval y₁ (MvPolynomial.map (σ := Fin n) (algebraMap k R) p) = G₁ p := fun p => by
          induction p using MvPolynomial.induction_on with
          | C d =>
            rw [MvPolynomial.map_C, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
            exact (G₁.commutes d).symm
          | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
          | mul_X p j hp =>
            rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_X, hp]
            dsimp only [y₁, G₁]
            rw [MvPolynomial.aeval_X]
        have haeval_G₂ : ∀ p : MvPolynomial (Fin n) k,
            MvPolynomial.aeval y₂ (MvPolynomial.map (σ := Fin n) (algebraMap k R) p) = G₂ p := fun p => by
          induction p using MvPolynomial.induction_on with
          | C d =>
            rw [MvPolynomial.map_C, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
            exact (G₂.commutes d).symm
          | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
          | mul_X p j hp =>
            rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_X, hp]
            dsimp only [y₂, G₂]
            rw [MvPolynomial.aeval_X]
        -- Apply `mvPolynomial_taylor_first_order` to `q` at `y₁`, then evaluate at `y₂`!
        have htay := mvPolynomial_taylor_first_order q y₁
        have hq_val : MvPolynomial.aeval y₁ q = 0 := (haeval_G₁ (F i)).trans (hG₁_zero i)
        rw [hq_val, map_zero, sub_zero] at htay
        have hmap_le : (RingHom.ker (MvPolynomial.aeval y₁ : MvPolynomial (Fin n) R →ₐ[R] R)).map
            (MvPolynomial.aeval y₂ : MvPolynomial (Fin n) R →ₐ[R] R).toRingHom ≤ N := by
          rw [Ideal.map_le_iff_le_comap]
          intro p hp
          have hp0 : MvPolynomial.aeval y₁ p = 0 := hp
          rw [Ideal.mem_comap]
          change MvPolynomial.aeval y₂ p ∈ N
          rw [← Ideal.Quotient.eq_zero_iff_mem (I := N)]
          have hcomp_p : ∀ u : MvPolynomial (Fin n) R,
              Ideal.Quotient.mk N (MvPolynomial.aeval y₂ u) = Ideal.Quotient.mk N (MvPolynomial.aeval y₁ u) := fun u => by
            induction u using MvPolynomial.induction_on with
            | C d => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
            | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
            | mul_X u j hu =>
              rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hu]
              congr 1
              rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
              exact hG_mod j
          rw [hcomp_p p, hp0, map_zero]
        have hpow_le : ∀ m : ℕ,
            ((RingHom.ker (MvPolynomial.aeval y₁ : MvPolynomial (Fin n) R →ₐ[R] R)).map
              (MvPolynomial.aeval y₂ : MvPolynomial (Fin n) R →ₐ[R] R).toRingHom) ^ m ≤ N ^ m := fun m => by
          induction m with
          | zero => exact le_rfl
          | succ m ihm =>
            exact (Ideal.mul_mono ihm hmap_le).trans (le_of_eq (pow_succ N m).symm)
        have htay_in_N2 := hpow_le 2 (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ htay)
        let ev₂ : MvPolynomial (Fin n) R →ₐ[R] R := MvPolynomial.aeval y₂
        have hev_eq_sub :
            ev₂ (q - ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y₁ (MvPolynomial.pderiv j q)) *
              (MvPolynomial.X j - MvPolynomial.C (y₁ j))) =
            -(∑ j : Fin n, G₁ (MvPolynomial.pderiv j (F i)) * (G₂ (MvPolynomial.X j) - G₁ (MvPolynomial.X j))) := by
          rw [map_sub, map_sum]
          have h1 : ev₂ q = 0 := (haeval_G₂ (F i)).trans (hG₂_zero i)
          have h3 : ∀ j : Fin n,
              ev₂ (MvPolynomial.C (MvPolynomial.aeval y₁ (MvPolynomial.pderiv j q)) *
                (MvPolynomial.X j - MvPolynomial.C (y₁ j))) =
              G₁ (MvPolynomial.pderiv j (F i)) * (G₂ (MvPolynomial.X j) - G₁ (MvPolynomial.X j)) := fun j => by
            rw [map_mul, MvPolynomial.aeval_C, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
              Algebra.algebraMap_self, RingHom.id_apply]
            have hpderiv : MvPolynomial.aeval y₁ (MvPolynomial.pderiv j q) =
                G₁ (MvPolynomial.pderiv j (F i)) := by
              dsimp only [q]
              rw [MvPolynomial.pderiv_map, haeval_G₁]
            rw [hpderiv]
            rfl
          simp_rw [h3]
          rw [h1, zero_sub]
        change ev₂ _ ∈ N ^ 2 at htay_in_N2
        rw [hev_eq_sub] at htay_in_N2
        have htay0 : -(∑ j : Fin n, G₁ (MvPolynomial.pderiv j (F i)) *
            (G₂ (MvPolynomial.X j) - G₁ (MvPolynomial.X j))) = 0 :=
          Ideal.mem_bot.mp (hN2 ▸ htay_in_N2)
        exact neg_eq_zero.mp htay0
      let D_poly : MvPolynomial (Fin n) k :=
        (Matrix.of fun i j : Fin n => MvPolynomial.pderiv j (F i)).det
      have hD_ev : ev_Aq (mkI D_poly) =
          (Matrix.of fun i j : Fin n => MvPolynomial.aeval y (MvPolynomial.pderiv j (F i))).det := by
        change ev_Aq (eAq.symm (Ideal.Quotient.mkₐ k I D_poly)) = _
        rw [hev_eq D_poly]
        change (MvPolynomial.aeval y).toRingHom (Matrix.det _) = _
        rw [RingHom.map_det]
        rfl
      have hD_not_mem_Q : mkI D_poly ∉ Q := by
        intro hmem
        have h0 : ev_Aq (mkI D_poly) = 0 := by
          change ev_Aq.toRingHom (mkI D_poly) = 0
          rw [← RingHom.mem_ker, ← hQ_ker]
          exact hmem
        rw [hD_ev] at h0
        exact hJ h0
      have huS : IsUnit (algebraMap Aq S (mkI D_poly)) :=
        IsLocalization.map_units S (⟨mkI D_poly, hD_not_mem_Q⟩ : Q.primeCompl)
      have hG₁_D_unit : IsUnit (G₁ D_poly) := by
        have hmk_unit : IsUnit (Ideal.Quotient.mk N (G₁ D_poly)) := by
          have heq : Ideal.Quotient.mk N (G₁ D_poly) =
              ((Ideal.Quotient.mkₐ k N).comp f₁) (algebraMap Aq S (mkI D_poly)) := by
            simp [hG₁_comp D_poly]
          rw [heq]
          exact huS.map ((Ideal.Quotient.mkₐ k N).comp f₁).toRingHom
        obtain ⟨u, hu⟩ := hmk_unit
        have hmul : Ideal.Quotient.mk N (G₁ D_poly) * (↑u⁻¹ : R ⧸ N) = 1 := by
          rw [← hu, Units.mul_inv]
        obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ N)
        rw [← hv, ← map_mul] at hmul
        have h1_eq : (1 : R ⧸ N) = Ideal.Quotient.mk N 1 := (map_one (Ideal.Quotient.mk N)).symm
        rw [h1_eq] at hmul
        have hmemN : G₁ D_poly * v - 1 ∈ N := by
          refine (Ideal.Quotient.eq (I := N)).mp ?_
          rw [map_one]
          exact hmul
        have hsq0 : (G₁ D_poly * v - 1) ^ 2 = 0 := by
          have hmem2 : (G₁ D_poly * v - 1) ^ 2 ∈ N ^ 2 := Ideal.pow_mem_pow hmemN 2
          rw [hN2] at hmem2
          exact Ideal.mem_bot.mp hmem2
        have hinv : G₁ D_poly * (v * (2 - G₁ D_poly * v)) = 1 := by
          calc G₁ D_poly * (v * (2 - G₁ D_poly * v)) = 1 - (G₁ D_poly * v - 1) ^ 2 := by ring
            _ = 1 - 0 := by rw [hsq0]
            _ = 1 := sub_zero 1
        exact isUnit_iff_exists_inv.mpr ⟨v * (2 - G₁ D_poly * v), hinv⟩
      let J_R : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => G₁ (MvPolynomial.pderiv j (F i))
      have hJR_det : J_R.det = G₁ D_poly :=
        (RingHom.map_det G₁.toRingHom (Matrix.of fun i j => MvPolynomial.pderiv j (F i))).symm
      let v_err : Fin n → R := fun j => G₂ (MvPolynomial.X j) - G₁ (MvPolynomial.X j)
      have hJv : J_R *ᵥ v_err = 0 := by
        ext i
        exact hJ_sys i
      have hdet_v : J_R.det • v_err = 0 := by
        calc J_R.det • v_err = (J_R.adjugate * J_R) *ᵥ v_err := by
              rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = J_R.adjugate *ᵥ (J_R *ᵥ v_err) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hJv, Matrix.mulVec_zero]
      have hv_zero : ∀ j : Fin n, v_err j = 0 := fun j => by
        obtain ⟨u, hu⟩ := hG₁_D_unit
        have h2 : G₁ D_poly * v_err j = 0 := by
          simpa [hJR_det, Pi.smul_apply, smul_eq_mul] using congrFun hdet_v j
        calc v_err j = (↑u⁻¹ : R) * G₁ D_poly * v_err j := by rw [← hu, Units.inv_mul, one_mul]
          _ = (↑u⁻¹ : R) * (G₁ D_poly * v_err j) := mul_assoc _ _ _
          _ = 0 := by rw [h2, mul_zero]
      have hG_eq : G₁ = G₂ := by
        apply MvPolynomial.algHom_ext; intro j
        exact (sub_eq_zero.mp (hv_zero j)).symm
      have hAq_eq : f₁.comp fAqS = f₂.comp fAqS := by
        ext x
        obtain ⟨p, rfl⟩ := hmkI_surj x
        change f₁ (algebraMap Aq S (mkI p)) = f₂ (algebraMap Aq S (mkI p))
        rw [← hG₁_comp p, ← hG₂_comp p, hG_eq]
      ext s
      obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl s
      have hspec : algebraMap Aq S u.1 * IsLocalization.mk' S a u = algebraMap Aq S a :=
        IsLocalization.mk'_spec' S a u
      have h1 : f₁ (algebraMap Aq S u.1) * f₁ (IsLocalization.mk' S a u) = f₂ (algebraMap Aq S a) := by
        rw [← map_mul, hspec]; exact AlgHom.congr_fun hAq_eq a
      have h2 : f₂ (algebraMap Aq S u.1) * f₂ (IsLocalization.mk' S a u) = f₂ (algebraMap Aq S a) := by
        rw [← map_mul, hspec]
      have hfu : f₁ (algebraMap Aq S u.1) = f₂ (algebraMap Aq S u.1) := AlgHom.congr_fun hAq_eq u.1
      have hunit : IsUnit (f₂ (algebraMap Aq S u.1)) := (IsLocalization.map_units S u).map f₂.toRingHom
      have h1' : f₂ (algebraMap Aq S u.1) * f₁ (IsLocalization.mk' S a u) = f₂ (algebraMap Aq S a) := by
        rw [← hfu]; exact h1
      exact (hunit.mul_left_cancel (h2.trans h1'.symm)).symm
    intro s
    have hs0 : f₁ s - f₂ s = 0 := sub_eq_zero.mpr (AlgHom.congr_fun h12 s)
    have hmem2 : s ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] s ∈ I_K ^ 2 := by
      have hsub : f₁ s - f₂ s = Ideal.Quotient.mk (I_K ^ 2) (s ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] s) :=
        (map_sub (Ideal.Quotient.mk (I_K ^ 2)) (s ⊗ₜ[k] (1 : S)) ((1 : S) ⊗ₜ[k] s)).symm
      rw [hsub, Ideal.Quotient.eq_zero_iff_mem] at hs0
      exact hs0
    have hD_sub : (KaehlerDifferential.D k S).tensorProductTo (s ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] s) =
        -(KaehlerDifferential.D k S s) := by
      rw [map_sub, Derivation.tensorProductTo_tmul, Derivation.tensorProductTo_tmul,
        Derivation.map_one_eq_zero, smul_zero, one_smul, zero_sub]
    have hkill : ∀ z ∈ I_K ^ 2, (KaehlerDifferential.D k S).tensorProductTo z = 0 := fun z hz => by
      rw [sq] at hz
      refine Submodule.mul_induction_on
        (C := fun z => (KaehlerDifferential.D k S).tensorProductTo z = 0) hz ?_ ?_
      · intro a ha b hb
        rw [Derivation.tensorProductTo_mul]
        have ha0 : Algebra.TensorProduct.lmul' k (S := S) a = 0 := ha
        have hb0 : Algebra.TensorProduct.lmul' k (S := S) b = 0 := hb
        rw [ha0, hb0, zero_smul, zero_smul, add_zero]
      · intro a b ha hb; rw [map_add, ha, hb, add_zero]
    have hD_eq : (KaehlerDifferential.D k S).tensorProductTo (s ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] s) = 0 :=
      hkill _ hmem2
    rw [hD_sub] at hD_eq
    exact neg_eq_zero.mp hD_eq
  have : Algebra.FormallyUnramified k S := by
    refine ⟨Subsingleton.intro fun ω₁ ω₂ => ?_⟩
    have hsub : (⊤ : Submodule S Ω[S⁄k]) = ⊥ := by
      rw [eq_bot_iff, ← KaehlerDifferential.span_range_derivation (R := k) (S := S)]
      exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hD_zero)
    have hmem1 : ω₁ ∈ (⊥ : Submodule S Ω[S⁄k]) := hsub ▸ Submodule.mem_top
    have hmem2 : ω₂ ∈ (⊥ : Submodule S Ω[S⁄k]) := hsub ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem1 hmem2
    exact hmem1.trans hmem2.symm
  have : Algebra.FormallyUnramified k Lf :=
    Algebra.FormallyUnramified.of_surjective qS (Ideal.Quotient.mkₐ_surjective S (IsLocalRing.maximalIdeal S))
  have hFin : Module.Finite k Lf := Algebra.FormallyUnramified.finite_of_free k Lf
  refine ⟨ev_F, hev_F_inj, fun a => ?_, hFin⟩
  change ev_S (algebraMap Aq S a) = ev_Aq a
  rw [IsLocalization.liftAlgHom_apply]
  simp [IsLocalization.lift_eq]

/-- Helper for `zero_of_rational_fixed_point_isAlgebraic`:
given `r ∈ B = AK ⧸ IK` killing `q = mK / IK` with `r - 1 ∈ q`, base-changing to `K`,
localizing at `Q = ker (A ⧸ I → K)`, passing to the residue field `Lf`, and invoking
`fixed_point_local_unramified_opaque` yields `Module.Finite k Lf`, hence `IsAlgebraic k (y i)`. -/
private theorem fixed_point_local_unramified_implies_algebraic
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (F : Fin n → MvPolynomial (Fin n) k) (y : Fin n → K)
    (hFy : ∀ i : Fin n, MvPolynomial.aeval y (F i) = 0)
    (hJ : (Matrix.of fun i j : Fin n =>
      MvPolynomial.aeval y (MvPolynomial.pderiv j (F i))).det ≠ 0) :
    ∀ i : Fin n, IsAlgebraic k (y i) := by
  let A := MvPolynomial (Fin n) k
  let I : Ideal A := Ideal.span (Set.range F)
  let Aq := A ⧸ I
  have hI_le_m : I ≤ RingHom.ker (MvPolynomial.aeval y) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hFy i
  let ev_Aq : Aq →ₐ[k] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hI_le_m
  let Q : Ideal Aq := RingHom.ker ev_Aq.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime ev_Aq.toRingHom
  have : Algebra.FiniteType k Aq :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  have : Algebra.EssFiniteType k Aq := Algebra.EssFiniteType.of_finiteType k Aq
  have : Algebra.EssFiniteType k (Localization Q.primeCompl) :=
    Algebra.EssFiniteType.comp k Aq (Localization Q.primeCompl)
  have hres := fixed_point_local_unramified_opaque F y I rfl (AlgEquiv.refl : Aq ≃ₐ[k] Aq) Q
    (Localization Q.primeCompl) ev_Aq rfl (fun _ => rfl) hJ
  obtain ⟨ev_F, _, hev_F_a, hFin⟩ := hres
  intro i
  let Lf := Localization Q.primeCompl ⧸ IsLocalRing.maximalIdeal (Localization Q.primeCompl)
  let x₀ : Lf := Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal (Localization Q.primeCompl))
    (algebraMap Aq (Localization Q.primeCompl) (Ideal.Quotient.mkₐ k I (MvPolynomial.X i)))
  have hx₀_eval : ev_F x₀ = y i := by
    dsimp only [x₀]
    rw [hev_F_a]
    exact MvPolynomial.aeval_X y i
  have hx₀_int : IsIntegral k x₀ := by
    let _ : Module.Finite k Lf := hFin
    exact Algebra.IsIntegral.isIntegral (R := k) (A := Lf) x₀
  rw [← hx₀_eval]
  exact isAlgebraic_iff_isIntegral.mpr (hx₀_int.map ev_F)

/-- Algebraicity of an isolated rational fixed point (`main.tex` lines 4102–4105):
if `F : Fin n → MvPolynomial (Fin n) k` vanishes at `y : Fin n → K` (where `K` is an
algebraically closed extension of `k`) and the Jacobian matrix `(∂_{X_j} F_i)(y)` is invertible
over `K`, then every coordinate `y i` is algebraic over `k`. -/
theorem zero_of_rational_fixed_point_isAlgebraic {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) k) (y : Fin n → K)
    (hFy : ∀ i : Fin n, MvPolynomial.aeval y (F i) = 0)
    (hJ : (Matrix.of fun i j : Fin n =>
      MvPolynomial.aeval y (MvPolynomial.pderiv j (F i))).det ≠ 0) :
    ∀ i : Fin n, IsAlgebraic k (y i) := by
  classical
  let A := MvPolynomial (Fin n) k
  let AK := MvPolynomial (Fin n) K
  let I : Ideal A := Ideal.span (Set.range F)
  let m : Ideal A := RingHom.ker (MvPolynomial.aeval y : A →ₐ[k] K)
  let IK : Ideal AK := Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))
  let mK : Ideal AK := RingHom.ker (MvPolynomial.aeval y : AK →ₐ[K] K)
  have hI_le_m : I ≤ m := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hFy i
  have haeval_map : ∀ p : A,
      MvPolynomial.aeval y (MvPolynomial.map (algebraMap k K) p) = MvPolynomial.aeval y p := fun p => by
    induction p using MvPolynomial.induction_on' with
    | monomial s a =>
      simp [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial]
    | add p q hp hq => simp [map_add, hp, hq]
  -- Step 1: In `AK`, `mK ≤ IK ⊔ mK ^ 2` via Taylor expansion and invertibility of `J(y)`!
  let Jmat : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => MvPolynomial.aeval y (MvPolynomial.pderiv j (F i))
  have hJ_unit : IsUnit Jmat :=
    (Matrix.isUnit_iff_isUnit_det Jmat).mpr (isUnit_iff_ne_zero.mpr hJ)
  obtain ⟨uJ, huJ⟩ := hJ_unit
  let Jinv : Matrix (Fin n) (Fin n) K := (↑uJ⁻¹ : Matrix (Fin n) (Fin n) K)
  have hJinvJ : Jinv * Jmat = 1 := by rw [← huJ, Units.inv_mul]
  have hmK_le : mK ≤ IK ⊔ mK ^ 2 := by
    intro x hx
    let d : Fin n → AK := fun j => MvPolynomial.X j - MvPolynomial.C (y j)
    have hgen : ∀ j : Fin n, d j ∈ IK ⊔ mK ^ 2 := fun j => by
      have htay : ∀ i : Fin n,
          MvPolynomial.map (algebraMap k K) (F i) -
            ∑ l : Fin n, MvPolynomial.C (Jmat i l) * d l ∈ mK ^ 2 := fun i => by
        have h := mvPolynomial_taylor_first_order (MvPolynomial.map (algebraMap k K) (F i)) y
        have hval : MvPolynomial.aeval y (MvPolynomial.map (algebraMap k K) (F i)) = 0 :=
          (haeval_map (F i)).trans (hFy i)
        have hder : ∀ l : Fin n,
            MvPolynomial.aeval y (MvPolynomial.pderiv l (MvPolynomial.map (algebraMap k K) (F i))) =
            Jmat i l := fun l => by
          rw [MvPolynomial.pderiv_map, haeval_map]
          rfl
        simpa [hval, hder, d] using h
      have hsum_zero : ∑ i : Fin n, MvPolynomial.C (Jinv j i) *
          (MvPolynomial.map (algebraMap k K) (F i) - ∑ l : Fin n, MvPolynomial.C (Jmat i l) * d l) =
          (∑ i : Fin n, MvPolynomial.C (Jinv j i) * MvPolynomial.map (algebraMap k K) (F i)) - d j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm_l : ∀ l : Fin n,
            ∑ i : Fin n, MvPolynomial.C (Jinv j i) * (MvPolynomial.C (Jmat i l) * d l) =
            MvPolynomial.C ((Jinv * Jmat) j l) * d l := fun l => by
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
        simp_rw [hterm_l]
        rw [Finset.sum_eq_single j
          (fun l _ hlj => by rw [hJinvJ, Matrix.one_apply_ne (Ne.symm hlj), map_zero, zero_mul])
          (fun hnot => absurd (Finset.mem_univ _) hnot), hJinvJ, Matrix.one_apply_eq, map_one, one_mul]
      have hmem_sum : (∑ i : Fin n, MvPolynomial.C (Jinv j i) * MvPolynomial.map (algebraMap k K) (F i)) - d j ∈ mK ^ 2 := by
        rw [← hsum_zero]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (htay i)
      have hF_mem : ∑ i : Fin n, MvPolynomial.C (Jinv j i) * MvPolynomial.map (algebraMap k K) (F i) ∈ IK :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hsub : d j = (∑ i : Fin n, MvPolynomial.C (Jinv j i) * MvPolynomial.map (algebraMap k K) (F i)) -
          ((∑ i : Fin n, MvPolynomial.C (Jinv j i) * MvPolynomial.map (algebraMap k K) (F i)) - d j) :=
        (sub_sub_cancel _ _).symm
      rw [hsub]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left hF_mem) (Ideal.mem_sup_right hmem_sum)
    have hx_tay := mvPolynomial_taylor_first_order x y
    have hx0 : MvPolynomial.aeval y x = 0 := hx
    rw [hx0, map_zero, sub_zero] at hx_tay
    have hdecomp : x = ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.pderiv j x)) * d j +
        (x - ∑ j : Fin n, MvPolynomial.C (MvPolynomial.aeval y (MvPolynomial.pderiv j x)) * d j) := by
      simp only [d]; ring
    rw [hdecomp]
    refine Ideal.add_mem _ ?_ (Ideal.mem_sup_right hx_tay)
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgen j)
  exact fixed_point_local_unramified_implies_algebraic F y hFy hJ

/-! ### Part 5: Rank-1 contracting direction `0 < |η| < 1` (`main.tex` lines 4120–4150) -/

/-- Analytic linearization of the first coordinate (`main.tex` lines 4126–4130):
on a complete ultrametric closed ball `‖z‖ ≤ r`, if `F` maps `B(0, r)` into `B(0, ‖η‖ * r)` with
`0 < ‖η‖ < 1`, `‖F z‖ ≤ ‖η‖ ‖z‖`, and `‖(F z) 0 - η * z 0‖ ≤ C * ‖z‖^2` with `C * r ≤ ‖η‖`, then
`φ(z) := lim_{j → ∞} (F^[j] z) 0 / η^j` exists for every `z` with `‖z‖ ≤ r`, satisfies
`φ (F z) = η * φ z`, `φ 0 = 0`, `‖φ z - z 0‖ ≤ (C / ‖η‖) * ‖z‖^2`, and
`‖φ z‖ = ‖z 0‖` whenever `‖z 0‖ = vecNorm hn z` and `C * vecNorm hn z < ‖η‖`. -/
theorem analytic_linearization_first_coord {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : 0 < n) [CompleteSpace K]
    {η : K} (hη0 : 0 < ‖η‖) (hη1 : ‖η‖ < 1) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (F : (Fin n → K) → (Fin n → K))
    (hFmaps : ∀ z : Fin n → K, vecNorm hn z ≤ r → vecNorm hn (F z) ≤ ‖η‖ * vecNorm hn z)
    (hF0_lin : ∀ z : Fin n → K, vecNorm hn z ≤ r →
      ‖(F z) ⟨0, hn⟩ - η * z ⟨0, hn⟩‖ ≤ C * (vecNorm hn z) ^ 2) :
    ∃ φ : (Fin n → K) → K,
      φ 0 = 0 ∧
      (∀ z : Fin n → K, vecNorm hn z ≤ r → φ (F z) = η * φ z) ∧
      (∀ z : Fin n → K, vecNorm hn z ≤ r → ‖φ z - z ⟨0, hn⟩‖ ≤ (C / ‖η‖) * (vecNorm hn z) ^ 2) ∧
      (∀ z : Fin n → K, vecNorm hn z ≤ r → Filter.Tendsto (fun j : ℕ => (F^[j] z) ⟨0, hn⟩ / η ^ j)
        Filter.atTop (nhds (φ z))) ∧
      (∀ z : Fin n → K, vecNorm hn z ≤ r → vecNorm hn z = ‖z ⟨0, hn⟩‖ →
        C * vecNorm hn z < ‖η‖ → ‖φ z‖ = ‖z ⟨0, hn⟩‖) := by
  have hFiter : ∀ (z : Fin n → K) (j : ℕ), vecNorm hn z ≤ r →
      vecNorm hn (F^[j] z) ≤ r ∧ vecNorm hn (F^[j] z) ≤ ‖η‖ ^ j * vecNorm hn z := by
    intro z j
    induction j with
    | zero => intro hz; exact ⟨hz, by simp⟩
    | succ j ih =>
      intro hz
      obtain ⟨hj_r, hj_norm⟩ := ih hz
      rw [Function.iterate_succ_apply']
      refine ⟨(hFmaps _ hj_r).trans ?_, ?_⟩
      · calc ‖η‖ * vecNorm hn (F^[j] z)
            ≤ 1 * vecNorm hn (F^[j] z) := mul_le_mul_of_nonneg_right hη1.le (vecNorm_nonneg hn _)
          _ = vecNorm hn (F^[j] z) := one_mul _
          _ ≤ r := hj_r
      · calc vecNorm hn (F (F^[j] z))
            ≤ ‖η‖ * vecNorm hn (F^[j] z) := hFmaps _ hj_r
          _ ≤ ‖η‖ * (‖η‖ ^ j * vecNorm hn z) := mul_le_mul_of_nonneg_left hj_norm hη0.le
          _ = ‖η‖ ^ (j + 1) * vecNorm hn z := by rw [pow_succ']; ring
  let u (z : Fin n → K) (j : ℕ) : K := (F^[j] z) ⟨0, hn⟩ / η ^ j
  have hu_diff : ∀ (z : Fin n → K) (j : ℕ), vecNorm hn z ≤ r →
      ‖u z (j + 1) - u z j‖ ≤ (C / ‖η‖) * (vecNorm hn z) ^ 2 * ‖η‖ ^ j := fun z j hz => by
    dsimp only [u]
    have hη_pow_ne : η ^ j ≠ 0 := pow_ne_zero j (norm_pos_iff.mp hη0)
    have hη_pow1_ne : η ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) (norm_pos_iff.mp hη0)
    have hsub : (F^[j + 1] z) ⟨0, hn⟩ / η ^ (j + 1) - (F^[j] z) ⟨0, hn⟩ / η ^ j =
        ((F (F^[j] z)) ⟨0, hn⟩ - η * (F^[j] z) ⟨0, hn⟩) / η ^ (j + 1) := by
      rw [Function.iterate_succ_apply', pow_succ']
      field_simp [hη_pow_ne, norm_pos_iff.mp hη0]
    rw [hsub, norm_div, norm_pow]
    have hlin := hF0_lin (F^[j] z) (hFiter z j hz).1
    have hnorm_le := (hFiter z j hz).2
    calc ‖(F (F^[j] z)) ⟨0, hn⟩ - η * (F^[j] z) ⟨0, hn⟩‖ / ‖η‖ ^ (j + 1)
        ≤ (C * (vecNorm hn (F^[j] z)) ^ 2) / ‖η‖ ^ (j + 1) :=
          div_le_div_of_nonneg_right hlin (pow_nonneg hη0.le _)
      _ ≤ (C * (‖η‖ ^ j * vecNorm hn z) ^ 2) / ‖η‖ ^ (j + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg hn _) hnorm_le 2) hC)
            (pow_nonneg hη0.le _)
      _ = (C / ‖η‖) * (vecNorm hn z) ^ 2 * ‖η‖ ^ j := by
          rw [mul_pow, ← pow_mul, pow_succ', show j * 2 = j + j by omega, pow_add]
          have hne : ‖η‖ ^ j ≠ 0 := pow_ne_zero j hη0.ne'
          field_simp [hη0.ne', hne]
          ring
  have hu_cauchy : ∀ z : Fin n → K, vecNorm hn z ≤ r → CauchySeq (u z) := fun z hz => by
    refine cauchySeq_of_le_geometric ‖η‖ ((C / ‖η‖) * (vecNorm hn z) ^ 2) hη1 fun j => ?_
    rw [dist_comm, dist_eq_norm]
    exact hu_diff z j hz
  let φ (z : Fin n → K) : K := limUnder Filter.atTop (u z)
  have hφ_lim : ∀ z : Fin n → K, vecNorm hn z ≤ r →
      Filter.Tendsto (u z) Filter.atTop (nhds (φ z)) := fun z hz =>
    (hu_cauchy z hz).tendsto_limUnder
  have hF0_eq : F 0 = 0 := by
    funext i
    have h1 : vecNorm hn (F 0) ≤ 0 := by
      have := hFmaps 0 (by rw [vecNorm_zero_eq]; exact hr)
      rwa [vecNorm_zero_eq, mul_zero] at this
    exact norm_le_zero_iff.mp ((norm_le_vecNorm hn (F 0) i).trans h1)
  have hφ0 : φ 0 = 0 := by
    have hlim := hφ_lim 0 (by rw [vecNorm_zero_eq]; exact hr)
    have h0 : ∀ j : ℕ, u 0 j = 0 := fun j => by
      have hF0_iter : ∀ j : ℕ, F^[j] 0 = 0 := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, hF0_eq]
      simp [u, hF0_iter j]
    have hlim0 : Filter.Tendsto (fun _ : ℕ => (0 : K)) Filter.atTop (nhds (φ 0)) :=
      hlim.congr fun j => h0 j
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have hφ_F : ∀ z : Fin n → K, vecNorm hn z ≤ r → φ (F z) = η * φ z := fun z hz => by
    have hFz : vecNorm hn (F z) ≤ r := (hFmaps z hz).trans (by
      have : ‖η‖ * vecNorm hn z ≤ 1 * vecNorm hn z := mul_le_mul_of_nonneg_right hη1.le (vecNorm_nonneg hn z)
      linarith [vecNorm_nonneg hn z])
    have hlim1 : Filter.Tendsto (fun j : ℕ => u (F z) j) Filter.atTop (nhds (φ (F z))) := hφ_lim (F z) hFz
    have hlim2 : Filter.Tendsto (fun j : ℕ => η * u z (j + 1)) Filter.atTop (nhds (η * φ z)) :=
      ((hφ_lim z hz).comp (Filter.tendsto_add_atTop_nat 1)).const_mul η
    have heq : ∀ j : ℕ, u (F z) j = η * u z (j + 1) := fun j => by
      dsimp only [u]
      rw [Function.iterate_succ_apply, pow_succ', ← div_div, mul_div_assoc',
        mul_div_cancel₀ _ (norm_pos_iff.mp hη0)]
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun j => (heq j).symm)
  have hφ_approx : ∀ z : Fin n → K, vecNorm hn z ≤ r →
      ‖φ z - z ⟨0, hn⟩‖ ≤ (C / ‖η‖) * (vecNorm hn z) ^ 2 := fun z hz => by
    have hlim_sub : Filter.Tendsto (fun j : ℕ => u z (j + 1) - u z 0) Filter.atTop (nhds (φ z - z ⟨0, hn⟩)) := by
      have h1 := ((hφ_lim z hz).comp (Filter.tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds (x := z ⟨0, hn⟩))
      simpa [u] using h1
    have hlim_norm : Filter.Tendsto (fun j : ℕ => ‖u z (j + 1) - u z 0‖) Filter.atTop
        (nhds ‖φ z - z ⟨0, hn⟩‖) := hlim_sub.norm
    refine le_of_tendsto hlim_norm (Filter.Eventually.of_forall fun j => ?_)
    have htri : ∀ m : ℕ, ‖u z (m + 1) - u z 0‖ ≤ (C / ‖η‖) * (vecNorm hn z) ^ 2 := fun m => by
      induction m with
      | zero =>
        simpa [pow_zero, mul_one] using hu_diff z 0 hz
      | succ m ih =>
        have hstep : u z (m + 2) - u z 0 = (u z (m + 2) - u z (m + 1)) + (u z (m + 1) - u z 0) := by ring
        rw [hstep]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        calc ‖u z (m + 2) - u z (m + 1)‖
            ≤ (C / ‖η‖) * (vecNorm hn z) ^ 2 * ‖η‖ ^ (m + 1) := hu_diff z (m + 1) hz
          _ ≤ (C / ‖η‖) * (vecNorm hn z) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hη0.le hη1.le)
                (mul_nonneg (div_nonneg hC hη0.le) (sq_nonneg _))
          _ = (C / ‖η‖) * (vecNorm hn z) ^ 2 := mul_one _
    exact htri j
  refine ⟨φ, hφ0, hφ_F, hφ_approx, hφ_lim, fun z hz hmax hsmall => ?_⟩
  by_cases h0 : vecNorm hn z = 0
  · have hz0 : ‖z ⟨0, hn⟩‖ = 0 := hmax ▸ h0
    have hφ_le : ‖φ z - z ⟨0, hn⟩‖ ≤ 0 := by
      have h := hφ_approx z hz
      rw [h0] at h; simpa using h
    rw [sub_eq_zero.mp (norm_le_zero_iff.mp hφ_le), hz0]
  · have hdiff_lt : ‖φ z - z ⟨0, hn⟩‖ < ‖z ⟨0, hn⟩‖ := by
      have hpos : 0 < vecNorm hn z := lt_of_le_of_ne (vecNorm_nonneg hn z) (Ne.symm h0)
      have h1 : (C / ‖η‖) * (vecNorm hn z) ^ 2 < vecNorm hn z := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hη0]
        nlinarith
      calc ‖φ z - z ⟨0, hn⟩‖
          ≤ (C / ‖η‖) * (vecNorm hn z) ^ 2 := hφ_approx z hz
        _ < vecNorm hn z := h1
        _ = ‖z ⟨0, hn⟩‖ := hmax
    exact norm_eq_of_sub_lt_ultra hdiff_lt

/-- Formal `m`-th power series of a formal power series `w : ℕ → K` with `w 0 = 0`:
`(compPow w m) n` is the coefficient of `s ^ n` in `(∑_{k ≥ 1} w k * s ^ k) ^ m`. -/
def compPow {K : Type*} [CommRing K] (w : ℕ → K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, n => ∑ p ∈ Finset.antidiagonal n, w p.1 * compPow w m p.2

/-- Substitution `H(s, w(s))` of a formal power series `w` (with `w 0 = 0`) into a double
formal power series `H(s, t) = ∑_{a, b} h a b * s^a * t^b`. -/
def seriesSubst {K : Type*} [CommRing K] (h : ℕ → ℕ → K) (w : ℕ → K) (n : ℕ) : K :=
  ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), h a b * compPow w b (n - a)

/-- Extending a partial sequence `w : ℕ → K` by setting indices `≥ N` to `0`. -/
def extendZero {K : Type*} [Zero K] (w : ℕ → K) (N : ℕ) : ℕ → K :=
  fun k => if k < N then w k else 0

/-- Recursive approximation to the formal invariant graph `t = w(s)` up to degree `N`. -/
private def formalGraphUpTo {K : Type*} [Field K] (η : K) (h : ℕ → ℕ → K) : ℕ → ℕ → K
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | n + 2 => fun k =>
    if k < n + 1 then formalGraphUpTo η h (n + 1) k
    else if k = n + 1 then
      seriesSubst h (extendZero (formalGraphUpTo η h (n + 1)) (n + 1)) (n + 1) / (η ^ (n + 1) - h 0 1)
    else 0

private theorem formalGraphUpTo_succ_succ {K : Type*} [Field K] (η : K) (h : ℕ → ℕ → K)
    (m k : ℕ) :
    formalGraphUpTo η h (m + 3) k =
      if k < m + 2 then formalGraphUpTo η h (m + 2) k
      else if k = m + 2 then
        seriesSubst h (extendZero (formalGraphUpTo η h (m + 2)) (m + 2)) (m + 2) /
          (η ^ (m + 2) - h 0 1)
      else 0 := by
  rw [show m + 3 = (m + 1) + 2 from rfl, formalGraphUpTo]

private theorem formalGraphUpTo_zero_one {K : Type*} [Field K] (η : K) (h : ℕ → ℕ → K)
    (hh00 : h 0 0 = 0) (hh10 : h 1 0 = 0) :
    ∀ N : ℕ, formalGraphUpTo η h N 0 = 0 ∧ formalGraphUpTo η h N 1 = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _ | _ | _ | m
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have hfg1 : formalGraphUpTo η h 1 = fun _ => 0 := rfl
      have hsub1 : seriesSubst h (extendZero (formalGraphUpTo η h 1) 1) 1 = 0 := by
        rw [hfg1]
        simp [seriesSubst, Finset.sum_range_succ, compPow, extendZero, hh00, hh10]
      refine ⟨by simp [formalGraphUpTo], ?_⟩
      rw [formalGraphUpTo]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left rfl, hsub1, zero_div]
    · obtain ⟨h0, h1⟩ := ih (m + 2) (by omega)
      exact ⟨by rw [formalGraphUpTo_succ_succ]; exact (ite_eq_left (by omega)).trans h0,
             by rw [formalGraphUpTo_succ_succ]; exact (ite_eq_left (by omega)).trans h1⟩

/-- Existence and uniqueness of the formal invariant graph `t = w(s) = ∑_{n ≥ 2} w_n s^n`
(`main.tex` lines 4131–4136):
for `η ≠ 0` and double series `h` with `h 0 0 = 0`, `h 1 0 = 0`, and `∀ k ≥ 2, η ^ k ≠ h 0 1`,
there exists a UNIQUE formal power series `w : ℕ → K` with `w 0 = 0`, `w 1 = 0`, and
`w n * η ^ n = seriesSubst h w n` for every `n : ℕ`. -/
theorem formal_invariant_graph_exists_unique {K : Type*} [Field K]
    {η : K} (h : ℕ → ℕ → K)
    (hh00 : h 0 0 = 0) (hh10 : h 1 0 = 0)
    (hnonres : ∀ k : ℕ, 2 ≤ k → η ^ k ≠ h 0 1) :
    ∃! w : ℕ → K, w 0 = 0 ∧ w 1 = 0 ∧ ∀ n : ℕ, w n * η ^ n = seriesSubst h w n := by
  have hcompPow_one : ∀ (u : ℕ → K), u 0 = 0 → ∀ n : ℕ, compPow u 1 n = u n := fun u hu0 n => by
    simp only [compPow]
    rw [Finset.sum_eq_single (n, 0)
      (fun p hp => by
        have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        intro hne
        by_cases hp0 : p.1 = 0
        · rw [hp0, hu0, zero_mul]
        · cases n with
          | zero => omega
          | succ k =>
            have hne2 : p.1 ≠ k + 1 ∨ p.2 ≠ 0 := by
              by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
            have hcp0 : compPow u 0 p.2 = 0 := by
              cases h : p.2 with
              | zero => omega
              | succ j => rfl
            rw [hcp0, mul_zero])
      (fun hnot => absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot)]
    dsimp only
    rw [show compPow u 0 0 = 1 from rfl, mul_one]
  have hcompPow_pos_zero : ∀ (u : ℕ → K), u 0 = 0 → ∀ m ≥ 1, compPow u m 0 = 0 := fun u hu0 m hm => by
    cases m with
    | zero => omega
    | succ m' =>
      simp only [compPow]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h0 : p.1 = 0 ∧ p.2 = 0 := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [h0.1, hu0, zero_mul]
  have hcompPow_dep : ∀ (u v : ℕ → K), u 0 = 0 → v 0 = 0 → u 1 = 0 → v 1 = 0 →
      ∀ (N : ℕ), (∀ k, 2 ≤ k → k < N → u k = v k) →
      ∀ m : ℕ, ∀ r < N, compPow u m r = compPow v m r := by
    intro u v hu0 hv0 hu1 hv1 N huv m
    induction m with
    | zero => intro r _; cases r <;> rfl
    | succ m ih =>
      intro r hr
      by_cases hm0 : m = 0
      · subst hm0
        change ∑ p ∈ Finset.antidiagonal r, u p.1 * compPow u 0 p.2 =
          ∑ p ∈ Finset.antidiagonal r, v p.1 * compPow v 0 p.2
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_sum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
        by_cases hp0 : p.1 = 0
        · rw [hp0, hu0, hv0, zero_mul, zero_mul]
        · by_cases hp1 : p.1 = 1
          · rw [hp1, hu1, hv1, zero_mul, zero_mul]
          · cases hp2 : p.2 with
            | zero => rw [show compPow u 0 0 = 1 from rfl, show compPow v 0 0 = 1 from rfl,
                huv p.1 (by omega) (by omega)]
            | succ j =>
              rw [show compPow u 0 (j + 1) = 0 from rfl, show compPow v 0 (j + 1) = 0 from rfl,
                mul_zero, mul_zero]
      · simp only [compPow]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_sum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
        by_cases hp0 : p.1 = 0
        · rw [hp0, hu0, hv0, zero_mul, zero_mul]
        · by_cases hp1 : p.1 = 1
          · rw [hp1, hu1, hv1, zero_mul, zero_mul]
          · by_cases hp2 : p.2 = 0
            · rw [hp2, hcompPow_pos_zero u hu0 m (by omega), hcompPow_pos_zero v hv0 m (by omega),
                mul_zero, mul_zero]
            · rw [huv p.1 (by omega) (by omega), ih p.2 (by omega)]
  have hcompPow_ge2_dep : ∀ (u v : ℕ → K), u 0 = 0 → v 0 = 0 → u 1 = 0 → v 1 = 0 →
      ∀ (n : ℕ), (∀ k, 2 ≤ k → k < n → u k = v k) →
      ∀ m ≥ 2, ∀ r < n + 1, compPow u m r = compPow v m r := by
    intro u v hu0 hv0 hu1 hv1 n huv m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm r hr
      by_cases hm0 : m = 0
      · subst hm0; omega
      · by_cases hm1 : m = 1
        · subst hm1
          change ∑ p ∈ Finset.antidiagonal r, u p.1 * compPow u 1 p.2 =
            ∑ p ∈ Finset.antidiagonal r, v p.1 * compPow v 1 p.2
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_sum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
          by_cases hp0 : p.1 = 0
          · rw [hp0, hu0, hv0, zero_mul, zero_mul]
          · by_cases hp1 : p.1 = 1
            · rw [hp1, hu1, hv1, zero_mul, zero_mul]
            · by_cases hp2 : p.2 = 0
              · rw [hp2, hcompPow_one u hu0, hcompPow_one v hv0, hu0, hv0, mul_zero, mul_zero]
              · by_cases hp2_1 : p.2 = 1
                · rw [hp2_1, hcompPow_one u hu0, hcompPow_one v hv0, hu1, hv1, mul_zero, mul_zero]
                · rw [hcompPow_one u hu0, hcompPow_one v hv0,
                    huv p.1 (by omega) (by omega), huv p.2 (by omega) (by omega)]
        · simp only [compPow]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_sum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
          by_cases hp0 : p.1 = 0
          · rw [hp0, hu0, hv0, zero_mul, zero_mul]
          · by_cases hp1 : p.1 = 1
            · rw [hp1, hu1, hv1, zero_mul, zero_mul]
            · by_cases hp2 : p.2 = 0
              · rw [hp2, hcompPow_pos_zero u hu0 m (by omega), hcompPow_pos_zero v hv0 m (by omega),
                  mul_zero, mul_zero]
              · rw [huv p.1 (by omega) (by omega), ih (by omega) p.2 (by omega)]
  have hsubst_dep : ∀ (u v : ℕ → K), u 0 = 0 → v 0 = 0 → u 1 = 0 → v 1 = 0 →
      ∀ (N n : ℕ), (∀ k, 2 ≤ k → k < N → u k = v k) → n < N →
      seriesSubst h u n = seriesSubst h v n := by
    intro u v hu0 hv0 hu1 hv1 N n huv hnN
    unfold seriesSubst
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha_lt : a < n + 1 := Finset.mem_range.mp ha
    have hb_lt : b < n + 1 := Finset.mem_range.mp hb
    congr 1
    exact hcompPow_dep u v hu0 hv0 hu1 hv1 N huv b (n - a) (by omega)
  have hsub_split : ∀ (u : ℕ → K), u 0 = 0 → u 1 = 0 → ∀ n : ℕ, 2 ≤ n →
      seriesSubst h u n = seriesSubst h (extendZero u n) n + h 0 1 * u n := fun u hu0 hu1 n hn2 => by
    have hext01 : extendZero u n 0 = 0 ∧ extendZero u n 1 = 0 := by
      exact ⟨by rw [extendZero, ite_eq_left (by omega), hu0],
             by rw [extendZero, ite_eq_left (by omega), hu1]⟩
    unfold seriesSubst
    have hterm : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1),
        h a b * compPow u b (n - a) =
          h a b * compPow (extendZero u n) b (n - a) + if a = 0 ∧ b = 1 then h 0 1 * u n else 0 := by
      intro a ha b hb
      have ha_lt : a < n + 1 := Finset.mem_range.mp ha
      have hb_lt : b < n + 1 := Finset.mem_range.mp hb
      by_cases hab : a = 0 ∧ b = 1
      · rcases hab with ⟨rfl, rfl⟩
        rw [Nat.sub_zero, ite_eq_left ⟨rfl, rfl⟩, hcompPow_one u hu0, hcompPow_one _ hext01.1,
          extendZero, ite_eq_right (by omega), mul_zero, zero_add]
      · rw [ite_eq_right hab, add_zero]
        congr 1
        by_cases hb0 : b = 0
        · subst hb0; cases n - a <;> rfl
        · by_cases hb1 : b = 1
          · subst hb1
            have ha_ne : a ≠ 0 := fun h => hab ⟨h, rfl⟩
            rw [hcompPow_one u hu0, hcompPow_one _ hext01.1, extendZero,
              ite_eq_left (show n - a < n by omega)]
          · exact hcompPow_ge2_dep u (extendZero u n) hu0 hext01.1 hu1 hext01.2 n
              (fun k hk2 hkn => (ite_eq_left hkn).symm) b (by omega) (n - a) (by omega)
    have hsum_inner : ∀ a ∈ Finset.range (n + 1),
        (∑ b ∈ Finset.range (n + 1), h a b * compPow u b (n - a)) =
        (∑ b ∈ Finset.range (n + 1), h a b * compPow (extendZero u n) b (n - a)) +
          if a = 0 then h 0 1 * u n else 0 := fun a ha => by
      have h1 := Finset.sum_congr rfl (fun b hb => hterm a ha b hb)
      rw [h1, Finset.sum_add_distrib]
      congr 1
      by_cases ha0 : a = 0
      · subst ha0
        rw [ite_eq_left rfl, Finset.sum_eq_single 1
          (fun b _ hb1 => ite_eq_right (fun h => hb1 h.2))
          (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot), ite_eq_left ⟨rfl, rfl⟩]
      · rw [ite_eq_right ha0, Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => ha0 h.1)]
    rw [Finset.sum_congr rfl hsum_inner, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ => h 0 1 * u n),
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hwUpTo_01 : ∀ N : ℕ, formalGraphUpTo η h N 0 = 0 ∧ formalGraphUpTo η h N 1 = 0 :=
    formalGraphUpTo_zero_one η h hh00 hh10
  have hwUpTo_eq : ∀ N : ℕ, ∀ n < N, formalGraphUpTo η h N n * η ^ n = seriesSubst h (formalGraphUpTo η h N) n := by
    intro N
    induction N with
    | zero => intro n hn; omega
    | succ N ih =>
      intro n hn
      match N with
      | 0 =>
        have hn0 : n = 0 := by omega
        subst hn0
        simp [formalGraphUpTo, seriesSubst, compPow, hh00]
      | 1 =>
        have hn1 : n = 0 ∨ n = 1 := by omega
        rcases hn1 with rfl | rfl
        · simp [formalGraphUpTo, seriesSubst, compPow, hh00]
        · have hw20 : formalGraphUpTo η h 2 0 = 0 := (hwUpTo_01 2).1
          have hw21 : formalGraphUpTo η h 2 1 = 0 := (hwUpTo_01 2).2
          have hcp_01 : ∀ m : ℕ, compPow (formalGraphUpTo η h 2) m 1 = 0 := fun m => by
            cases m with
            | zero => rfl
            | succ m' =>
              simp only [compPow]
              refine Finset.sum_eq_zero fun p hp => ?_
              have hp_sum : p.1 + p.2 = 1 := Finset.mem_antidiagonal.mp hp
              by_cases hp0 : p.1 = 0
              · rw [hp0, hw20, zero_mul]
              · have hp1 : p.1 = 1 := by omega
                rw [hp1, hw21, zero_mul]
          unfold seriesSubst
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self, zero_add]
          have hcp0 : compPow (formalGraphUpTo η h 2) 0 0 = 1 := rfl
          change formalGraphUpTo η h 2 1 * η ^ 1 =
            h 0 0 * compPow (formalGraphUpTo η h 2) 0 1 +
              h 0 1 * compPow (formalGraphUpTo η h 2) 1 1 +
            (h 1 0 * compPow (formalGraphUpTo η h 2) 0 0 +
              h 1 1 * compPow (formalGraphUpTo η h 2) 1 0)
          symm
          rw [hcp_01 0, hcp_01 1, hcp0,
            hcompPow_pos_zero (formalGraphUpTo η h 2) hw20 1 (by omega), hh00, hh10, hw21]
          ring
      | m + 2 =>
        have hext_def : ∀ (u : ℕ → K) (N k : ℕ), extendZero u N k = if k < N then u k else 0 :=
          fun _ _ _ => rfl
        have hfun_lt : ∀ k < m + 2, formalGraphUpTo η h (m + 2 + 1) k = formalGraphUpTo η h (m + 2) k :=
          fun k hk => by rw [formalGraphUpTo_succ_succ, ite_eq_left hk]
        by_cases hlt : n < m + 2
        · by_cases hn2 : 2 ≤ n
          · have hstep : formalGraphUpTo η h (m + 2 + 1) n = formalGraphUpTo η h (m + 2) n :=
              hfun_lt n hlt
            have hsplit1 := hsub_split (formalGraphUpTo η h (m + 2)) (hwUpTo_01 (m + 2)).1 (hwUpTo_01 (m + 2)).2 n hn2
            have hsplit2 := hsub_split (formalGraphUpTo η h (m + 2 + 1)) (hwUpTo_01 (m + 2 + 1)).1 (hwUpTo_01 (m + 2 + 1)).2 n hn2
            have hext_eq : seriesSubst h (extendZero (formalGraphUpTo η h (m + 2)) n) n =
                seriesSubst h (extendZero (formalGraphUpTo η h (m + 2 + 1)) n) n := by
              refine hsubst_dep _ _ (by simp [hext_def, (hwUpTo_01 (m + 2)).1])
                (by simp [hext_def, (hwUpTo_01 (m + 2 + 1)).1])
                (by simp [hext_def, (hwUpTo_01 (m + 2)).2])
                (by simp [hext_def, (hwUpTo_01 (m + 2 + 1)).2]) (n + 1) n
                (fun k hk2 hkn => by
                  by_cases hkn' : k < n
                  · rw [hext_def, hext_def, ite_eq_left hkn', ite_eq_left hkn', hfun_lt k (by omega)]
                  · rw [hext_def, hext_def, ite_eq_right hkn', ite_eq_right hkn'])
                (Nat.lt_succ_self n)
            rw [hsplit2, hstep, ← hext_eq, ← hsplit1]
            exact ih n hlt
          · have hsub_eq : seriesSubst h (formalGraphUpTo η h (m + 2 + 1)) n =
                seriesSubst h (formalGraphUpTo η h (m + 2)) n :=
              hsubst_dep _ _ (hwUpTo_01 _).1 (hwUpTo_01 _).1 (hwUpTo_01 _).2 (hwUpTo_01 _).2
                (m + 2) n (fun k _ hkm => hfun_lt k hkm) hlt
            rw [hsub_eq, hfun_lt n hlt]
            exact ih n hlt
        · have hneq : n = m + 2 := by omega
          subst hneq
          have hstep : formalGraphUpTo η h (m + 2 + 1) (m + 2) =
              seriesSubst h (extendZero (formalGraphUpTo η h (m + 2)) (m + 2)) (m + 2) / (η ^ (m + 2) - h 0 1) := by
            rw [formalGraphUpTo_succ_succ, ite_eq_right (by omega), ite_eq_left rfl]
          have hsplit := hsub_split (formalGraphUpTo η h (m + 2 + 1)) (hwUpTo_01 (m + 2 + 1)).1 (hwUpTo_01 (m + 2 + 1)).2
            (m + 2) (by omega)
          have hsub_eq : seriesSubst h (extendZero (formalGraphUpTo η h (m + 2 + 1)) (m + 2)) (m + 2) =
              seriesSubst h (extendZero (formalGraphUpTo η h (m + 2)) (m + 2)) (m + 2) := by
            refine hsubst_dep (extendZero (formalGraphUpTo η h (m + 2 + 1)) (m + 2))
              (extendZero (formalGraphUpTo η h (m + 2)) (m + 2))
              (by rw [hext_def, ite_eq_left (by omega)]; exact (hwUpTo_01 (m + 2 + 1)).1)
              (by rw [hext_def, ite_eq_left (by omega)]; exact (hwUpTo_01 (m + 2)).1)
              (by rw [hext_def, ite_eq_left (by omega)]; exact (hwUpTo_01 (m + 2 + 1)).2)
              (by rw [hext_def, ite_eq_left (by omega)]; exact (hwUpTo_01 (m + 2)).2)
              (m + 3) (m + 2)
              (fun k _ hkm => by
                by_cases hkm' : k < m + 2
                · rw [hext_def, hext_def, ite_eq_left hkm', ite_eq_left hkm', hfun_lt k hkm']
                · rw [hext_def, hext_def, ite_eq_right hkm', ite_eq_right hkm'])
              (by omega)
          rw [hsplit, hsub_eq, hstep, mul_comm _ (η ^ (m + 2))]
          have hne : η ^ (m + 2) - h 0 1 ≠ 0 := sub_ne_zero.mpr (hnonres (m + 2) (by omega))
          rw [← mul_div_assoc, mul_comm (η ^ (m + 2)), mul_div_assoc]
          field_simp [hne]
          ring
  let w (n : ℕ) : K := formalGraphUpTo η h (n + 1) n
  have hw0 : w 0 = 0 := (hwUpTo_01 1).1
  have hw1 : w 1 = 0 := (hwUpTo_01 2).2
  have hw_rel : ∀ n : ℕ, w n * η ^ n = seriesSubst h w n := fun n => by
    rcases n with _ | _ | m
    · rw [hw0]; simp [seriesSubst, compPow, hh00]
    · rw [hw1]
      have hcp_01 : ∀ d : ℕ, compPow w d 1 = 0 := fun d => by
        cases d with
        | zero => rfl
        | succ d' =>
          simp only [compPow]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp_sum : p.1 + p.2 = 1 := Finset.mem_antidiagonal.mp hp
          by_cases hp0 : p.1 = 0
          · rw [hp0, hw0, zero_mul]
          · have hp1 : p.1 = 1 := by omega
            rw [hp1, hw1, zero_mul]
      unfold seriesSubst
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self, zero_add]
      symm
      have hcp0 : compPow w 0 0 = 1 := rfl
      rw [hcp_01 0, hcp_01 1, hcp0,
        hcompPow_pos_zero w hw0 1 (by omega), hh00, hh10]
      ring
    · have h1 : formalGraphUpTo η h (m + 3) (m + 2) = w (m + 2) := rfl
      rw [← h1, hwUpTo_eq (m + 3) (m + 2) (Nat.lt_succ_self (m + 2)),
        hsub_split (formalGraphUpTo η h (m + 3)) (hwUpTo_01 (m + 3)).1 (hwUpTo_01 (m + 3)).2 (m + 2) (by omega),
        hsub_split w hw0 hw1 (m + 2) (by omega), h1]
      congr 1
      have hext_def : ∀ (u : ℕ → K) (N j : ℕ), extendZero u N j = if j < N then u j else 0 :=
        fun _ _ _ => rfl
      refine hsubst_dep (extendZero (formalGraphUpTo η h (m + 3)) (m + 2)) (extendZero w (m + 2))
        (by rw [hext_def, ite_eq_left (by omega)]; exact (hwUpTo_01 (m + 3)).1)
        (by rw [hext_def, ite_eq_left (by omega)]; exact hw0)
        (by rw [hext_def, ite_eq_left (by omega)]; exact (hwUpTo_01 (m + 3)).2)
        (by rw [hext_def, ite_eq_left (by omega)]; exact hw1)
        (m + 3) (m + 2)
        (fun k _ hkm => ?_) (by omega)
      by_cases hkm' : k < m + 2
      · rw [hext_def, hext_def, ite_eq_left hkm', ite_eq_left hkm']
        have hle : ∀ d : ℕ, formalGraphUpTo η h (k + 2 + d) k = formalGraphUpTo η h (k + 1) k := fun d => by
          induction d with
          | zero =>
            have hdef := formalGraphUpTo_succ_succ η h (k - 1) k
            have hk_eq : k - 1 + 3 = k + 2 := by omega
            rw [← hk_eq, hdef, ite_eq_left (show k < k - 1 + 2 by omega)]
            congr 1; omega
          | succ d ihd =>
            have hdef := formalGraphUpTo_succ_succ η h (k + d) k
            have hidx : k + 2 + (d + 1) = (k + d) + 3 := by omega
            rw [hidx, hdef, ite_eq_left (show k < (k + d) + 2 by omega)]
            have hk_eq : (k + d) + 2 = k + 2 + d := by omega
            rw [hk_eq]
            exact ihd
        have h := hle (m + 1 - k)
        have heq : k + 2 + (m + 1 - k) = m + 3 := by omega
        rw [heq] at h
        exact h
      · rw [hext_def, hext_def, ite_eq_right hkm', ite_eq_right hkm']
  refine ⟨w, ⟨hw0, hw1, hw_rel⟩, fun u ⟨hu0, hu1, hu_rel⟩ => ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · rw [hu0, hw0]
    · rw [hu1, hw1]
    · have hsub_ext : seriesSubst h (extendZero u (m + 2)) (m + 2) =
          seriesSubst h (extendZero w (m + 2)) (m + 2) := by
        have hext_def : ∀ (v : ℕ → K) (N j : ℕ), extendZero v N j = if j < N then v j else 0 :=
          fun _ _ _ => rfl
        have hext01_u : extendZero u (m + 2) 0 = 0 ∧ extendZero u (m + 2) 1 = 0 :=
          ⟨by rw [hext_def, ite_eq_left (by omega), hu0],
           by rw [hext_def, ite_eq_left (by omega), hu1]⟩
        have hext01_w : extendZero w (m + 2) 0 = 0 ∧ extendZero w (m + 2) 1 = 0 :=
          ⟨by rw [hext_def, ite_eq_left (by omega), hw0],
           by rw [hext_def, ite_eq_left (by omega), hw1]⟩
        refine hsubst_dep (extendZero u (m + 2)) (extendZero w (m + 2))
          hext01_u.1 hext01_w.1 hext01_u.2 hext01_w.2 (m + 3) (m + 2)
          (fun k hk2 hkm => ?_) (by omega)
        by_cases hkm' : k < m + 2
        · rw [hext_def, hext_def, ite_eq_left hkm', ite_eq_left hkm']
          exact ih k hkm'
        · rw [hext_def, hext_def, ite_eq_right hkm', ite_eq_right hkm']
      have hu_s := hsub_split u hu0 hu1 (m + 2) (by omega)
      have hw_s := hsub_split w hw0 hw1 (m + 2) (by omega)
      have hu_eq : u (m + 2) * (η ^ (m + 2) - h 0 1) = seriesSubst h (extendZero u (m + 2)) (m + 2) := by
        linear_combination hu_rel (m + 2) + hu_s
      have hw_eq : w (m + 2) * (η ^ (m + 2) - h 0 1) = seriesSubst h (extendZero w (m + 2)) (m + 2) := by
        linear_combination hw_rel (m + 2) + hw_s
      have hmul : (u (m + 2) - w (m + 2)) * (η ^ (m + 2) - h 0 1) = 0 := by
        linear_combination hu_eq - hw_eq + hsub_ext
      have h0 : u (m + 2) - w (m + 2) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hnonres (m + 2) (by omega)))
      exact sub_eq_zero.mp h0

/-- Truncation error estimate for the invariant graph `t = w(s)` (`main.tex` lines 4137–4144):
if `s_{j + 1} = η * s_j` (`0 < ‖η‖ < 1`, `s_j ≠ 0`), `w_N` is the degree-`N` truncation of
the formal invariant graph (`‖w_N (η * s) - H_N (s, w_N s)‖ ≤ C_N * ‖s‖ ^ (N + 1)`),
the transverse update satisfies `‖t_{j + 1} - H_N (s_j, t_j)‖ ≤ C_err * ‖s_j‖ ^ (N + 2)`
and is `L_j`-Lipschitz in `t` with `L_j ≤ q * ‖η‖ ^ (N + 1)` (`q < 1`) for `j ≥ J₀`,
then there exists `K_N > 0` such that `‖t_j - w_N (s_j)‖ ≤ K_N * ‖s_j‖ ^ (N + 1)` for all `j ≥ J₀`. -/
theorem formal_graph_truncation_error {K : Type*} [NormedField K] [IsUltrametricDist K]
    {η : K} (hη0 : 0 < ‖η‖) (N : ℕ) {C_N C_err q : ℝ} (hCe : 0 ≤ C_err)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (J₀ : ℕ)
    (s t : ℕ → K) (hs0 : s 0 ≠ 0) (hs_rec : ∀ j, s (j + 1) = η * s j)
    (H_N : K → K → K) (w_N : K → K)
    (hHN_lip : ∀ j ≥ J₀, ‖H_N (s j) (t j) - H_N (s j) (w_N (s j))‖ ≤
      q * ‖η‖ ^ (N + 1) * ‖t j - w_N (s j)‖)
    (hgraph_err : ∀ j, ‖w_N (η * s j) - H_N (s j) (w_N (s j))‖ ≤ C_N * ‖s j‖ ^ (N + 1))
    (htrans_err : ∀ j ≥ J₀, ‖t (j + 1) - H_N (s j) (t j)‖ ≤ C_err * ‖s j‖ ^ (N + 2))
    (hs_small : ∀ j ≥ J₀, ‖s j‖ ≤ ‖η‖ ^ (N + 1)) :
    ∃ K_N : ℝ, 0 ≤ K_N ∧ ∀ j ≥ J₀, ‖t j - w_N (s j)‖ ≤ K_N * ‖s j‖ ^ (N + 1) := by
  have hs_ne : ∀ j : ℕ, s j ≠ 0 := fun j => by
    induction j with
    | zero => exact hs0
    | succ j ih =>
      rw [hs_rec j]
      exact mul_ne_zero (norm_pos_iff.mp hη0) ih
  have hs_norm_pos : ∀ j : ℕ, 0 < ‖s j‖ := fun j => norm_pos_iff.mpr (hs_ne j)
  have hηp_pos : 0 < ‖η‖ ^ (N + 1) := pow_pos hη0 (N + 1)
  let B' : ℝ := max C_err (C_N / ‖η‖ ^ (N + 1))
  have hB'_nn : 0 ≤ B' := le_trans hCe (le_max_left _ _)
  let K_N : ℝ := max (‖t J₀ - w_N (s J₀)‖ / ‖s J₀‖ ^ (N + 1)) B'
  have hKN_nn : 0 ≤ K_N := le_trans hB'_nn (le_max_right _ _)
  refine ⟨K_N, hKN_nn, fun j hj => ?_⟩
  rw [← div_le_iff₀ (pow_pos (hs_norm_pos j) (N + 1))]
  induction j, hj using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ j hj ih =>
    rw [hs_rec j, norm_mul, mul_pow]
    have hsplit : t (j + 1) - w_N (η * s j) =
        (t (j + 1) - H_N (s j) (t j)) +
        (H_N (s j) (t j) - H_N (s j) (w_N (s j))) +
        (H_N (s j) (w_N (s j)) - w_N (η * s j)) := by ring
    have hbound : ‖t (j + 1) - w_N (η * s j)‖ ≤ K_N * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) := by
      rw [hsplit]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · calc ‖t (j + 1) - H_N (s j) (t j)‖
              ≤ C_err * ‖s j‖ ^ (N + 2) := htrans_err j hj
            _ = C_err * (‖s j‖ * ‖s j‖ ^ (N + 1)) := by rw [pow_succ']
            _ ≤ C_err * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hs_small j hj) (pow_nonneg (hs_norm_pos j).le _))
                  hCe
            _ ≤ B' * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (mul_nonneg hηp_pos.le (pow_nonneg (hs_norm_pos j).le _))
            _ ≤ K_N * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _)
                  (mul_nonneg hηp_pos.le (pow_nonneg (hs_norm_pos j).le _))
        · calc ‖H_N (s j) (t j) - H_N (s j) (w_N (s j))‖
              ≤ q * ‖η‖ ^ (N + 1) * ‖t j - w_N (s j)‖ := hHN_lip j hj
            _ = ‖η‖ ^ (N + 1) * (q * ‖t j - w_N (s j)‖) := by ring
            _ ≤ ‖η‖ ^ (N + 1) * (q * (K_N * ‖s j‖ ^ (N + 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos (hs_norm_pos j) (N + 1))).mp ih) hq0)
                  hηp_pos.le
            _ = (q * K_N) * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) := by ring
            _ ≤ K_N * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hηp_pos.le (pow_nonneg (hs_norm_pos j).le _))
      · rw [norm_sub_rev]
        calc ‖w_N (η * s j) - H_N (s j) (w_N (s j))‖
            ≤ C_N * ‖s j‖ ^ (N + 1) := hgraph_err j
          _ = (C_N / ‖η‖ ^ (N + 1)) * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) := by
              field_simp [hηp_pos.ne']
          _ ≤ B' * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg hηp_pos.le (pow_nonneg (hs_norm_pos j).le _))
          _ ≤ K_N * (‖η‖ ^ (N + 1) * ‖s j‖ ^ (N + 1)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg hηp_pos.le (pow_nonneg (hs_norm_pos j).le _))
    exact (div_le_iff₀ (mul_pos hηp_pos (pow_pos (hs_norm_pos j) (N + 1)))).mpr hbound

/-- Vanishing of a visited curve equation on the formal invariant graph (`main.tex` lines 4144–4150):
if `P(s, t) = ∑_{d ≤ D} p_d(s) * t^d` vanishes along `(s_j, t_j)` with `s_j ≠ 0` and
`‖t_j - w_N(s_j)‖ ≤ K_N * ‖s_j‖^(N + 1)` for every `N ≥ 2` (for all sufficiently large `j`),
and the formal series `P(s, w(s))` has a nonzero coefficient `c_{k₀} ≠ 0`, then `False`! -/
theorem visited_curve_vanishes_on_formal_graph {K : Type*} [NormedField K] [IsUltrametricDist K]
    {D : ℕ} (p : Fin (D + 1) → Polynomial K) (w : ℕ → K) (hw0 : w 0 = 0)
    (hP0 : (p 0).coeff 0 = 0)
    (s t : ℕ → K) (hs_ne : ∀ j : ℕ, s j ≠ 0)
    (hs_tend : Filter.Tendsto (fun j => ‖s j‖) Filter.atTop (nhds 0))
    (hP_zero : ∀ j : ℕ, ∑ d : Fin (D + 1), (p d).eval (s j) * (t j) ^ d.val = 0)
    (hgraph_approx : ∀ N : ℕ, 2 ≤ N → ∃ (w_N : K → K) (K_N : ℝ) (J_N : ℕ),
      0 ≤ K_N ∧ (∀ x : K, w_N x = ∑ m ∈ Finset.range (N + 1), w m * x ^ m) ∧
      ∀ j ≥ J_N, ‖t j - w_N (s j)‖ ≤ K_N * ‖s j‖ ^ (N + 1))
    (hP_ne : ∃ m : ℕ, ∑ d : Fin (D + 1), ∑ a ∈ Finset.antidiagonal m,
        (p d).coeff a.1 * compPow w d.val a.2 ≠ 0) :
    False := by
  classical
  let c (m : ℕ) : K := ∑ d : Fin (D + 1), ∑ a ∈ Finset.antidiagonal m, (p d).coeff a.1 * compPow w d.val a.2
  have hcompPow_zero_zero : ∀ d : ℕ, compPow w d 0 = if d = 0 then 1 else 0 := fun d => by
    cases d with
    | zero => rfl
    | succ d' =>
      simp only [compPow, Nat.succ_ne_zero, ite_false]
      refine Finset.sum_eq_zero fun a ha => ?_
      have h0 : a.1 = 0 ∧ a.2 = 0 := by have := Finset.mem_antidiagonal.mp ha; omega
      rw [h0.1, hw0, zero_mul]
  have hc0 : c 0 = 0 := by
    dsimp only [c]
    rw [Finset.sum_eq_single (0 : Fin (D + 1))
      (fun d _ hd0 => by
        refine Finset.sum_eq_zero fun a ha => ?_
        have h0 : a.1 = 0 ∧ a.2 = 0 := by have := Finset.mem_antidiagonal.mp ha; omega
        have hd_val : d.val ≠ 0 := fun h => hd0 (Fin.ext h)
        rw [h0.2, hcompPow_zero_zero d.val, ite_eq_right hd_val, mul_zero])
      (fun hnot => absurd (Finset.mem_univ _) hnot)]
    simp [hP0]
  let k₀ : ℕ := Nat.find hP_ne
  have hck₀ : c k₀ ≠ 0 := Nat.find_spec hP_ne
  have hc_lt : ∀ m < k₀, c m = 0 := fun m hm => not_not.mp (Nat.find_min hP_ne hm)
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    exact hck₀ (hk0 ▸ hc0)
  let N : ℕ := k₀ + 2
  obtain ⟨w_N, K_N, J_N, hKN, hw_N_eq, happrox⟩ := hgraph_approx N (by omega)
  let P_wN (x : K) : K := ∑ d : Fin (D + 1), (p d).eval x * (w_N x) ^ d.val
  let Q_st (x y : K) : K := ∑ d : Fin (D + 1), (p d).eval x *
    ∑ m ∈ Finset.range d.val, y ^ m * (w_N x) ^ (d.val - 1 - m)
  have hdiv : ∀ x y : K, (∑ d : Fin (D + 1), (p d).eval x * y ^ d.val) =
      P_wN x + (y - w_N x) * Q_st x y := fun x y => by
    dsimp only [P_wN, Q_st]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    calc (p d).eval x * y ^ d.val
        = (p d).eval x * (w_N x ^ d.val +
            (∑ m ∈ Finset.range d.val, y ^ m * (w_N x) ^ (d.val - 1 - m)) * (y - w_N x)) := by
          rw [geom_sum₂_mul y (w_N x) d.val]; ring
      _ = (p d).eval x * w_N x ^ d.val +
            (y - w_N x) * ((p d).eval x * ∑ m ∈ Finset.range d.val, y ^ m * (w_N x) ^ (d.val - 1 - m)) := by
          ring
  let Q_w : Polynomial K := ∑ m ∈ Finset.range (N + 1), Polynomial.C (w m) * Polynomial.X ^ m
  have hQw_eval : ∀ x : K, Q_w.eval x = w_N x := fun x => by
    rw [hw_N_eq x, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => by simp
  have hQw_coeff : ∀ m : ℕ, Q_w.coeff m = if m < N + 1 then w m else 0 := fun m => by
    dsimp only [Q_w]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < N + 1
    · rw [ite_eq_left hm, Finset.sum_eq_single m
        (fun b _ hbm => ite_eq_right (Ne.symm hbm))
        (fun hnot => absurd (Finset.mem_range.mpr hm) hnot), ite_eq_left rfl]
    · rw [ite_eq_right hm, Finset.sum_eq_zero fun b hb => by
        have hbm : m ≠ b := by have := Finset.mem_range.mp hb; omega
        exact ite_eq_right hbm]
  have hcompPow_eq_coeff : ∀ d m : ℕ, m < N + 1 → compPow w d m = (Q_w ^ d).coeff m := by
    intro d
    induction d with
    | zero =>
      intro m _
      cases m with
      | zero => simp [compPow]
      | succ m => simp [compPow, Polynomial.coeff_one]
    | succ d ih =>
      intro m hm
      simp only [compPow, pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_bij (fun a _ => a.swap)
        (fun a ha => Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp ha))
        (fun a₁ _ a₂ _ h => by ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h])
        (fun b hb => ⟨b.swap, Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hb), Prod.swap_swap b⟩)
        (fun a ha => ?_)
      have ham : a.1 + a.2 = m := Finset.mem_antidiagonal.mp ha
      dsimp only [Prod.swap]
      rw [hQw_coeff a.1, ite_eq_left (by omega), ih a.2 (by omega), mul_comm]
  let QP : Polynomial K := ∑ d : Fin (D + 1), p d * Q_w ^ d.val
  have hQP_eval : ∀ x : K, QP.eval x = P_wN x := fun x => by
    dsimp only [QP, P_wN]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ => by simp [hQw_eval]
  let M : ℕ := max (N + 1) QP.natDegree
  have hPN_split : ∀ x : K, P_wN x = c k₀ * x ^ k₀ +
      (∑ m ∈ Finset.Ico (k₀ + 1) (N + 1), c m * x ^ m) +
      (∑ m ∈ Finset.Ico (N + 1) (M + 1), QP.coeff m * x ^ m) := fun x => by
    rw [← hQP_eval x, Polynomial.eval_eq_sum_range' (n := M + 1) (by omega)]
    have hsplit1 : ∑ m ∈ Finset.range (M + 1), QP.coeff m * x ^ m =
        (∑ m ∈ Finset.range (N + 1), QP.coeff m * x ^ m) +
        (∑ m ∈ Finset.Ico (N + 1) (M + 1), QP.coeff m * x ^ m) := by
      have h1 := (Finset.sum_Ico_consecutive (fun m => QP.coeff m * x ^ m)
        (Nat.zero_le (N + 1)) (show N + 1 ≤ M + 1 by omega)).symm
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at h1
      exact h1
    rw [hsplit1]
    congr 1
    have hsplit_k₀ : ∑ m ∈ Finset.range (N + 1), QP.coeff m * x ^ m =
        (∑ m ∈ Finset.Ico 0 k₀, QP.coeff m * x ^ m) +
        (∑ m ∈ Finset.Ico k₀ (N + 1), QP.coeff m * x ^ m) := by
      have h1 := (Finset.sum_Ico_consecutive (fun m => QP.coeff m * x ^ m)
        (Nat.zero_le k₀) (show k₀ ≤ N + 1 by omega)).symm
      simp only [Nat.Ico_zero_eq_range] at h1
      rw [Nat.Ico_zero_eq_range]
      exact h1
    have hlow0 : ∑ m ∈ Finset.Ico 0 k₀, QP.coeff m * x ^ m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_lt : m < k₀ := (Finset.mem_Ico.mp hm).2
      have hcm : QP.coeff m = c m := by
        dsimp only [QP, c]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hsum : a.1 + a.2 = m := Finset.mem_antidiagonal.mp ha
        rw [hcompPow_eq_coeff d.val a.2 (by omega)]
      rw [hcm, hc_lt m hm_lt, zero_mul]
    rw [hsplit_k₀, hlow0, zero_add, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    congr 1
    congr 1
    · have hcoeff_k₀ : QP.coeff k₀ = c k₀ := by
        dsimp only [QP, c]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hsum : a.1 + a.2 = k₀ := Finset.mem_antidiagonal.mp ha
        rw [hcompPow_eq_coeff d.val a.2 (by omega)]
      rw [hcoeff_k₀]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < N + 1 := (Finset.mem_Ico.mp hm).2
      have hcoeff_m : QP.coeff m = c m := by
        dsimp only [QP, c]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hsum : a.1 + a.2 = m := Finset.mem_antidiagonal.mp ha
        rw [hcompPow_eq_coeff d.val a.2 (by omega)]
      rw [hcoeff_m]
  let C1 : ℝ := (Finset.Ico (k₀ + 1) (N + 1)).sup'
    ⟨k₀ + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ (fun m => ‖c m‖)
  have hC1_nn : 0 ≤ C1 := le_trans (norm_nonneg (c (k₀ + 1)))
    (Finset.le_sup' (f := fun m => ‖c m‖) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
  let C2 : ℝ := max 1 ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun m => ‖QP.coeff m‖))
  have hC2_nn : 0 ≤ C2 := le_trans zero_le_one (le_max_left _ _)
  let C_poly : ℝ := max 1 ((Finset.univ : Finset (Fin (D + 1))).sup' ⟨0, Finset.mem_univ _⟩
    (fun d => ∑ a ∈ Finset.range ((p d).natDegree + 1), ‖(p d).coeff a‖))
  have hCp_nn : 0 ≤ C_poly := le_trans zero_le_one (le_max_left _ _)
  let M_w : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun m => ‖w m‖)
  let B_st : ℝ := max (max 1 K_N) (M_w + 1)
  have hBst_ge1 : 1 ≤ B_st :=
    (le_max_left (1 : ℝ) K_N).trans (le_max_left (max 1 K_N) (M_w + 1))
  have hBst_geK : max 1 K_N ≤ B_st := le_max_left _ _
  have hBst_geM : M_w + 1 ≤ B_st := le_max_right _ _
  have hMw_nn : 0 ≤ M_w := le_trans (norm_nonneg (w 0))
    (Finset.le_sup' (f := fun m => ‖w m‖) (Finset.mem_range.mpr (Nat.succ_pos N)))
  let C_Q : ℝ := C_poly * (D + 1 : ℝ) * B_st ^ D
  have hCQ_nn : 0 ≤ C_Q := by positivity
  have hKCQ_nn : 0 ≤ K_N * C_Q := mul_nonneg hKN hCQ_nn
  let δ : ℝ := min (min 1 (C_Q + 1)) ((‖c k₀‖ / 2) / (K_N * C_Q + C1 + C2 + 1))
  have hδ_pos : 0 < δ := by
    have hck_pos : 0 < ‖c k₀‖ := norm_pos_iff.mpr hck₀
    have hden_pos : 0 < K_N * C_Q + C1 + C2 + 1 := by linarith
    exact lt_min (lt_min zero_lt_one (by linarith)) (div_pos (half_pos hck_pos) hden_pos)
  have hsmall_ev : ∀ᶠ j in Filter.atTop, J_N ≤ j ∧ ‖s j‖ < δ :=
    Filter.Eventually.and (Filter.eventually_ge_atTop J_N)
      (hs_tend.eventually (gt_mem_nhds hδ_pos))
  obtain ⟨j, hjJ, hjs⟩ := hsmall_ev.exists
  have hs_le1 : ‖s j‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hjs ((min_le_left _ _).trans (min_le_left _ _)))
  have hs_tiny : (K_N * C_Q + C1 + C2 + 1) * ‖s j‖ < ‖c k₀‖ / 2 := by
    have hden_pos : 0 < K_N * C_Q + C1 + C2 + 1 := by linarith
    have h1 : ‖s j‖ < (‖c k₀‖ / 2) / (K_N * C_Q + C1 + C2 + 1) := lt_of_lt_of_le hjs (min_le_right _ _)
    have h2 := (lt_div_iff₀ hden_pos).mp h1
    linarith
  have hs_pos : 0 < ‖s j‖ := norm_pos_iff.mpr (hs_ne j)
  have hlead_pos : 0 < ‖c k₀‖ * ‖s j‖ ^ k₀ := mul_pos (norm_pos_iff.mpr hck₀) (pow_pos hs_pos k₀)
  have hmid_lt : ‖∑ m ∈ Finset.Ico (k₀ + 1) (N + 1), c m * (s j) ^ m‖ < ‖c k₀‖ * ‖s j‖ ^ k₀ := by
    refine lt_of_le_of_lt (norm_sum_le_ultra _ ⟨k₀ + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ _) ?_
    refine Finset.sup'_lt_iff ⟨k₀ + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ |>.mpr fun m hm => ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖c m‖ ≤ C1 := Finset.le_sup' (f := fun m => ‖c m‖) hm
    have h2 : ‖s j‖ ^ m ≤ ‖s j‖ ^ (k₀ + 1) := pow_le_pow_of_le_one (norm_nonneg _) hs_le1 (Finset.mem_Ico.mp hm).1
    have h4 : ‖c m‖ ≤ K_N * C_Q + C1 + C2 + 1 := by linarith
    calc ‖c m‖ * ‖s j‖ ^ m
        ≤ (K_N * C_Q + C1 + C2 + 1) * (‖s j‖ ^ k₀ * ‖s j‖) :=
          mul_le_mul h4 (by rw [← pow_succ]; exact h2) (pow_nonneg (norm_nonneg _) _) (by linarith)
      _ = ((K_N * C_Q + C1 + C2 + 1) * ‖s j‖) * ‖s j‖ ^ k₀ := by ring
      _ < (‖c k₀‖ / 2) * ‖s j‖ ^ k₀ := mul_lt_mul_of_pos_right hs_tiny (pow_pos hs_pos k₀)
      _ < ‖c k₀‖ * ‖s j‖ ^ k₀ := by nlinarith
  have htail_lt : ‖∑ m ∈ Finset.Ico (N + 1) (M + 1), QP.coeff m * (s j) ^ m‖ < ‖c k₀‖ * ‖s j‖ ^ k₀ := by
    refine lt_of_le_of_lt (norm_sum_le_ultra _ ⟨N + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ _) ?_
    refine Finset.sup'_lt_iff ⟨N + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ |>.mpr fun m hm => ?_
    rw [norm_mul, norm_pow]
    have hm_ge : N + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_le : m < M + 1 := (Finset.mem_Ico.mp hm).2
    have h1 : ‖QP.coeff m‖ ≤ C2 :=
      (Finset.le_sup' (f := fun m => ‖QP.coeff m‖) (Finset.mem_range.mpr hm_le)).trans (le_max_right _ _)
    have h2 : ‖s j‖ ^ m ≤ ‖s j‖ ^ (k₀ + 1) := pow_le_pow_of_le_one (norm_nonneg _) hs_le1 (by omega)
    have h4 : ‖QP.coeff m‖ ≤ K_N * C_Q + C1 + C2 + 1 := by linarith
    calc ‖QP.coeff m‖ * ‖s j‖ ^ m
        ≤ (K_N * C_Q + C1 + C2 + 1) * (‖s j‖ ^ k₀ * ‖s j‖) :=
          mul_le_mul h4 (by rw [← pow_succ]; exact h2) (pow_nonneg (norm_nonneg _) _) (by linarith)
      _ = ((K_N * C_Q + C1 + C2 + 1) * ‖s j‖) * ‖s j‖ ^ k₀ := by ring
      _ < (‖c k₀‖ / 2) * ‖s j‖ ^ k₀ := mul_lt_mul_of_pos_right hs_tiny (pow_pos hs_pos k₀)
      _ < ‖c k₀‖ * ‖s j‖ ^ k₀ := by nlinarith
  have hQ_lt : ‖(t j - w_N (s j)) * Q_st (s j) (t j)‖ < ‖c k₀‖ * ‖s j‖ ^ k₀ := by
    rw [norm_mul]
    have hw_le : ‖w_N (s j)‖ ≤ B_st := by
      rw [← hQw_eval (s j), Polynomial.eval_eq_sum_range' (n := N + 1) (by
        dsimp only [Q_w]
        have hlt : Q_w.natDegree < N + 1 :=
          (Polynomial.natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (Nat.succ_pos N)).mpr fun m hm => by
            have := Finset.mem_range.mp hm
            exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt this)
        exact hlt)]
      refine (norm_sum_le_ultra _ ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ _).trans
        (Finset.sup'_le _ _ fun m hm => ?_)
      rw [norm_mul, norm_pow, hQw_coeff m, ite_eq_left (Finset.mem_range.mp hm)]
      have hwm : ‖w m‖ ≤ M_w := Finset.le_sup' (f := fun m => ‖w m‖) hm
      calc ‖w m‖ * ‖s j‖ ^ m
          ≤ M_w * 1 := mul_le_mul hwm (pow_le_one₀ (norm_nonneg _) hs_le1) (pow_nonneg (norm_nonneg _) _) hMw_nn
        _ = M_w := mul_one _
        _ ≤ B_st := by linarith
    have ht_le : ‖t j‖ ≤ B_st := by
      have h1 : ‖t j - w_N (s j)‖ ≤ K_N := by
        calc ‖t j - w_N (s j)‖
            ≤ K_N * ‖s j‖ ^ (N + 1) := happrox j hjJ
          _ ≤ K_N * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hs_le1) hKN
          _ = K_N := mul_one _
      have h2 : t j = (t j - w_N (s j)) + w_N (s j) := (sub_add_cancel _ _).symm
      rw [h2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hw_le)
      exact h1.trans ((le_max_right _ _).trans hBst_geK)
    have hQ_le : ‖Q_st (s j) (t j)‖ ≤ C_Q := by
      dsimp only [Q_st]
      refine (norm_sum_le_ultra Finset.univ ⟨0, Finset.mem_univ _⟩ _).trans
        (Finset.sup'_le _ _ fun d _ => ?_)
      rw [norm_mul]
      have hp_le : ‖(p d).eval (s j)‖ ≤ C_poly := by
        rw [Polynomial.eval_eq_sum_range]
        refine (norm_sum_le_ultra _ ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ _).trans
          (Finset.sup'_le _ _ fun a ha => ?_)
        rw [norm_mul, norm_pow]
        have ha1 : ‖(p d).coeff a‖ ≤ C_poly := by
          have hsum_le : ‖(p d).coeff a‖ ≤ ∑ a' ∈ Finset.range ((p d).natDegree + 1), ‖(p d).coeff a'‖ :=
            Finset.single_le_sum (fun a' _ => norm_nonneg ((p d).coeff a')) ha
          exact hsum_le.trans ((Finset.le_sup' (f := fun d' => ∑ a' ∈ Finset.range ((p d').natDegree + 1), ‖(p d').coeff a'‖)
            (Finset.mem_univ d)).trans (le_max_right _ _))
        calc ‖(p d).coeff a‖ * ‖s j‖ ^ a
            ≤ C_poly * 1 := mul_le_mul ha1 (pow_le_one₀ (norm_nonneg _) hs_le1) (pow_nonneg (norm_nonneg _) _) hCp_nn
          _ = C_poly := mul_one _
      have hinner_le : ‖∑ m ∈ Finset.range d.val, (t j) ^ m * (w_N (s j)) ^ (d.val - 1 - m)‖ ≤
          (D + 1 : ℝ) * B_st ^ D := by
        rcases (Finset.range d.val).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty, norm_zero]; positivity
        · refine (norm_sum_le_ultra _ hne _).trans (Finset.sup'_le _ _ fun m hm => ?_)
          have hm_lt : m < d.val := Finset.mem_range.mp hm
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖t j‖ ^ m * ‖w_N (s j)‖ ^ (d.val - 1 - m)
              ≤ B_st ^ m * B_st ^ (d.val - 1 - m) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht_le m)
                  (pow_le_pow_left₀ (norm_nonneg _) hw_le _)
                  (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
            _ = B_st ^ (d.val - 1) := by
                rw [← pow_add]; congr 1; omega
            _ ≤ B_st ^ D :=
                pow_le_pow_right₀ hBst_ge1 (by have := d.isLt; omega)
            _ ≤ (D + 1 : ℝ) * B_st ^ D :=
                le_mul_of_one_le_left (pow_nonneg (by linarith) D)
                  (by linarith [Nat.cast_nonneg (α := ℝ) D])
      calc ‖(p d).eval (s j)‖ * ‖∑ m ∈ Finset.range d.val, (t j) ^ m * (w_N (s j)) ^ (d.val - 1 - m)‖
          ≤ C_poly * ((D + 1 : ℝ) * B_st ^ D) :=
            mul_le_mul hp_le hinner_le (norm_nonneg _) hCp_nn
        _ = C_Q := by ring
    calc ‖t j - w_N (s j)‖ * ‖Q_st (s j) (t j)‖
        ≤ (K_N * ‖s j‖ ^ (N + 1)) * C_Q :=
          mul_le_mul (happrox j hjJ) hQ_le (norm_nonneg _) (mul_nonneg hKN (pow_nonneg hs_pos.le _))
      _ = (K_N * C_Q) * (‖s j‖ ^ k₀ * ‖s j‖ ^ 3) := by
          have : N + 1 = k₀ + 3 := by omega
          rw [this, pow_add]; ring
      _ ≤ (K_N * C_Q + C1 + C2 + 1) * (‖s j‖ ^ k₀ * ‖s j‖) := by
          have h3 : ‖s j‖ ^ 3 ≤ ‖s j‖ := by
            calc ‖s j‖ ^ 3 ≤ ‖s j‖ ^ 1 := pow_le_pow_of_le_one hs_pos.le hs_le1 (by omega)
              _ = ‖s j‖ := pow_one _
          have hkcq : K_N * C_Q ≤ K_N * C_Q + C1 + C2 + 1 := by linarith
          exact mul_le_mul hkcq (mul_le_mul_of_nonneg_left h3 (pow_nonneg hs_pos.le k₀))
            (mul_nonneg (pow_nonneg hs_pos.le k₀) (pow_nonneg hs_pos.le 3)) (by linarith)
      _ = ((K_N * C_Q + C1 + C2 + 1) * ‖s j‖) * ‖s j‖ ^ k₀ := by ring
      _ < (‖c k₀‖ / 2) * ‖s j‖ ^ k₀ := mul_lt_mul_of_pos_right hs_tiny (pow_pos hs_pos k₀)
      _ < ‖c k₀‖ * ‖s j‖ ^ k₀ := by nlinarith
  have h0 := hP_zero j
  rw [hdiv (s j) (t j), hPN_split (s j)] at h0
  have hnorm0 : ‖c k₀ * (s j) ^ k₀‖ < ‖c k₀‖ * ‖s j‖ ^ k₀ := by
    have hre : c k₀ * (s j) ^ k₀ = -(∑ m ∈ Finset.Ico (k₀ + 1) (N + 1), c m * (s j) ^ m) +
        -((∑ m ∈ Finset.Ico (N + 1) (M + 1), QP.coeff m * (s j) ^ m) +
          (t j - w_N (s j)) * Q_st (s j) (t j)) := by
      linear_combination h0
    rw [hre]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_neg]; exact hmid_lt
    · rw [norm_neg]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt htail_lt hQ_lt)
  rw [norm_mul, norm_pow] at hnorm0
  exact lt_irrefl _ hnorm0

/-! ### Part 6: Nilpotent return differential (`main.tex` lines 4152–4162) -/

/-- A nilpotent `2 × 2` differential over ANY field has square zero (`M ^ 2 = 0`). -/
theorem nilpotent_two_sq_eq_zero {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hM : IsNilpotent M) : M ^ 2 = 0 := by
  obtain ⟨d, hd⟩ := hM
  have hdet : M.det = 0 := by
    have h1 : (M ^ d).det = 0 := by rw [hd, Matrix.det_zero]
    rw [Matrix.det_pow] at h1
    exact eq_zero_of_pow_eq_zero h1
  have hch : M ^ 2 = M.trace • M := by
    rw [Matrix.det_fin_two] at hdet
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [sq, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Fin.mk_zero, Fin.mk_one]
    · linear_combination -hdet
    · ring
    · ring
    · linear_combination -hdet
  by_cases hM0 : M = 0
  · rw [hM0, sq, Matrix.mul_zero]
  · have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hM0 (by ext i j; exact hall i j)
    obtain ⟨i, j, hij⟩ := hex
    have hpow : ∀ k : ℕ, 1 ≤ k → M ^ k = M.trace ^ (k - 1) • M := fun k hk => by
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          rw [pow_succ, ih (by omega), Matrix.smul_mul, ← sq, hch, smul_smul,
            show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega, pow_succ]
    have h0 : (M ^ d) i j = 0 := by rw [hd, Matrix.zero_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have h10 : (1 : K) = 0 := by
        have h := congrFun (congrFun hd 0) 0
        simp at h
      exact absurd h10 one_ne_zero
    · rw [hpow d hdpos, Matrix.smul_apply, smul_eq_mul] at h0
      have htr : M.trace = 0 := by
        rcases mul_eq_zero.mp h0 with hpow0 | hMij
        · exact eq_zero_of_pow_eq_zero hpow0
        · exact absurd hMij hij
      rw [hch, htr, zero_smul]

/-- Nilpotent return doubles the minimum vanishing order at each step (`main.tex` lines 4152–4157):
if a sequence of orders `ord : ℕ → ℕ` satisfies `1 ≤ ord 0` and every unramified return step
at least doubles the order (`2 * ord j ≤ ord (j + 1)`), then `2 ^ j ≤ ord j` for all `j : ℕ`. -/
theorem nilpotent_return_doubles_order (ord : ℕ → ℕ)
    (h0 : 1 ≤ ord 0) (hstep : ∀ j : ℕ, 2 * ord j ≤ ord (j + 1)) :
    ∀ j : ℕ, 2 ^ j ≤ ord j := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [pow_succ']
    exact le_trans (Nat.mul_le_mul_left 2 ih) (hstep j)

/-- If after step `M`, every unramified step (`¬ ram j`) at least doubles `ord j`, with `1 ≤ ord M`
and `∀ j ≥ M, ord j ≤ B`, then there exists `j ≥ M` with `ram j` (`main.tex` lines 4157–4162). -/
theorem nilpotent_forces_infinitely_many_ramifications
    (ram : ℕ → Prop) (ord : ℕ → ℕ) (M B : ℕ)
    (hM : 1 ≤ ord M)
    (hstep : ∀ j ≥ M, ¬ ram j → 2 * ord j ≤ ord (j + 1))
    (hbound : ∀ j ≥ M, ord j ≤ B) :
    ∃ j ≥ M, ram j := by
  by_contra hno
  push Not at hno
  have hpow : ∀ k : ℕ, 2 ^ k ≤ ord (M + k) ∧ ord (M + k) ≤ B := fun k => by
    induction k with
    | zero => exact ⟨by simpa using hM, hbound M le_rfl⟩
    | succ k ih =>
      have h1 : ord (M + k + 1) ≤ B := hbound (M + k + 1) (by omega)
      have h2 : 2 ^ (k + 1) ≤ ord (M + k + 1) := by
        rw [pow_succ']
        exact le_trans (Nat.mul_le_mul_left 2 ih.1) (hstep (M + k) (by omega) (hno (M + k) (by omega)))
      exact ⟨h2, h1⟩
  have hle : 2 ^ (B + 1) ≤ B := by
    have h := hpow (B + 1)
    exact le_trans h.1 h.2
  have hgt : B < 2 ^ (B + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ B))
  omega

end DML.ReturnResidueClass
