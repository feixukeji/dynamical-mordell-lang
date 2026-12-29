import TamePurity
import FormalDisc
import EtaleStratum
import PCFSurfaceDML
import DML.Schemes
import DML.Backward
import WittField
import RamifiedReturn
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Local Formal Ball / Disc DML, Automatic Tame Integral Extension, Sequential Compactness,
# and Curve-Visit Extraction for Theorem 1.7 (`th:L`)
-/

noncomputable section

namespace DML.CurveTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order TopologicalSpace
open IsLocalRing

/-! ## Part 1: Gauss-norm integral closedness and automatic tame integral extension -/

section GaussIntegralClosure

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

private local instance : IsDiscreteValuationRing (WittVector p k) :=
  WittVector.isDiscreteValuationRing

omit [Finite k] in
private lemma witt_constantCoeff_p : WittVector.constantCoeff (p : WittVector p k) = 0 := by
  have hp : (p : WittVector p k) = p := rfl
  rw [hp, map_natCast, CharP.cast_eq_zero]

private lemma witt_p_dvd_iff_constantCoeff_eq_zero (w : WittVector p k) :
    (p : WittVector p k) ∣ w ↔ WittVector.constantCoeff w = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [map_mul, witt_constantCoeff_p, zero_mul]
  · intro hw
    have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
    have hunif : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer (R := WittVector p k)
        (p : WittVector p k)).mp hirr
    have hmem : w ∈ maximalIdeal (WittVector p k) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      rcases hu with ⟨v, hv⟩
      have hv0 : WittVector.constantCoeff (v : WittVector p k) ≠ 0 := by
        intro hzero
        have h1 : WittVector.constantCoeff ((v⁻¹ : (WittVector p k)ˣ) : WittVector p k) *
            WittVector.constantCoeff (v : WittVector p k) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        rw [hzero, mul_zero] at h1
        exact zero_ne_one h1
      have hwu : w * (v⁻¹ : (WittVector p k)ˣ) = 1 := by
        rw [← hv, Units.mul_inv]
      have h1 : WittVector.constantCoeff w *
          WittVector.constantCoeff ((v⁻¹ : (WittVector p k)ˣ) : WittVector p k) = 1 := by
        rw [← map_mul, hwu, map_one]
      rw [hw, zero_mul] at h1
      exact zero_ne_one h1
    rw [hunif, Ideal.mem_span_singleton] at hmem
    exact hmem

/-- A multivariate power series over `W(k)` is primitive if at least one coefficient is not
divisible by `p`. -/
def IsPrimitiveMv {N : ℕ} (F : MvPowerSeries (Fin N) (WittVector p k)) : Prop :=
  ∃ α : Fin N →₀ ℕ, ¬ (p : WittVector p k) ∣ MvPowerSeries.coeff α F

/-- A univariate power series over `W(k)` is primitive if at least one coefficient is not
divisible by `p`. -/
def IsPrimitivePs (F : PowerSeries (WittVector p k)) : Prop :=
  ∃ n : ℕ, ¬ (p : WittVector p k) ∣ PowerSeries.coeff n F

private def finsuppDeg {N : ℕ} (α : Fin N →₀ ℕ) : ℕ :=
  α.sum (fun _ n => n)

private lemma finsuppDeg_add {N : ℕ} (α β : Fin N →₀ ℕ) :
    finsuppDeg (α + β) = finsuppDeg α + finsuppDeg β := by
  classical
  unfold finsuppDeg
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; omega

private lemma finsuppDeg_le_of_le {N : ℕ} {α β : Fin N →₀ ℕ} (h : α ≤ β) :
    finsuppDeg α ≤ finsuppDeg β := by
  have hsub : β = α + (β - α) := (add_tsub_cancel_of_le h).symm
  rw [hsub, finsuppDeg_add]
  exact Nat.le_add_right _ _

private lemma finsupp_coord_le_deg {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) :
    α i ≤ finsuppDeg α := by
  classical
  by_cases h0 : α i = 0
  · rw [h0]; exact Nat.zero_le _
  · have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr h0
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem

private lemma finsuppDeg_lt_of_le_of_ne_zero_of_ne {N : ℕ} {β α : Fin N →₀ ℕ}
    (hle : β ≤ α) (hα : α ≠ 0) (hne : β ≠ α) : finsuppDeg β < finsuppDeg α := by
  have _ := hα
  have hsub_pos : finsuppDeg (α - β) ≠ 0 := by
    intro h0
    have hsub0 : α - β = 0 := by
      ext i
      have hi : (α - β) i ≤ finsuppDeg (α - β) := finsupp_coord_le_deg (α - β) i
      rw [h0] at hi
      exact Nat.eq_zero_of_le_zero hi
    exact hne (le_antisymm hle (tsub_eq_zero_iff_le.mp hsub0))
  have hpos : 0 < finsuppDeg (α - β) := Nat.pos_of_ne_zero hsub_pos
  have heq : finsuppDeg α = finsuppDeg β + finsuppDeg (α - β) := by
    rw [← finsuppDeg_add, add_tsub_cancel_of_le hle]
  omega

private def finsuppWeight {N : ℕ} (M : ℕ) (α : Fin N →₀ ℕ) : ℕ :=
  ∑ i : Fin N, α i * M ^ i.val

private lemma finsuppWeight_add {N : ℕ} (M : ℕ) (α β : Fin N →₀ ℕ) :
    finsuppWeight M (α + β) = finsuppWeight M α + finsuppWeight M β := by
  classical
  unfold finsuppWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, Nat.add_mul]

private lemma finsuppWeight_inj_on {N M : ℕ} {α β : Fin N →₀ ℕ}
    (hM : 0 < M) (hα : ∀ i : Fin N, α i < M) (hβ : ∀ i : Fin N, β i < M)
    (heq : finsuppWeight M α = finsuppWeight M β) : α = β := by
  classical
  ext i₀
  have hmain : ∀ r : ℕ, ∀ (hr : r < N), α ⟨r, hr⟩ = β ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      have hsplit : ∀ (γ : Fin N →₀ ℕ),
          (finsuppWeight M γ : ℤ) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < r), (γ i : ℤ) * (M : ℤ) ^ i.val) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => r < i.val), (γ i : ℤ) * (M : ℤ) ^ i.val) +
            (γ ⟨r, hr⟩ : ℤ) * (M : ℤ) ^ r := by
        intro γ
        unfold finsuppWeight
        push_cast
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val = r),
          ← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun i : Fin N => ¬ i.val = r)) (fun i : Fin N => i.val < r)]
        have h1 : Finset.univ.filter (fun i : Fin N => i.val = r) = {⟨r, hr⟩} := by
          ext i; simp [Fin.ext_iff]
        have h2 : (Finset.univ.filter (fun i : Fin N => ¬ i.val = r)).filter
            (fun i : Fin N => i.val < r) =
            Finset.univ.filter (fun i : Fin N => i.val < r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have h3 : (Finset.univ.filter (fun i : Fin N => ¬ i.val = r)).filter
            (fun i : Fin N => ¬ i.val < r) =
            Finset.univ.filter (fun i : Fin N => r < i.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hne, hge⟩; exact lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm hne)
          · intro hlt; exact ⟨ne_of_gt hlt, not_lt.mpr (le_of_lt hlt)⟩
        rw [h1, Finset.sum_singleton, h2, h3]
        ring
      have hint : (finsuppWeight M α : ℤ) = (finsuppWeight M β : ℤ) := by exact_mod_cast heq
      rw [hsplit α, hsplit β] at hint
      have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < r), (α i : ℤ) * (M : ℤ) ^ i.val) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < r), (β i : ℤ) * (M : ℤ) ^ i.val) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i.val < r := (Finset.mem_filter.mp hi).2
        have heqi : α i = β i := ih i.val hlt i.isLt
        rw [heqi]
      have hdvd_a : ((M : ℤ) ^ (r + 1)) ∣
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => r < i.val), (α i : ℤ) * (M : ℤ) ^ i.val := by
        refine Finset.dvd_sum fun i hi => ?_
        have hlt : r + 1 ≤ i.val := Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2
        exact dvd_mul_of_dvd_right (pow_dvd_pow (M : ℤ) hlt) (α i : ℤ)
      have hdvd_b : ((M : ℤ) ^ (r + 1)) ∣
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => r < i.val), (β i : ℤ) * (M : ℤ) ^ i.val := by
        refine Finset.dvd_sum fun i hi => ?_
        have hlt : r + 1 ≤ i.val := Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2
        exact dvd_mul_of_dvd_right (pow_dvd_pow (M : ℤ) hlt) (β i : ℤ)
      have hMr_ne : ((M : ℤ) ^ r) ≠ 0 := pow_ne_zero r (Int.natCast_ne_zero.mpr hM.ne')
      have hdvd_sub : ((M : ℤ) ^ (r + 1)) ∣ (((β ⟨r, hr⟩ : ℤ) - (α ⟨r, hr⟩ : ℤ)) * (M : ℤ) ^ r) := by
        obtain ⟨qa, hqa⟩ := hdvd_a
        obtain ⟨qb, hqb⟩ := hdvd_b
        refine ⟨qa - qb, ?_⟩
        calc ((β ⟨r, hr⟩ : ℤ) - (α ⟨r, hr⟩ : ℤ)) * (M : ℤ) ^ r
            = (∑ i ∈ Finset.univ.filter (fun i : Fin N => r < i.val), (α i : ℤ) * (M : ℤ) ^ i.val) -
              (∑ i ∈ Finset.univ.filter (fun i : Fin N => r < i.val), (β i : ℤ) * (M : ℤ) ^ i.val) := by
              linarith
          _ = (M : ℤ) ^ (r + 1) * qa - (M : ℤ) ^ (r + 1) * qb := by rw [hqa, hqb]
          _ = (M : ℤ) ^ (r + 1) * (qa - qb) := by ring
      have hdvd_diff : (M : ℤ) ∣ ((β ⟨r, hr⟩ : ℤ) - (α ⟨r, hr⟩ : ℤ)) := by
        rw [pow_succ, mul_comm ((β ⟨r, hr⟩ : ℤ) - (α ⟨r, hr⟩ : ℤ)) ((M : ℤ) ^ r)] at hdvd_sub
        exact (mul_dvd_mul_iff_left hMr_ne).mp hdvd_sub
      have hα_lt : (α ⟨r, hr⟩ : ℤ) < (M : ℤ) := by exact_mod_cast hα ⟨r, hr⟩
      have hβ_lt : (β ⟨r, hr⟩ : ℤ) < (M : ℤ) := by exact_mod_cast hβ ⟨r, hr⟩
      have hα_nonneg : (0 : ℤ) ≤ (α ⟨r, hr⟩ : ℤ) := Int.natCast_nonneg _
      have hβ_nonneg : (0 : ℤ) ≤ (β ⟨r, hr⟩ : ℤ) := Int.natCast_nonneg _
      have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      obtain ⟨q, hq⟩ := hdvd_diff
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      have hcast : (α ⟨r, hr⟩ : ℤ) = (β ⟨r, hr⟩ : ℤ) := by linarith
      exact Int.ofNat.inj hcast
  exact hmain i₀.val i₀.isLt

private lemma finsupp_le_iff {N : ℕ} {γ δ : Fin N →₀ ℕ} :
    γ ≤ δ ↔ ∀ i : Fin N, γ i ≤ δ i := by
  constructor
  · intro h i; exact h i
  · intro h i; exact h i

/-- **Gauss's Lemma for multivariate power series over `W(k)`**:
the product of two primitive power series is primitive. -/
theorem isPrimitiveMv_mul {N : ℕ} {F₁ F₂ : MvPowerSeries (Fin N) (WittVector p k)}
    (h₁ : IsPrimitiveMv F₁) (h₂ : IsPrimitiveMv F₂) :
    IsPrimitiveMv (F₁ * F₂) := by
  classical
  have hex_deg : ∀ (F : MvPowerSeries (Fin N) (WittVector p k)), IsPrimitiveMv F →
      ∃ d : ℕ, ∃ α : Fin N →₀ ℕ, finsuppDeg α = d ∧
        ¬ (p : WittVector p k) ∣ MvPowerSeries.coeff α F := fun F ⟨α, hα⟩ =>
    ⟨finsuppDeg α, α, rfl, hα⟩
  set d₁ := Nat.find (hex_deg F₁ h₁)
  set d₂ := Nat.find (hex_deg F₂ h₂)
  obtain ⟨α₁, hα₁_deg, hα₁_nd⟩ := Nat.find_spec (hex_deg F₁ h₁)
  obtain ⟨α₂, hα₂_deg, hα₂_nd⟩ := Nat.find_spec (hex_deg F₂ h₂)
  have hmin_deg₁ : ∀ β : Fin N →₀ ℕ, finsuppDeg β < d₁ →
      (p : WittVector p k) ∣ MvPowerSeries.coeff β F₁ := fun β hβ => by
    by_contra hnd
    exact Nat.find_min (hex_deg F₁ h₁) hβ ⟨β, rfl, hnd⟩
  have hmin_deg₂ : ∀ β : Fin N →₀ ℕ, finsuppDeg β < d₂ →
      (p : WittVector p k) ∣ MvPowerSeries.coeff β F₂ := fun β hβ => by
    by_contra hnd
    exact Nat.find_min (hex_deg F₂ h₂) hβ ⟨β, rfl, hnd⟩
  let M : ℕ := d₁ + d₂ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hex_w : ∀ (F : MvPowerSeries (Fin N) (WittVector p k)) (d : ℕ),
      (∃ α : Fin N →₀ ℕ, finsuppDeg α = d ∧ ¬ (p : WittVector p k) ∣ MvPowerSeries.coeff α F) →
      ∃ β : Fin N →₀ ℕ, finsuppDeg β = d ∧
        ¬ (p : WittVector p k) ∣ MvPowerSeries.coeff β F ∧
        ∀ γ : Fin N →₀ ℕ, finsuppDeg γ = d →
          ¬ (p : WittVector p k) ∣ MvPowerSeries.coeff γ F →
          finsuppWeight M β ≤ finsuppWeight M γ := by
    intro F d hne
    have hP : ∃ w : ℕ, ∃ β : Fin N →₀ ℕ, finsuppDeg β = d ∧
        ¬ (p : WittVector p k) ∣ MvPowerSeries.coeff β F ∧ finsuppWeight M β = w := by
      obtain ⟨α, hd, hnd⟩ := hne
      exact ⟨finsuppWeight M α, α, hd, hnd, rfl⟩
    obtain ⟨β₀, hβ₀_d, hβ₀_nd, hβ₀_w⟩ := Nat.find_spec hP
    refine ⟨β₀, hβ₀_d, hβ₀_nd, fun γ hγ_d hγ_nd => ?_⟩
    rw [hβ₀_w]
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hP hlt ⟨γ, hγ_d, hγ_nd, rfl⟩
  obtain ⟨β₁, hβ₁_d, hβ₁_nd, hβ₁_min⟩ := hex_w F₁ d₁ ⟨α₁, hα₁_deg, hα₁_nd⟩
  obtain ⟨β₂, hβ₂_d, hβ₂_nd, hβ₂_min⟩ := hex_w F₂ d₂ ⟨α₂, hα₂_deg, hα₂_nd⟩
  refine ⟨β₁ + β₂, ?_⟩
  intro hdvd
  rw [witt_p_dvd_iff_constantCoeff_eq_zero, MvPowerSeries.coeff_mul] at hdvd
  have hmem_pair : (β₁, β₂) ∈ Finset.HasAntidiagonal.antidiagonal (β₁ + β₂) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmem_pair, map_add] at hdvd
  have hsum_zero :
      WittVector.constantCoeff
        (∑ γ ∈ (Finset.HasAntidiagonal.antidiagonal (β₁ + β₂)).erase (β₁, β₂),
          MvPowerSeries.coeff γ.1 F₁ * MvPowerSeries.coeff γ.2 F₂) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hγ_ne : γ ≠ (β₁, β₂) := (Finset.mem_erase.mp hγ).1
    have hγ_sum : γ.1 + γ.2 = β₁ + β₂ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hγ).2
    have hdeg_sum : finsuppDeg γ.1 + finsuppDeg γ.2 = d₁ + d₂ := by
      rw [← finsuppDeg_add, hγ_sum, finsuppDeg_add, hβ₁_d, hβ₂_d]
    by_cases hlt1 : finsuppDeg γ.1 < d₁
    · rw [map_mul, (witt_p_dvd_iff_constantCoeff_eq_zero _).mp (hmin_deg₁ γ.1 hlt1), zero_mul]
    · by_cases hgt1 : d₁ < finsuppDeg γ.1
      · have hlt2 : finsuppDeg γ.2 < d₂ := by omega
        rw [map_mul, (witt_p_dvd_iff_constantCoeff_eq_zero _).mp (hmin_deg₂ γ.2 hlt2), mul_zero]
      · have hd1 : finsuppDeg γ.1 = d₁ := by omega
        have hd2 : finsuppDeg γ.2 = d₂ := by omega
        have hγ1_lt : ∀ i : Fin N, γ.1 i < M := fun i =>
          lt_of_le_of_lt (finsupp_coord_le_deg γ.1 i) (by rw [hd1]; omega)
        have hγ2_lt : ∀ i : Fin N, γ.2 i < M := fun i =>
          lt_of_le_of_lt (finsupp_coord_le_deg γ.2 i) (by rw [hd2]; omega)
        have hβ1_lt : ∀ i : Fin N, β₁ i < M := fun i =>
          lt_of_le_of_lt (finsupp_coord_le_deg β₁ i) (by rw [hβ₁_d]; omega)
        have hβ2_lt : ∀ i : Fin N, β₂ i < M := fun i =>
          lt_of_le_of_lt (finsupp_coord_le_deg β₂ i) (by rw [hβ₂_d]; omega)
        by_cases hc1 : (p : WittVector p k) ∣ MvPowerSeries.coeff γ.1 F₁
        · rw [map_mul, (witt_p_dvd_iff_constantCoeff_eq_zero _).mp hc1, zero_mul]
        · by_cases hc2 : (p : WittVector p k) ∣ MvPowerSeries.coeff γ.2 F₂
          · rw [map_mul, (witt_p_dvd_iff_constantCoeff_eq_zero _).mp hc2, mul_zero]
          · exfalso
            have hw1_ge : finsuppWeight M β₁ ≤ finsuppWeight M γ.1 := hβ₁_min γ.1 hd1 hc1
            have hw2_ge : finsuppWeight M β₂ ≤ finsuppWeight M γ.2 := hβ₂_min γ.2 hd2 hc2
            have hw_eq : finsuppWeight M γ.1 + finsuppWeight M γ.2 =
                finsuppWeight M β₁ + finsuppWeight M β₂ := by
              rw [← finsuppWeight_add, ← finsuppWeight_add, hγ_sum]
            have hw1_eq : finsuppWeight M γ.1 = finsuppWeight M β₁ := by omega
            have hw2_eq : finsuppWeight M γ.2 = finsuppWeight M β₂ := by omega
            have heq1 : γ.1 = β₁ := finsuppWeight_inj_on hM_pos hγ1_lt hβ1_lt hw1_eq
            have heq2 : γ.2 = β₂ := finsuppWeight_inj_on hM_pos hγ2_lt hβ2_lt hw2_eq
            exact hγ_ne (Prod.ext heq1 heq2)
  rw [hsum_zero, add_zero, map_mul] at hdvd
  have h1 := (witt_p_dvd_iff_constantCoeff_eq_zero _).not.mp hβ₁_nd
  have h2 := (witt_p_dvd_iff_constantCoeff_eq_zero _).not.mp hβ₂_nd
  exact mul_ne_zero h1 h2 hdvd

private lemma isPrimitiveMv_pow {N : ℕ} {F : MvPowerSeries (Fin N) (WittVector p k)}
    (hF : IsPrimitiveMv F) : ∀ n : ℕ, IsPrimitiveMv (F ^ n)
  | 0 => ⟨0, by
      rw [pow_zero, MvPowerSeries.coeff_one]
      simp only [↓reduceIte]
      intro hdvd
      have h1 := (witt_p_dvd_iff_constantCoeff_eq_zero _).mp hdvd
      rw [map_one] at h1
      exact one_ne_zero h1⟩
  | n + 1 => by
      rw [pow_succ]
      exact isPrimitiveMv_mul (isPrimitiveMv_pow hF n) hF

/-- **Gauss's Lemma for univariate power series over `W(k)`**:
the product of two primitive power series is primitive. -/
theorem isPrimitivePs_mul {F₁ F₂ : PowerSeries (WittVector p k)}
    (h₁ : IsPrimitivePs F₁) (h₂ : IsPrimitivePs F₂) :
    IsPrimitivePs (F₁ * F₂) := by
  classical
  have hex₁ : ∃ d : ℕ, ¬ (p : WittVector p k) ∣ PowerSeries.coeff d F₁ := h₁
  have hex₂ : ∃ d : ℕ, ¬ (p : WittVector p k) ∣ PowerSeries.coeff d F₂ := h₂
  set d₁ := Nat.find hex₁
  set d₂ := Nat.find hex₂
  have hd₁ : ¬ (p : WittVector p k) ∣ PowerSeries.coeff d₁ F₁ := Nat.find_spec hex₁
  have hd₂ : ¬ (p : WittVector p k) ∣ PowerSeries.coeff d₂ F₂ := Nat.find_spec hex₂
  have hmin₁ : ∀ m < d₁, (p : WittVector p k) ∣ PowerSeries.coeff m F₁ := fun m hm => by
    by_contra hnd; exact Nat.find_min hex₁ hm hnd
  have hmin₂ : ∀ m < d₂, (p : WittVector p k) ∣ PowerSeries.coeff m F₂ := fun m hm => by
    by_contra hnd; exact Nat.find_min hex₂ hm hnd
  refine ⟨d₁ + d₂, ?_⟩
  intro hdvd
  rw [witt_p_dvd_iff_constantCoeff_eq_zero, PowerSeries.coeff_mul, map_sum] at hdvd
  have hmem : (d₁, d₂) ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmem] at hdvd
  have hsum0 :
      ∑ γ ∈ (Finset.HasAntidiagonal.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
        WittVector.constantCoeff (PowerSeries.coeff γ.1 F₁ * PowerSeries.coeff γ.2 F₂) = 0 := by
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hγ_ne : γ ≠ (d₁, d₂) := (Finset.mem_erase.mp hγ).1
    have hγ_sum : γ.1 + γ.2 = d₁ + d₂ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hγ).2
    by_cases hlt1 : γ.1 < d₁
    · rw [map_mul, (witt_p_dvd_iff_constantCoeff_eq_zero _).mp (hmin₁ γ.1 hlt1), zero_mul]
    · by_cases hgt1 : d₁ < γ.1
      · have hlt2 : γ.2 < d₂ := by omega
        rw [map_mul, (witt_p_dvd_iff_constantCoeff_eq_zero _).mp (hmin₂ γ.2 hlt2), mul_zero]
      · exfalso
        have heq1 : γ.1 = d₁ := by omega
        have heq2 : γ.2 = d₂ := by omega
        exact hγ_ne (Prod.ext heq1 heq2)
  rw [hsum0, add_zero, map_mul] at hdvd
  have h1 := (witt_p_dvd_iff_constantCoeff_eq_zero _).not.mp hd₁
  have h2 := (witt_p_dvd_iff_constantCoeff_eq_zero _).not.mp hd₂
  exact mul_ne_zero h1 h2 hdvd

private lemma isPrimitivePs_pow {F : PowerSeries (WittVector p k)} (hF : IsPrimitivePs F) :
    ∀ n : ℕ, IsPrimitivePs (F ^ n)
  | 0 => ⟨0, by
      rw [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_one]
      intro hdvd
      have h1 := (witt_p_dvd_iff_constantCoeff_eq_zero _).mp hdvd
      rw [map_one] at h1
      exact one_ne_zero h1⟩
  | n + 1 => by
      rw [pow_succ]
      exact isPrimitivePs_mul (isPrimitivePs_pow hF n) hF

omit [Finite k] [CharP k p] in
private lemma exists_smul_C_p_eq_of_forall_dvd {N : ℕ}
    {F : MvPowerSeries (Fin N) (WittVector p k)}
    (h : ∀ α : Fin N →₀ ℕ, (p : WittVector p k) ∣ MvPowerSeries.coeff α F) :
    ∃ G : MvPowerSeries (Fin N) (WittVector p k), F = MvPowerSeries.C (p : WittVector p k) * G := by
  choose g hg using h
  let G : MvPowerSeries (Fin N) (WittVector p k) := fun α => g α
  refine ⟨G, ?_⟩
  refine MvPowerSeries.ext fun α => ?_
  rw [MvPowerSeries.coeff_C_mul]
  exact hg α

/-- **Gauss-norm integral closedness of `W(k)[[u₁, …, u_N]]` in `W(k)[[u₁, …, u_N]][1/p]`**
(for EVERY dimension `N : ℕ`): every element of `Localization.Away (p : W(k)[[u₁, …, u_N]])`
that is integral over `W(k)[[u₁, …, u_N]]` already lies in the image of `W(k)[[u₁, …, u_N]]`. -/
theorem witt_mvPowerSeries_isIntegrallyClosed_away_p {N : ℕ}
    (x : Localization.Away (p : MvPowerSeries (Fin N) (WittVector p k)))
    (hint : IsIntegral (MvPowerSeries (Fin N) (WittVector p k)) x) :
    x ∈ Set.range (algebraMap (MvPowerSeries (Fin N) (WittVector p k))
      (Localization.Away (p : MvPowerSeries (Fin N) (WittVector p k)))) := by
  classical
  set A := MvPowerSeries (Fin N) (WittVector p k)
  have hpA_ne : (p : A) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPowerSeries.constantCoeff (σ := Fin N)) h0
    have hC : (p : A) = MvPowerSeries.C (σ := Fin N) (p : WittVector p k) := rfl
    rw [hC, MvPowerSeries.constantCoeff_C, map_zero] at h1
    have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
    exact hirr.ne_zero h1
  have hloc_inj : Function.Injective (algebraMap A (Localization.Away (p : A))) :=
    IsLocalization.injective (Localization.Away (p : A))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hpA_ne)
  have hex : ∃ m : ℕ, ∃ F : A, x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ m) =
      algebraMap A (Localization.Away (p : A)) F := by
    obtain ⟨⟨F, ⟨_, n, rfl⟩⟩, hEq⟩ := IsLocalization.surj (Submonoid.powers (p : A)) x
    exact ⟨n, F, hEq⟩
  set m := Nat.find hex
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  by_cases hm0 : m = 0
  · refine ⟨F, ?_⟩
    have hm0' : Nat.find hex = 0 := hm0
    rw [hm0', pow_zero, map_one, mul_one] at hF
    exact hF.symm
  · exfalso
    have hprim : IsPrimitiveMv F := by
      by_contra hnp
      have hnp' : ∀ α : Fin N →₀ ℕ, (p : WittVector p k) ∣ MvPowerSeries.coeff α F := by
        intro α; by_contra h; exact hnp ⟨α, h⟩
      obtain ⟨G, hFG⟩ := exists_smul_C_p_eq_of_forall_dvd hnp'
      have hFG_loc : algebraMap A (Localization.Away (p : A)) F =
          algebraMap A (Localization.Away (p : A)) (p : A) *
            algebraMap A (Localization.Away (p : A)) G := by
        rw [hFG, map_mul]; rfl
      have hm_eq : (p : A) ^ m = (p : A) * (p : A) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
      have hmul' : algebraMap A (Localization.Away (p : A)) (p : A) *
          (x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m - 1))) =
          algebraMap A (Localization.Away (p : A)) (p : A) *
            algebraMap A (Localization.Away (p : A)) G := by
        calc algebraMap A (Localization.Away (p : A)) (p : A) *
                (x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m - 1)))
            = x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ m) := by
              rw [← mul_assoc, mul_comm (algebraMap A (Localization.Away (p : A)) (p : A)) x,
                mul_assoc, ← map_mul, ← hm_eq]
          _ = algebraMap A (Localization.Away (p : A)) F := hF
          _ = algebraMap A (Localization.Away (p : A)) (p : A) *
                algebraMap A (Localization.Away (p : A)) G := hFG_loc
      have hpL_ne : algebraMap A (Localization.Away (p : A)) (p : A) ≠ 0 := fun h0 =>
        hpA_ne (hloc_inj (h0.trans (map_zero _).symm))
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
        ⟨G, mul_left_cancel₀ hpL_ne hmul'⟩
    obtain ⟨Qpoly, hQdeg, hQmon⟩ := hint
    set n := Qpoly.natDegree
    have hQsum : x ^ n + ∑ i ∈ Finset.range n,
        algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hQdeg.coeff_natDegree,
        map_one, one_mul, add_comm] at hQmon
      exact hQmon
    have hpow_n : algebraMap A (Localization.Away (p : A)) (F ^ n) =
        x ^ n * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) := by
      rw [map_pow, map_pow, ← hF, mul_pow, ← map_pow, ← map_pow, ← pow_mul]
    have hterm : ∀ i ∈ Finset.range n,
        algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i) =
          (algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i) *
            algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) := by
      intro i hi
      have hFi : algebraMap A (Localization.Away (p : A)) (F ^ i) =
          x ^ i * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * i)) := by
        rw [map_pow, map_pow, ← hF, mul_pow, ← map_pow, ← map_pow, ← pow_mul]
      rw [map_mul, map_mul, hFi]
      have hle : i ≤ n := le_of_lt (Finset.mem_range.mp hi)
      calc algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i))) *
              algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) *
              (x ^ i * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * i)))
          = algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i *
              (algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i))) *
                algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * i))) := by ring
        _ = algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i *
              algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) := by
            rw [← map_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hle]
    have hsum_F : algebraMap A (Localization.Away (p : A)) (F ^ n) =
        -(∑ i ∈ Finset.range n,
          algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i)) := by
      have h1 : (x ^ n + ∑ i ∈ Finset.range n,
          algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i) *
          algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) = 0 := by
        rw [hQsum, zero_mul]
      rw [add_mul, Finset.sum_mul, ← hpow_n] at h1
      have h2 : ∑ i ∈ Finset.range n, algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i *
          algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) =
          ∑ i ∈ Finset.range n,
            algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i) :=
        Finset.sum_congr rfl fun i hi => (hterm i hi).symm
      rw [h2] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hFn_eq : F ^ n = -(∑ i ∈ Finset.range n,
        (p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i) :=
      hloc_inj (by rw [map_neg, map_sum]; exact hsum_F)
    have hsum_dvd : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ m * (n - i)) →
        (p : A) ∣ ∑ i ∈ s, (p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have ha1 : 1 ≤ m * (n - a) := hs a (Finset.mem_insert_self a s)
        have hd1 : (p : A) ∣ (p : A) ^ (m * (n - a)) :=
          dvd_pow (dvd_refl _) (by omega)
        have hd2 : (p : A) ∣ ∑ i ∈ s, (p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i :=
          ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 _) _) hd2
    have hp_dvd_Fn : (p : A) ∣ F ^ n := by
      rw [hFn_eq]
      exact dvd_neg.mpr (hsum_dvd (Finset.range n) fun i hi =>
        Nat.mul_pos (Nat.pos_of_ne_zero hm0) (by have := Finset.mem_range.mp hi; omega))
    obtain ⟨Q, hQ⟩ := hp_dvd_Fn
    obtain ⟨α, hα⟩ := isPrimitiveMv_pow hprim n
    refine hα ⟨MvPowerSeries.coeff α Q, ?_⟩
    rw [hQ, show (p : A) = MvPowerSeries.C (p : WittVector p k) from rfl, MvPowerSeries.coeff_C_mul]

/-- **1D `PowerSeries` specialization** of Gauss-norm integral closedness. -/
theorem witt_powerSeries_isIntegrallyClosed_away_p
    (x : Localization.Away (p : PowerSeries (WittVector p k)))
    (hint : IsIntegral (PowerSeries (WittVector p k)) x) :
    x ∈ Set.range (algebraMap (PowerSeries (WittVector p k))
      (Localization.Away (p : PowerSeries (WittVector p k)))) := by
  classical
  set A := PowerSeries (WittVector p k)
  have hpA_ne : (p : A) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.constantCoeff (R := WittVector p k)) h0
    have hC : (p : A) = PowerSeries.C (p : WittVector p k) := rfl
    rw [hC, PowerSeries.constantCoeff_C, map_zero] at h1
    have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
    exact hirr.ne_zero h1
  have hloc_inj : Function.Injective (algebraMap A (Localization.Away (p : A))) :=
    IsLocalization.injective (Localization.Away (p : A))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hpA_ne)
  have hex : ∃ m : ℕ, ∃ F : A, x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ m) =
      algebraMap A (Localization.Away (p : A)) F := by
    obtain ⟨⟨F, ⟨_, n, rfl⟩⟩, hEq⟩ := IsLocalization.surj (Submonoid.powers (p : A)) x
    exact ⟨n, F, hEq⟩
  set m := Nat.find hex
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  by_cases hm0 : m = 0
  · refine ⟨F, ?_⟩
    have hm0' : Nat.find hex = 0 := hm0
    rw [hm0', pow_zero, map_one, mul_one] at hF
    exact hF.symm
  · exfalso
    have hprim : IsPrimitivePs F := by
      by_contra hnp
      have hnp' : ∀ j : ℕ, (p : WittVector p k) ∣ PowerSeries.coeff j F := by
        intro j; by_contra h; exact hnp ⟨j, h⟩
      choose g hg using hnp'
      let G : A := PowerSeries.mk g
      have hFG : F = (p : A) * G := by
        refine PowerSeries.ext fun j => ?_
        rw [show (p : A) = PowerSeries.C (p : WittVector p k) from rfl, PowerSeries.coeff_C_mul]
        exact (hg j).trans (by simp [G])
      have hFG_loc : algebraMap A (Localization.Away (p : A)) F =
          algebraMap A (Localization.Away (p : A)) (p : A) *
            algebraMap A (Localization.Away (p : A)) G := by
        rw [hFG, map_mul]
      have hmul : algebraMap A (Localization.Away (p : A)) (p : A) *
          (x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m - 1))) =
          algebraMap A (Localization.Away (p : A)) (p : A) *
            algebraMap A (Localization.Away (p : A)) G := by
        calc algebraMap A (Localization.Away (p : A)) (p : A) *
                (x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m - 1)))
            = x * algebraMap A (Localization.Away (p : A)) ((p : A) ^ m) := by
              rw [← mul_assoc, mul_comm (algebraMap A (Localization.Away (p : A)) (p : A)) x,
                mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
          _ = algebraMap A (Localization.Away (p : A)) F := hF
          _ = algebraMap A (Localization.Away (p : A)) (p : A) *
                algebraMap A (Localization.Away (p : A)) G := hFG_loc
      have hpL_ne : algebraMap A (Localization.Away (p : A)) (p : A) ≠ 0 := fun h0 =>
        hpA_ne (hloc_inj (h0.trans (map_zero _).symm))
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
        ⟨G, mul_left_cancel₀ hpL_ne hmul⟩
    obtain ⟨Qpoly, hQdeg, hQmon⟩ := hint
    set n := Qpoly.natDegree
    have hQsum : x ^ n + ∑ i ∈ Finset.range n,
        algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hQdeg.coeff_natDegree,
        map_one, one_mul, add_comm] at hQmon
      exact hQmon
    have hpow_n : algebraMap A (Localization.Away (p : A)) (F ^ n) =
        x ^ n * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) := by
      rw [map_pow, map_pow, ← hF, mul_pow, ← map_pow, ← map_pow, ← pow_mul]
    have hterm : ∀ i ∈ Finset.range n,
        algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i) =
          (algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i) *
            algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) := by
      intro i hi
      have hFi : algebraMap A (Localization.Away (p : A)) (F ^ i) =
          x ^ i * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * i)) := by
        rw [map_pow, map_pow, ← hF, mul_pow, ← map_pow, ← map_pow, ← pow_mul]
      rw [map_mul, map_mul, hFi]
      have hle : i ≤ n := le_of_lt (Finset.mem_range.mp hi)
      calc algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i))) *
              algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) *
              (x ^ i * algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * i)))
          = algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i *
              (algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i))) *
                algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * i))) := by ring
        _ = algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i *
              algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) := by
            rw [← map_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hle]
    have hsum_F : algebraMap A (Localization.Away (p : A)) (F ^ n) =
        -(∑ i ∈ Finset.range n,
          algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i)) := by
      have h1 : (x ^ n + ∑ i ∈ Finset.range n,
          algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i) *
          algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) = 0 := by
        rw [hQsum, zero_mul]
      rw [add_mul, Finset.sum_mul, ← hpow_n] at h1
      have h2 : ∑ i ∈ Finset.range n, algebraMap A (Localization.Away (p : A)) (Qpoly.coeff i) * x ^ i *
          algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * n)) =
          ∑ i ∈ Finset.range n,
            algebraMap A (Localization.Away (p : A)) ((p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i) :=
        Finset.sum_congr rfl fun i hi => (hterm i hi).symm
      rw [h2] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hFn_eq : F ^ n = -(∑ i ∈ Finset.range n,
        (p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i) :=
      hloc_inj (by rw [map_neg, map_sum]; exact hsum_F)
    have hsum_dvd : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ m * (n - i)) →
        (p : A) ∣ ∑ i ∈ s, (p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have ha1 : 1 ≤ m * (n - a) := hs a (Finset.mem_insert_self a s)
        have hd1 : (p : A) ∣ (p : A) ^ (m * (n - a)) :=
          dvd_pow (dvd_refl _) (by omega)
        have hd2 : (p : A) ∣ ∑ i ∈ s, (p : A) ^ (m * (n - i)) * Qpoly.coeff i * F ^ i :=
          ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 _) _) hd2
    have hp_dvd_Fn : (p : A) ∣ F ^ n := by
      rw [hFn_eq]
      exact dvd_neg.mpr (hsum_dvd (Finset.range n) fun i hi =>
        Nat.mul_pos (Nat.pos_of_ne_zero hm0) (by have := Finset.mem_range.mp hi; omega))
    obtain ⟨Q, hQ⟩ := hp_dvd_Fn
    obtain ⟨j, hj⟩ := isPrimitivePs_pow hprim n
    refine hj ⟨PowerSeries.coeff j Q, ?_⟩
    rw [hQ, show (p : A) = PowerSeries.C (p : WittVector p k) from rfl, PowerSeries.coeff_C_mul]

/-- Denominator scaling predicate on `L = FractionRing (WittVector p k)`:
`InWittScale m c` means `(p : L) ^ m * c ∈ range (algebraMap W L)`. -/
def InWittScale (m : ℕ) (c : FractionRing (WittVector p k)) : Prop :=
  ∃ w : WittVector p k,
    (p : FractionRing (WittVector p k)) ^ m * c =
      algebraMap (WittVector p k) (FractionRing (WittVector p k)) w

private lemma witt_exists_unit_mul_pow_p {w : WittVector p k} (hw : w ≠ 0) :
    ∃ (a : ℕ) (u : (WittVector p k)ˣ), w = (u : WittVector p k) * (p : WittVector p k) ^ a :=
  IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw (WittVector.irreducible p)

omit [Finite k] [CharP k p] in
lemma inWittScale_of_mem_witt (w : WittVector p k) :
    InWittScale 0 (algebraMap (WittVector p k) (FractionRing (WittVector p k)) w) :=
  ⟨w, by simp⟩

lemma inWittScale_exists (c : FractionRing (WittVector p k)) : ∃ m : ℕ, InWittScale m c := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (WittVector p k)) c
  have hb_ne : (b : WittVector p k) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  obtain ⟨m, u, hbm⟩ := witt_exists_unit_mul_pow_p hb_ne
  refine ⟨m, ⟨a * ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k), ?_⟩⟩
  have h1 : algebraMap (WittVector p k) (FractionRing (WittVector p k)) (b : WittVector p k) *
      algebraMap (WittVector p k) (FractionRing (WittVector p k)) ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) =
      algebraMap (WittVector p k) (FractionRing (WittVector p k)) ((p : WittVector p k) ^ m) := by
    rw [← map_mul, hbm, mul_comm ((u : WittVector p k)), mul_assoc, Units.mul_inv, mul_one]
  calc (p : FractionRing (WittVector p k)) ^ m * c
      = algebraMap (WittVector p k) (FractionRing (WittVector p k)) ((p : WittVector p k) ^ m) * c := by
        rw [map_pow, map_natCast]
    _ = algebraMap (WittVector p k) (FractionRing (WittVector p k)) (b : WittVector p k) *
          algebraMap (WittVector p k) (FractionRing (WittVector p k)) ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) * c := by
        rw [h1]
    _ = (c * algebraMap (WittVector p k) (FractionRing (WittVector p k)) (b : WittVector p k)) *
          algebraMap (WittVector p k) (FractionRing (WittVector p k)) ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) := by
        ring
    _ = algebraMap (WittVector p k) (FractionRing (WittVector p k)) (a * ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k)) := by
        rw [hab, map_mul]

omit [Finite k] [CharP k p] in
lemma inWittScale_mono {m₁ m₂ : ℕ} {c : FractionRing (WittVector p k)}
    (h : InWittScale m₁ c) (hle : m₁ ≤ m₂) : InWittScale m₂ c := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(p : WittVector p k) ^ (m₂ - m₁) * w, ?_⟩
  rw [map_mul, map_pow, map_natCast, ← hw]
  have hpow : (p : FractionRing (WittVector p k)) ^ m₂ =
      (p : FractionRing (WittVector p k)) ^ (m₂ - m₁) *
        (p : FractionRing (WittVector p k)) ^ m₁ := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]; ring

omit [Finite k] [CharP k p] in
lemma inWittScale_add {m₁ m₂ : ℕ} {c₁ c₂ : FractionRing (WittVector p k)}
    (h₁ : InWittScale m₁ c₁) (h₂ : InWittScale m₂ c₂) :
    InWittScale (max m₁ m₂) (c₁ + c₂) := by
  obtain ⟨w₁, hw₁⟩ := inWittScale_mono h₁ (le_max_left m₁ m₂)
  obtain ⟨w₂, hw₂⟩ := inWittScale_mono h₂ (le_max_right m₁ m₂)
  exact ⟨w₁ + w₂, by rw [mul_add, map_add, hw₁, hw₂]⟩

omit [Finite k] [CharP k p] in
lemma inWittScale_mul {m₁ m₂ : ℕ} {c₁ c₂ : FractionRing (WittVector p k)}
    (h₁ : InWittScale m₁ c₁) (h₂ : InWittScale m₂ c₂) :
    InWittScale (m₁ + m₂) (c₁ * c₂) := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  refine ⟨w₁ * w₂, ?_⟩
  rw [pow_add, map_mul]
  calc (p : FractionRing (WittVector p k)) ^ m₁ * (p : FractionRing (WittVector p k)) ^ m₂ * (c₁ * c₂)
      = ((p : FractionRing (WittVector p k)) ^ m₁ * c₁) *
          ((p : FractionRing (WittVector p k)) ^ m₂ * c₂) := by ring
    _ = algebraMap _ _ w₁ * algebraMap _ _ w₂ := by rw [hw₁, hw₂]

omit [Finite k] [CharP k p] in
lemma inWittScale_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (f : ι → FractionRing (WittVector p k)) (h : ∀ i ∈ s, InWittScale m (f i)) :
    InWittScale m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa using inWittScale_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Finite k] [CharP k p] in
private lemma pow_inWittScale (c : FractionRing (WittVector p k)) {m : ℕ}
    (hc : InWittScale m c) : ∀ r : ℕ, InWittScale (r * m) (c ^ r)
  | 0 => by
    rw [pow_zero, zero_mul]
    simpa using inWittScale_of_mem_witt (p := p) (k := k) 1
  | r + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact inWittScale_mul (pow_inWittScale c hc r) hc

omit [Finite k] [CharP k p] in
private lemma coeff_mapA_mul_C_inWittScale {N : ℕ} (A : MvPowerSeries (Fin N) (WittVector p k))
    (c : FractionRing (WittVector p k)) {m : ℕ} (hc : InWittScale m c) (α : Fin N →₀ ℕ) :
    InWittScale m (MvPowerSeries.coeff α
      (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))) A *
        MvPowerSeries.C c)) := by
  rw [MvPowerSeries.coeff_mul]
  simp_rw [MvPowerSeries.coeff_C]
  refine inWittScale_sum _ m _ fun β hβ => ?_
  have hsum : β.1 + β.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hβ
  have _ := hsum
  by_cases h2 : β.2 = 0
  · simp only [h2, ↓reduceIte, MvPowerSeries.coeff_map]
    have h1 : InWittScale (0 + m)
        (algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff β.1 A) * c) :=
      inWittScale_mul (inWittScale_of_mem_witt (p := p) (MvPowerSeries.coeff β.1 A)) hc
    simpa only [zero_add] using h1
  · simp only [h2, ↓reduceIte, mul_zero]
    have h0 : InWittScale 0 (0 : FractionRing (WittVector p k)) := by
      simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
    exact inWittScale_mono h0 (Nat.zero_le m)

omit [Finite k] [CharP k p] in
private lemma coeff_mapA_mul_zeroConst_inWittScale {N : ℕ} (A : MvPowerSeries (Fin N) (WittVector p k))
    (z : MvPowerSeries (Fin N) (FractionRing (WittVector p k))) (d m : ℕ)
    (hz0 : MvPowerSeries.coeff 0 z = 0)
    (hz : ∀ β, finsuppDeg β < d → InWittScale m (MvPowerSeries.coeff β z))
    (α : Fin N →₀ ℕ) (hα_ne0 : α ≠ 0) (hαd : finsuppDeg α = d) :
    InWittScale m (MvPowerSeries.coeff α
      (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))) A * z) -
      algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 A) *
        MvPowerSeries.coeff α z) := by
  rw [MvPowerSeries.coeff_mul]
  have hmem0 : ((0 : Fin N →₀ ℕ), α) ∈ Finset.HasAntidiagonal.antidiagonal α :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add α)
  rw [← Finset.add_sum_erase _ _ hmem0, MvPowerSeries.coeff_map]
  have hsub :
      (algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 A) *
          MvPowerSeries.coeff α z +
        ∑ β ∈ (Finset.HasAntidiagonal.antidiagonal α).erase (0, α),
          MvPowerSeries.coeff β.1
            (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))) A) *
            MvPowerSeries.coeff β.2 z) -
        algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 A) *
          MvPowerSeries.coeff α z =
      ∑ β ∈ (Finset.HasAntidiagonal.antidiagonal α).erase (0, α),
        MvPowerSeries.coeff β.1
          (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))) A) *
          MvPowerSeries.coeff β.2 z := add_sub_cancel_left _ _
  rw [hsub]
  refine inWittScale_sum _ m _ fun β hβ => ?_
  have hβ_ne : β ≠ (0, α) := (Finset.mem_erase.mp hβ).1
  have hsum : β.1 + β.2 = α :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hβ).2
  have hle2 : β.2 ≤ α := le_iff_exists_add.mpr ⟨β.1, by rw [add_comm]; exact hsum.symm⟩
  by_cases hβ2_0 : β.2 = 0
  · rw [hβ2_0, hz0, mul_zero]
    have h0 : InWittScale 0 (0 : FractionRing (WittVector p k)) := by
      simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
    exact inWittScale_mono h0 (Nat.zero_le m)
  · have hβ2_neα : β.2 ≠ α := by
      intro heq
      have hsum' : β.1 + α = α := heq ▸ hsum
      have h0 : β.1 = 0 := by
        ext i
        have hi : β.1 i + α i = α i := congrArg (fun γ : Fin N →₀ ℕ => γ i) hsum'
        simp only [Finsupp.zero_apply]
        omega
      exact hβ_ne (Prod.ext h0 heq)
    have hd2 : finsuppDeg β.2 < d := by
      rw [← hαd]
      exact finsuppDeg_lt_of_le_of_ne_zero_of_ne hle2 hα_ne0 hβ2_neα
    rw [MvPowerSeries.coeff_map]
    have hmul := inWittScale_mul
      (inWittScale_of_mem_witt (p := p) (MvPowerSeries.coeff β.1 A)) (hz β.2 hd2)
    simpa only [zero_add] using hmul

omit [Finite k] [CharP k p] in
private lemma coeff_zero_pow_zeroConst {N : ℕ} {L : Type*} [CommRing L]
    {z : MvPowerSeries (Fin N) L} (hz0 : MvPowerSeries.coeff 0 z = 0) :
    ∀ r : ℕ, MvPowerSeries.coeff 0 (z ^ r) = if r = 0 then 1 else 0
  | 0 => by simp
  | 1 => by simp [hz0]
  | r + 2 => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hsum : β.1 + β.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hβ
    have h1 : β.1 = 0 := by
      ext i
      have hi : β.1 i + β.2 i = (0 : Fin N →₀ ℕ) i := congrArg (fun γ : Fin N →₀ ℕ => γ i) hsum
      simp only [Finsupp.zero_apply] at hi ⊢; omega
    have h2 : β.2 = 0 := by
      ext i
      have hi : β.1 i + β.2 i = (0 : Fin N →₀ ℕ) i := congrArg (fun γ : Fin N →₀ ℕ => γ i) hsum
      simp only [Finsupp.zero_apply] at hi ⊢; omega
    rw [h1, coeff_zero_pow_zeroConst hz0 (r + 1)]
    simp

omit [Finite k] [CharP k p] in
private lemma pow_zeroConst_inWittScale {N : ℕ}
    (z : MvPowerSeries (Fin N) (FractionRing (WittVector p k))) (d : ℕ)
    (hz0 : MvPowerSeries.coeff 0 z = 0)
    (hz : ∀ β, finsuppDeg β < d → InWittScale 0 (MvPowerSeries.coeff β z))
    (r : ℕ) (hr : 2 ≤ r) (α : Fin N →₀ ℕ) (hαd : finsuppDeg α ≤ d) :
    InWittScale 0 (MvPowerSeries.coeff α (z ^ r)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction r' generalizing α with
  | zero =>
    rw [add_zero, pow_two, MvPowerSeries.coeff_mul]
    refine inWittScale_sum _ 0 _ fun β hβ => ?_
    have hsum : β.1 + β.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hβ
    have hle1 : β.1 ≤ α := le_iff_exists_add.mpr ⟨β.2, hsum.symm⟩
    have hle2 : β.2 ≤ α := le_iff_exists_add.mpr ⟨β.1, by rw [add_comm]; exact hsum.symm⟩
    by_cases hα0 : α = 0
    · subst hα0
      have h10 : β.1 = 0 := by ext i; have hi : β.1 i + β.2 i = (0 : Fin N →₀ ℕ) i := congrArg (fun γ : Fin N →₀ ℕ => γ i) hsum; simp only [Finsupp.zero_apply] at hi ⊢; omega
      rw [h10, hz0, zero_mul]; simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
    · by_cases h1_0 : β.1 = 0
      · rw [h1_0, hz0, zero_mul]; simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
      · by_cases h2_0 : β.2 = 0
        · rw [h2_0, hz0, mul_zero]; simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
        · have h1_neα : β.1 ≠ α := by
            intro heq
            have h20 : β.2 = 0 := by
              ext i
              have hi : α i + β.2 i = α i := congrArg (fun γ : Fin N →₀ ℕ => γ i) (heq ▸ hsum)
              simp only [Finsupp.zero_apply]; omega
            exact h2_0 h20
          have h2_neα : β.2 ≠ α := by
            intro heq
            have h10 : β.1 = 0 := by
              ext i
              have hi : β.1 i + α i = α i := congrArg (fun γ : Fin N →₀ ℕ => γ i) (heq ▸ hsum)
              simp only [Finsupp.zero_apply]; omega
            exact h1_0 h10
          have hd1 : finsuppDeg β.1 < d :=
            lt_of_lt_of_le (finsuppDeg_lt_of_le_of_ne_zero_of_ne hle1 hα0 h1_neα) hαd
          have hd2 : finsuppDeg β.2 < d :=
            lt_of_lt_of_le (finsuppDeg_lt_of_le_of_ne_zero_of_ne hle2 hα0 h2_neα) hαd
          simpa using inWittScale_mul (hz β.1 hd1) (hz β.2 hd2)
  | succ r' ih =>
    rw [show 2 + (r' + 1) = (2 + r') + 1 by omega, pow_succ, MvPowerSeries.coeff_mul]
    refine inWittScale_sum _ 0 _ fun β hβ => ?_
    have hsum : β.1 + β.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hβ
    have hle1 : β.1 ≤ α := le_iff_exists_add.mpr ⟨β.2, hsum.symm⟩
    have hle2 : β.2 ≤ α := le_iff_exists_add.mpr ⟨β.1, by rw [add_comm]; exact hsum.symm⟩
    by_cases hα0 : α = 0
    · subst hα0
      have h10 : β.1 = 0 := by ext i; have hi : β.1 i + β.2 i = (0 : Fin N →₀ ℕ) i := congrArg (fun γ : Fin N →₀ ℕ => γ i) hsum; simp only [Finsupp.zero_apply] at hi ⊢; omega
      rw [h10, coeff_zero_pow_zeroConst hz0 (2 + r')]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte, zero_mul]
      simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
    · by_cases h2_0 : β.2 = 0
      · rw [h2_0, hz0, mul_zero]; simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
      · by_cases h1_0 : β.1 = 0
        · rw [h1_0, coeff_zero_pow_zeroConst hz0 (2 + r')]
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte, zero_mul]
          simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
        · have h1_neα : β.1 ≠ α := by
            intro heq
            have h20 : β.2 = 0 := by
              ext i
              have hi : α i + β.2 i = α i := congrArg (fun γ : Fin N →₀ ℕ => γ i) (heq ▸ hsum)
              simp only [Finsupp.zero_apply]; omega
            exact h2_0 h20
          have h2_neα : β.2 ≠ α := by
            intro heq
            have h10 : β.1 = 0 := by
              ext i
              have hi : β.1 i + α i = α i := congrArg (fun γ : Fin N →₀ ℕ => γ i) (heq ▸ hsum)
              simp only [Finsupp.zero_apply]; omega
            exact h1_0 h10
          have hd1 : finsuppDeg β.1 < d :=
            lt_of_lt_of_le (finsuppDeg_lt_of_le_of_ne_zero_of_ne hle1 hα0 h1_neα) hαd
          have hd2 : finsuppDeg β.2 < d :=
            lt_of_lt_of_le (finsuppDeg_lt_of_le_of_ne_zero_of_ne hle2 hα0 h2_neα) hαd
          have h1 := ih β.1 (le_of_lt hd1)
          have h2 := hz β.2 hd2
          simpa using inWittScale_mul h1 h2

omit [Finite k] [CharP k p] in
private lemma coeff_mapA_mul_zeroConst_y_inWittScale {N : ℕ} (A : MvPowerSeries (Fin N) (WittVector p k))
    (y : MvPowerSeries (Fin N) (FractionRing (WittVector p k))) (d m : ℕ)
    (hz : ∀ β, finsuppDeg β < d → InWittScale m (MvPowerSeries.coeff β y))
    (α : Fin N →₀ ℕ) (hα_ne0 : α ≠ 0) (hαd : finsuppDeg α = d) :
    InWittScale m (MvPowerSeries.coeff α
      (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))) A *
        (y - MvPowerSeries.C (MvPowerSeries.constantCoeff y))) -
      algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 A) *
        MvPowerSeries.coeff α y) := by
  have hαc : MvPowerSeries.coeff α (y - MvPowerSeries.C (MvPowerSeries.constantCoeff y)) =
      MvPowerSeries.coeff α y := by
    simp [MvPowerSeries.coeff_C, hα_ne0]
  have hz0 : MvPowerSeries.coeff 0 (y - MvPowerSeries.C (MvPowerSeries.constantCoeff y)) = 0 := by
    rw [map_sub, MvPowerSeries.coeff_C]; simp
  rw [← hαc]
  refine coeff_mapA_mul_zeroConst_inWittScale A _ d m hz0 (fun β hβ => ?_) α hα_ne0 hαd
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [hz0]
    have h0 : InWittScale 0 (0 : FractionRing (WittVector p k)) := by
      simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
    exact inWittScale_mono h0 (Nat.zero_le m)
  · have hc : MvPowerSeries.coeff β (y - MvPowerSeries.C (MvPowerSeries.constantCoeff y)) =
        MvPowerSeries.coeff β y := by simp [MvPowerSeries.coeff_C, hβ0]
    rw [hc]; exact hz β hβ

omit [Finite k] [CharP k p] in
private lemma mvPowerSeries_C_add_pow_split {N : ℕ} {L : Type*} [CommRing L]
    (y₀ : L) (z : MvPowerSeries (Fin N) L) (m : ℕ) :
    (MvPowerSeries.C y₀ + z) ^ m =
      MvPowerSeries.C (y₀ ^ m) +
      MvPowerSeries.C ((Nat.cast m : L) * y₀ ^ (m - 1)) * z +
      ∑ j ∈ Finset.Icc 2 m,
        MvPowerSeries.C ((Nat.choose m j : L) * y₀ ^ (m - j)) * z ^ j := by
  classical
  rw [add_pow, ← Finset.sum_range_reflect]
  have hpart : Finset.range (m + 1) =
      Finset.filter (· < 2) (Finset.range (m + 1)) ∪
      Finset.filter (2 ≤ ·) (Finset.range (m + 1)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  have hdisj : Disjoint (Finset.filter (· < 2) (Finset.range (m + 1)))
      (Finset.filter (2 ≤ ·) (Finset.range (m + 1))) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · cases m with
    | zero =>
      have hsub : Finset.filter (· < 2) (Finset.range 1) = {0} := by decide
      rw [hsub]; simp
    | succ m' =>
      have hsub : Finset.filter (· < 2) (Finset.range (m' + 2)) = {0, 1} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hsub, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have h0 : m' + 1 + 1 - 1 - 0 = m' + 1 := by omega
      have h1 : m' + 1 + 1 - 1 - 1 = m' := by omega
      have h3 : m' + 1 - (m' + 1) = 0 := by omega
      have h4 : m' + 1 - m' = 1 := by omega
      rw [h0, h1, h3, h4, Nat.choose_self, Nat.add_sub_cancel, Nat.choose_succ_self_right]
      have hC0 : MvPowerSeries.C (σ := Fin N) (y₀ ^ (m' + 1)) =
          MvPowerSeries.C (σ := Fin N) y₀ ^ (m' + 1) := map_pow _ _ _
      have hC1 : MvPowerSeries.C (σ := Fin N) ((Nat.cast (m' + 1) : L) * y₀ ^ m') =
          MvPowerSeries.C (σ := Fin N) (Nat.cast (m' + 1) : L) *
            MvPowerSeries.C (σ := Fin N) y₀ ^ m' := by rw [map_mul, map_pow]
      rw [hC0, hC1]
      simp only [pow_zero, pow_one, Nat.cast_one, map_one, mul_one, ← map_natCast (MvPowerSeries.C (σ := Fin N))]
      ring
  · have hsub2 : Finset.filter (2 ≤ ·) (Finset.range (m + 1)) = Finset.Icc 2 m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsub2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hsub1 : m + 1 - 1 - j = m - j := by omega
    have hsub2' : m - (m - j) = j := by omega
    rw [hsub1, hsub2', Nat.choose_symm hjm, map_mul, map_pow, map_natCast]
    ring

omit [Finite k] [CharP k p] in
/-- **Automatic integral lifting for étale / unit-derivative simple roots (`N`D, arbitrary dimension `N`)**:
if `y ∈ L[[u₁, …, u_N]]` satisfies `P(y) = 0` for `P ∈ W(k)[[u₁, …, u_N]][X]`, with
`constantCoeff y ∈ W(k)` and `P'(constantCoeff y) ∈ W(k)ˣ` (the étale Jacobian condition),
then `y` automatically has integral coefficients in `W(k)[[u₁, …, u_N]]`. -/
theorem witt_mvPowerSeries_mem_range_of_simple_unit_root {N : ℕ}
    (P : Polynomial (MvPowerSeries (Fin N) (WittVector p k)))
    (y : MvPowerSeries (Fin N) (FractionRing (WittVector p k)))
    (hy : Polynomial.eval₂ (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k)))) y P = 0)
    (hy0 : MvPowerSeries.constantCoeff y ∈
      Set.range (algebraMap (WittVector p k) (FractionRing (WittVector p k))))
    (hunit : ∃ u : (WittVector p k)ˣ,
      ((Polynomial.map (MvPowerSeries.constantCoeff.comp
        (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))))) P)).derivative.eval
          (MvPowerSeries.constantCoeff y) =
        algebraMap (WittVector p k) (FractionRing (WittVector p k)) (u : WittVector p k)) :
    y ∈ Set.range (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k)))) := by
  classical
  let mapA : MvPowerSeries (Fin N) (WittVector p k) →+*
      MvPowerSeries (Fin N) (FractionRing (WittVector p k)) :=
    MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k)))
  let y₀ : FractionRing (WittVector p k) := MvPowerSeries.constantCoeff y
  let dL : FractionRing (WittVector p k) :=
    (Polynomial.map (MvPowerSeries.constantCoeff.comp mapA) P).derivative.eval y₀
  obtain ⟨w₀, hw₀⟩ := hy0
  have hy0_0 : InWittScale 0 y₀ := ⟨w₀, by simpa [y₀] using hw₀.symm⟩
  have hy0_pow_0 : ∀ r : ℕ, InWittScale 0 (y₀ ^ r) := fun r => by
    simpa using pow_inWittScale y₀ hy0_0 r
  obtain ⟨uW, huW⟩ := hunit
  have hdL_eq : dL = algebraMap (WittVector p k) (FractionRing (WittVector p k)) (uW : WittVector p k) := huW
  have hall : ∀ (d : ℕ) (α : Fin N →₀ ℕ), finsuppDeg α = d → InWittScale 0 (MvPowerSeries.coeff α y) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro α hαd
      by_cases hα0 : α = 0
      · subst hα0; exact hy0_0
      · let z : MvPowerSeries (Fin N) (FractionRing (WittVector p k)) := y - MvPowerSeries.C y₀
        have hz0 : MvPowerSeries.coeff 0 z = 0 := by simp [z, y₀]
        have hz_good : ∀ β : Fin N →₀ ℕ, finsuppDeg β < d → InWittScale 0 (MvPowerSeries.coeff β z) := by
          intro β hβ
          by_cases hβ0 : β = 0
          · subst hβ0; rw [hz0]; simpa using inWittScale_of_mem_witt (p := p) (k := k) 0
          · have hc : MvPowerSeries.coeff β z = MvPowerSeries.coeff β y := by
              simp [z, MvPowerSeries.coeff_C, hβ0]
            rw [hc]; exact ih (finsuppDeg β) hβ β rfl
        have hz_α : MvPowerSeries.coeff α z = MvPowerSeries.coeff α y := by
          simp [z, MvPowerSeries.coeff_C, hα0]
        have hy_split : y = MvPowerSeries.C y₀ + z := by simp [z]
        let E' : MvPowerSeries (Fin N) (FractionRing (WittVector p k)) :=
          ∑ m ∈ Finset.range (P.natDegree + 1),
            (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m) +
             MvPowerSeries.C ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
               (mapA (P.coeff m) * z) +
             ∑ j ∈ Finset.Icc 2 m,
               MvPowerSeries.C ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) *
                 (mapA (P.coeff m) * z ^ j))
        have hP_eq_E : Polynomial.eval₂ mapA y P = E' := by
          rw [Polynomial.eval₂_eq_sum_range]
          simp only [E']
          refine Finset.sum_congr rfl fun m _ => ?_
          have hyk : y ^ m = MvPowerSeries.C (y₀ ^ m) +
              MvPowerSeries.C ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) * z +
              ∑ j ∈ Finset.Icc 2 m,
                MvPowerSeries.C ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) * z ^ j := by
            rw [hy_split]
            exact mvPowerSeries_C_add_pow_split y₀ z m
          rw [hyk, mul_add, mul_add, Finset.mul_sum]
          congr 1
          · congr 1
            rw [← mul_assoc, mul_comm (mapA (P.coeff m)), mul_assoc]
          · refine Finset.sum_congr rfl fun j _ => ?_; ring
        have hcoeff_E : MvPowerSeries.coeff α E' = 0 := by rw [← hP_eq_E, hy, map_zero]
        have hderiv_eq : dL =
            ∑ m ∈ Finset.range (P.natDegree + 1),
              algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 (P.coeff m)) *
                ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) := by
          change ((P.map (MvPowerSeries.constantCoeff.comp mapA)).derivative).eval y₀ = _
          by_cases hd0 : P.natDegree = 0
          · have h0' : (Polynomial.derivative P).coeff 0 = 0 := by
              rw [Polynomial.coeff_derivative]
              have hc1 : P.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [hc1]
            have h1 : ((P.map (MvPowerSeries.constantCoeff.comp mapA)).derivative).natDegree < 1 := by
              have hle := Polynomial.natDegree_derivative_le (P.map (MvPowerSeries.constantCoeff.comp mapA))
              have hmap := Polynomial.natDegree_map_le (p := P) (f := MvPowerSeries.constantCoeff.comp mapA)
              omega
            rw [hd0, Polynomial.eval_eq_sum_range' h1]
            simp [h0']
          · have hlt1 : ((P.map (MvPowerSeries.constantCoeff.comp mapA)).derivative).natDegree <
                P.natDegree := by
              have h1 := Polynomial.natDegree_derivative_le (P.map (MvPowerSeries.constantCoeff.comp mapA))
              have h3 : (P.map (MvPowerSeries.constantCoeff.comp mapA)).natDegree ≤ P.natDegree :=
                Polynomial.natDegree_map_le
              omega
            rw [Polynomial.eval_eq_sum_range' hlt1, Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Polynomial.coeff_derivative, Polynomial.coeff_map]
            have hc0 : (MvPowerSeries.constantCoeff.comp mapA) (P.coeff (m + 1)) =
                algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 (P.coeff (m + 1))) := rfl
            have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
            rw [hc0, hm1, Nat.cast_add, Nat.cast_one]
            ring
        have hE_coeff : MvPowerSeries.coeff α E' =
            dL * MvPowerSeries.coeff α y +
            (∑ m ∈ Finset.range (P.natDegree + 1),
              MvPowerSeries.coeff α (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m))) +
            (∑ m ∈ Finset.range (P.natDegree + 1),
              ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
                (MvPowerSeries.coeff α (mapA (P.coeff m) * z) -
                  algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 (P.coeff m)) *
                    MvPowerSeries.coeff α y)) +
            ∑ m ∈ Finset.range (P.natDegree + 1),
              ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) *
                MvPowerSeries.coeff α (mapA (P.coeff m) * z ^ j) := by
          rw [hderiv_eq, Finset.sum_mul]
          simp only [E', map_sum, map_add, MvPowerSeries.coeff_C_mul]
          have hrearr :
              ∑ m ∈ Finset.range (P.natDegree + 1),
                (MvPowerSeries.coeff α (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m)) +
                 ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
                   MvPowerSeries.coeff α (mapA (P.coeff m) * z) +
                 ∑ j ∈ Finset.Icc 2 m,
                   ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) *
                     MvPowerSeries.coeff α (mapA (P.coeff m) * z ^ j)) =
              ∑ m ∈ Finset.range (P.natDegree + 1),
                (MvPowerSeries.coeff α (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m)) +
                 ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
                   MvPowerSeries.coeff α (mapA (P.coeff m) * z)) +
              ∑ m ∈ Finset.range (P.natDegree + 1),
                ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) *
                  MvPowerSeries.coeff α (mapA (P.coeff m) * z ^ j) := by
            rw [← Finset.sum_add_distrib]
          rw [hrearr]
          have hsplit2 :
              ∑ m ∈ Finset.range (P.natDegree + 1),
                (MvPowerSeries.coeff α (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m)) +
                 ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
                   MvPowerSeries.coeff α (mapA (P.coeff m) * z)) =
              (∑ m ∈ Finset.range (P.natDegree + 1),
                MvPowerSeries.coeff α (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m))) +
              (∑ m ∈ Finset.range (P.natDegree + 1),
                algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 (P.coeff m)) *
                  ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) * MvPowerSeries.coeff α y) +
              (∑ m ∈ Finset.range (P.natDegree + 1),
                ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
                  (MvPowerSeries.coeff α (mapA (P.coeff m) * z) -
                    algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 (P.coeff m)) *
                      MvPowerSeries.coeff α y)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [hsplit2]; ring
        have hdiff_0 : InWittScale 0 (-(dL * MvPowerSeries.coeff α y)) := by
          rw [← zero_sub, ← hcoeff_E, hE_coeff]
          have hrew :
              dL * MvPowerSeries.coeff α y +
                (∑ m ∈ Finset.range (P.natDegree + 1),
                  MvPowerSeries.coeff α (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m))) +
                (∑ m ∈ Finset.range (P.natDegree + 1),
                  ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
                    (MvPowerSeries.coeff α (mapA (P.coeff m) * z) -
                      algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 (P.coeff m)) *
                        MvPowerSeries.coeff α y)) +
                (∑ m ∈ Finset.range (P.natDegree + 1),
                  ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) *
                    MvPowerSeries.coeff α (mapA (P.coeff m) * z ^ j)) -
              dL * MvPowerSeries.coeff α y =
              (∑ m ∈ Finset.range (P.natDegree + 1),
                MvPowerSeries.coeff α (mapA (P.coeff m) * MvPowerSeries.C (y₀ ^ m))) +
              (∑ m ∈ Finset.range (P.natDegree + 1),
                ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) *
                  (MvPowerSeries.coeff α (mapA (P.coeff m) * z) -
                    algebraMap (WittVector p k) (FractionRing (WittVector p k)) (MvPowerSeries.coeff 0 (P.coeff m)) *
                      MvPowerSeries.coeff α y)) +
              (∑ m ∈ Finset.range (P.natDegree + 1),
                ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) *
                  MvPowerSeries.coeff α (mapA (P.coeff m) * z ^ j)) := by ring
          rw [hrew]
          refine inWittScale_mono (m₁ := max (max 0 0) 0) (inWittScale_add (inWittScale_add ?_ ?_) ?_) (by simp)
          · refine inWittScale_sum _ 0 _ fun m _ => ?_
            simpa using coeff_mapA_mul_C_inWittScale (P.coeff m) (y₀ ^ m) (hy0_pow_0 m) α
          · refine inWittScale_sum _ 0 _ fun m _ => ?_
            have hscale : InWittScale 0 ((Nat.cast m : FractionRing (WittVector p k)) * y₀ ^ (m - 1)) := by
              simpa only [zero_add, map_natCast] using inWittScale_mul
                (inWittScale_of_mem_witt (p := p) (k := k) (m : WittVector p k)) (hy0_pow_0 (m - 1))
            exact inWittScale_mono (m₁ := 0 + 0) (inWittScale_mul hscale
              (coeff_mapA_mul_zeroConst_y_inWittScale (P.coeff m) y d 0
                (fun β hβ => ih (finsuppDeg β) hβ β rfl) α hα0 hαd)) (by simp)
          · refine inWittScale_sum _ 0 _ fun m hm => ?_
            have hm_le : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            refine inWittScale_sum _ 0 _ fun j hj => ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
            have hscale : InWittScale 0 ((Nat.choose m j : FractionRing (WittVector p k)) * y₀ ^ (m - j)) := by
              simpa only [zero_add, map_natCast] using inWittScale_mul
                (inWittScale_of_mem_witt (p := p) (k := k) (Nat.choose m j : WittVector p k))
                (hy0_pow_0 (m - j))
            have hAzj : InWittScale 0 (MvPowerSeries.coeff α (mapA (P.coeff m) * z ^ j)) := by
              rw [MvPowerSeries.coeff_mul]
              refine inWittScale_sum _ 0 _ fun β hβ => ?_
              have hsum : β.1 + β.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hβ
              have hle2 : β.2 ≤ α := le_iff_exists_add.mpr ⟨β.1, by rw [add_comm]; exact hsum.symm⟩
              have hzj : InWittScale 0 (MvPowerSeries.coeff β.2 (z ^ j)) := by
                rcases lt_or_eq_of_le (finsuppDeg_le_of_le hle2) with hlt | heq
                · exact pow_zeroConst_inWittScale z d hz0 hz_good j hj2 β.2
                    (le_of_lt (lt_of_lt_of_le hlt (le_of_eq hαd)))
                · exact pow_zeroConst_inWittScale z d hz0 hz_good j hj2 β.2
                    (le_of_eq (heq.trans hαd))
              rw [MvPowerSeries.coeff_map]
              simpa only [zero_add] using inWittScale_mul
                (inWittScale_of_mem_witt (p := p) (MvPowerSeries.coeff β.1 (P.coeff m))) hzj
            exact inWittScale_mono (m₁ := 0 + 0) (inWittScale_mul hscale hAzj) (by simp)
        have hmul_u := inWittScale_mul (inWittScale_of_mem_witt (p := p) ((uW⁻¹ : (WittVector p k)ˣ) : WittVector p k))
          hdiff_0
        obtain ⟨w, hw⟩ := hmul_u
        refine ⟨-w, ?_⟩
        rw [hdL_eq] at hw
        simp only [add_zero, pow_zero, one_mul] at hw
        rw [pow_zero, one_mul, map_neg]
        have hw' : algebraMap (WittVector p k) (FractionRing (WittVector p k)) ((uW⁻¹ : (WittVector p k)ˣ) : WittVector p k) *
            -((algebraMap (WittVector p k) (FractionRing (WittVector p k))) (uW : WittVector p k) * MvPowerSeries.coeff α y) =
            algebraMap (WittVector p k) (FractionRing (WittVector p k)) w := hw
        have hcancel : algebraMap (WittVector p k) (FractionRing (WittVector p k)) ((uW⁻¹ : (WittVector p k)ˣ) : WittVector p k) *
            -((algebraMap (WittVector p k) (FractionRing (WittVector p k))) (uW : WittVector p k) * MvPowerSeries.coeff α y) =
            -MvPowerSeries.coeff α y := by
          rw [mul_neg, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        rw [hcancel] at hw'
        linear_combination -hw'
  choose g hg using fun α => hall (finsuppDeg α) α rfl
  let G : MvPowerSeries (Fin N) (WittVector p k) := fun α => g α
  refine ⟨G, ?_⟩
  refine MvPowerSeries.ext fun α => ?_
  rw [MvPowerSeries.coeff_map]
  change algebraMap (WittVector p k) (FractionRing (WittVector p k)) (g α) = MvPowerSeries.coeff α y
  rw [← hg α, pow_zero, one_mul]

end GaussIntegralClosure

end DML.CurveTargets
