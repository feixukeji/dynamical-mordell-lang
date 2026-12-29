import TamePurity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.Etale
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Pi

/-!
# Commutative-Algebra Core for Tame Extension (`lem:tame`)

Modular commutative-algebra helpers for `TameLiftDML.lean`:
1. `mem_span_X_pow_of_coeff_eq_zero`: characteristic-free `I_A`-adic degree characterization
   in `MvPowerSeries (Fin s) R` over any commutative ring `R`.
2. `exists_idempotent_lift`: lifts any idempotent from `R ⧸ I` to `R` for any `I`-adically
   complete commutative ring `R` (via quadratic Newton iteration `e ↦ 3 e^2 - 2 e^3`).
3. `algEquiv_of_finiteEtale_rank_one_local`: over any Noetherian local ring `R`, a finite étale
   `R`-algebra whose special fiber has dimension `1` over `ResidueField R` is isomorphic to `R`.
4. `isAdicComplete_map_of_free`: any finite free `R`-algebra `S` over an `I`-adically complete
   ring `R` is `(I.map (algebraMap R S))`-adically complete.
-/

noncomputable section

namespace DML.TameLift

open IsLocalRing
open scoped TensorProduct

private def finsuppDeg {s : ℕ} (α : Fin s →₀ ℕ) : ℕ := α.sum fun _ e => e

private lemma finsuppDeg_eq_sum {s : ℕ} (α : Fin s →₀ ℕ) :
    finsuppDeg α = ∑ i : Fin s, α i := by
  unfold finsuppDeg; rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]

private lemma finsuppDeg_add {s : ℕ} (α β : Fin s →₀ ℕ) :
    finsuppDeg (α + β) = finsuppDeg α + finsuppDeg β := by
  simp only [finsuppDeg_eq_sum, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]

private lemma finsuppDeg_eq_zero_iff {s : ℕ} (α : Fin s →₀ ℕ) :
    finsuppDeg α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i
    rw [finsuppDeg_eq_sum] at h
    exact Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
  · rintro rfl; simp [finsuppDeg]

private lemma coeff_X_mul' {R : Type*} [CommRing R] {s : ℕ} (i : Fin s)
    (α : Fin s →₀ ℕ) (g : MvPowerSeries (Fin s) R) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * g) =
      if α i = 0 then 0 else MvPowerSeries.coeff (α - Finsupp.single i 1) g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let target : (Fin s →₀ ℕ) × (Fin s →₀ ℕ) := (Finsupp.single i 1, α - Finsupp.single i 1)
  split_ifs with h0
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [MvPowerSeries.coeff_X]
    split_ifs with hp1
    · exfalso
      have hpi : p.1 i = 1 := by rw [hp1]; simp [Finsupp.single_eq_same]
      have hsum : p.1 i + p.2 i = 0 := by
        have := congrArg (fun f : Fin s →₀ ℕ => f i) hp
        simpa [Finsupp.coe_add, Pi.add_apply, h0] using this
      omega
    · rw [zero_mul]
  · rw [Finset.sum_eq_single target]
    · have h1 : target.1 = Finsupp.single i 1 := rfl
      rw [MvPowerSeries.coeff_X, ite_eq_left h1, one_mul]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      rw [MvPowerSeries.coeff_X]
      split_ifs with hp1
      · exfalso
        apply hne
        apply Prod.ext hp1
        have hadd := hp
        rw [hp1] at hadd
        exact add_left_cancel (hadd.trans (add_tsub_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0))).symm)
      · rw [zero_mul]
    · intro hmem
      exfalso
      exact hmem (Finset.mem_antidiagonal.mpr
        (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0))))

private lemma coeff_eq_zero_of_mem_span_X_pow {R : Type*} [CommRing R] {s : ℕ} :
    ∀ (m : ℕ) {f : MvPowerSeries (Fin s) R},
      f ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := R)))) ^ m →
      ∀ {α : Fin s →₀ ℕ}, finsuppDeg α < m → MvPowerSeries.coeff α f = 0 := by
  let I_A : Ideal (MvPowerSeries (Fin s) R) :=
    Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := R)))
  intro m
  induction m with
  | zero => intro _ _ _ hα; omega
  | succ m ih =>
    intro f hf α hα
    rw [pow_succ'] at hf
    have hmul : ∀ (x g : MvPowerSeries (Fin s) R), x ∈ I_A → g ∈ I_A ^ m →
        ∀ β : Fin s →₀ ℕ, finsuppDeg β < m + 1 → MvPowerSeries.coeff β (x * g) = 0 := by
      intro x g hx hg β hβ
      rw [Ideal.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcomm : c i * MvPowerSeries.X i * g = MvPowerSeries.X i * (c i * g) := by ring
      rw [hcomm, coeff_X_mul']
      split_ifs with hbi
      · rfl
      · have hi : 1 ≤ β i := Nat.pos_of_ne_zero hbi
        have hdeg : finsuppDeg (β - Finsupp.single i 1) < m := by
          have h1 : finsuppDeg (Finsupp.single i 1) = 1 := by simp [finsuppDeg]
          have := finsuppDeg_add (Finsupp.single i 1) (β - Finsupp.single i 1)
          rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi), h1] at this
          omega
        exact ih (Ideal.mul_mem_left _ (c i) hg) hdeg
    exact Submodule.mul_induction_on (C := fun z => MvPowerSeries.coeff α z = 0) hf
      (fun x hx g hg => hmul x g hx hg α hα)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero])

/-- Over ANY commutative ring `R` (arbitrary characteristic), vanishing of all coefficients of
total degree `< m` puts `f` in `I_A ^ m`. -/
theorem mem_span_X_pow_of_coeff_eq_zero {R : Type*} [CommRing R] {s : ℕ} :
    ∀ (m : ℕ) (f : MvPowerSeries (Fin s) R),
      (∀ α : Fin s →₀ ℕ, finsuppDeg α < m → MvPowerSeries.coeff α f = 0) →
      f ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := R)))) ^ m := by
  let I_A : Ideal (MvPowerSeries (Fin s) R) :=
    Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := R)))
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro f hf
    classical
    let good : Fin s → (Fin s →₀ ℕ) → Prop :=
      fun i α => (∀ j : Fin s, α j ≤ α i + 1) ∧ (∀ j : Fin s, j < i → α j < α i + 1)
    let g : Fin s → MvPowerSeries (Fin s) R := fun i α =>
      if good i α then MvPowerSeries.coeff (α + Finsupp.single i 1) f else 0
    have hg_coeff : ∀ (i : Fin s) (α : Fin s →₀ ℕ),
        MvPowerSeries.coeff α (g i) =
          if good i α then MvPowerSeries.coeff (α + Finsupp.single i 1) f else 0 :=
      fun _ _ => rfl
    have hg_mem : ∀ i : Fin s, g i ∈ I_A ^ m := by
      intro i
      cases m with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ m' =>
        refine ih (g i) fun α hα => ?_
        rw [hg_coeff]
        split_ifs with hcond
        · have hdeg : finsuppDeg (α + Finsupp.single i 1 : Fin s →₀ ℕ) < m' + 2 := by
            have h1 : finsuppDeg (Finsupp.single i 1 : Fin s →₀ ℕ) = 1 := by simp [finsuppDeg]
            have hadd := finsuppDeg_add α (Finsupp.single i 1 : Fin s →₀ ℕ)
            omega
          exact hf (α + Finsupp.single i 1 : Fin s →₀ ℕ) hdeg
        · rfl
    have hf_eq : f = ∑ i : Fin s, MvPowerSeries.X i * g i := by
      ext β
      rw [map_sum]
      by_cases hβ0 : finsuppDeg β = 0
      · have hβ : β = 0 := (finsuppDeg_eq_zero_iff β).mp hβ0
        subst hβ
        rw [hf 0 (by omega)]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_X_mul', Finsupp.coe_zero, Pi.zero_apply, ite_eq_left rfl]
      · have hβ_pos : 0 < finsuppDeg β := Nat.pos_of_ne_zero hβ0
        have hne : (Finset.univ : Finset (Fin s)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [finsuppDeg_eq_sum, hemp, Finset.sum_empty] at hβ_pos
          omega
        let M : ℕ := Finset.univ.sup' hne β
        have hM_pos : 0 < M := by
          have hex : ∃ i : Fin s, 0 < β i := by
            by_contra hall; push Not at hall
            rw [finsuppDeg_eq_sum] at hβ_pos
            exact hβ_pos.ne' (Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i))
          obtain ⟨i, hi⟩ := hex
          exact lt_of_lt_of_le hi (Finset.le_sup' β (Finset.mem_univ i))
        let S : Finset (Fin s) := Finset.univ.filter fun j => β j = M
        have hS : S.Nonempty := by
          obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne β
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
        let i₀ : Fin s := S.min' hS
        have hi₀_eq : β i₀ = M := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hi₀_pos : 0 < β i₀ := lt_of_lt_of_le hM_pos (le_of_eq hi₀_eq.symm)
        have hi₀_good : good i₀ (β - Finsupp.single i₀ 1 : Fin s →₀ ℕ) := by
          have hself : (β - Finsupp.single i₀ 1 : Fin s →₀ ℕ) i₀ + 1 = β i₀ := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          refine ⟨fun j => ?_, fun j hj => ?_⟩
          · have hle : β j ≤ β i₀ := by
              rw [hi₀_eq]
              exact Finset.le_sup' β (Finset.mem_univ j)
            calc (β - Finsupp.single i₀ 1 : Fin s →₀ ℕ) j ≤ β j := Nat.sub_le _ _
              _ ≤ β i₀ := hle
              _ = (β - Finsupp.single i₀ 1 : Fin s →₀ ℕ) i₀ + 1 := hself.symm
          · have hneM : β j ≠ M := by
              intro hEq
              have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq⟩
              have hle : i₀ ≤ j := Finset.min'_le S j hjS
              exact (not_lt_of_ge hle) hj
            have hle : β j ≤ β i₀ := by
              rw [hi₀_eq]
              exact Finset.le_sup' β (Finset.mem_univ j)
            have hlt : β j < β i₀ := lt_of_le_of_ne hle (fun h => hneM (h.trans hi₀_eq))
            calc (β - Finsupp.single i₀ 1 : Fin s →₀ ℕ) j ≤ β j := Nat.sub_le _ _
              _ < β i₀ := hlt
              _ = (β - Finsupp.single i₀ 1 : Fin s →₀ ℕ) i₀ + 1 := hself.symm
        have hother : ∀ i : Fin s, i ≠ i₀ →
            MvPowerSeries.coeff β (MvPowerSeries.X i * g i) = 0 := by
          intro i hi
          rw [coeff_X_mul']
          by_cases hbi : β i = 0
          · rw [ite_eq_left hbi]
          · rw [ite_eq_right hbi, hg_coeff]
            split_ifs with hg
            · exfalso
              have hαi : (β - Finsupp.single i 1 : Fin s →₀ ℕ) i + 1 = β i := by
                rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
              have hαi₀ : (β - Finsupp.single i 1 : Fin s →₀ ℕ) i₀ = β i₀ := by
                rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hi), Nat.sub_zero]
              have hle : β i₀ ≤ β i := by
                have := hg.1 i₀; rwa [hαi, hαi₀] at this
              have hEq : β i = M := le_antisymm
                (le_trans (Finset.le_sup' β (Finset.mem_univ i)) (le_of_eq (rfl : M = Finset.univ.sup' hne β)))
                (by rw [← hi₀_eq]; exact hle)
              rcases lt_or_gt_of_ne hi with hlt | hgt
              · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩
                have hi₀_le : i₀ ≤ i := Finset.min'_le S i hiS
                omega
              · have := hg.2 i₀ hgt
                rw [hαi, hαi₀, hEq, hi₀_eq] at this
                exact (lt_irrefl M this).elim
            · rfl
        rw [Finset.sum_eq_single i₀ (fun i _ hi => hother i hi) (fun h => (h (Finset.mem_univ i₀)).elim)]
        rw [coeff_X_mul', hg_coeff]
        split_ifs with h0
        · exact (hi₀_pos.ne' h0).elim
        · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi₀_pos)]
    rw [hf_eq, pow_succ']
    refine Submodule.sum_mem _ fun i _ => ?_
    have hXi : MvPowerSeries.X i ∈ I_A := Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mul_mem_mul hXi (hg_mem i)

/-- Lifting an idempotent from `R ⧸ I` to `R` for any `I`-adically complete commutative ring `R`
(via quadratic Newton iteration `e ↦ 3 e^2 - 2 e^3`). -/
theorem exists_idempotent_lift {R : Type*} [CommRing R] {I : Ideal R}
    [IsAdicComplete I R] {e₀ : R ⧸ I} (he₀ : e₀ * e₀ = e₀) :
    ∃ e : R, e * e = e ∧ Ideal.Quotient.mk I e = e₀ := by
  have hstep : ∀ n : ℕ, ∃ x : R, x * x - x ∈ I ^ (n + 1) ∧ Ideal.Quotient.mk I x = e₀ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e₀
      refine ⟨x, ?_, rfl⟩
      rw [pow_one, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, he₀, sub_self]
    | succ n ih =>
      obtain ⟨x, hx, hmk⟩ := ih
      refine ⟨3 * x * x - 2 * x * x * x, ?_, ?_⟩
      · have hident :
            (3 * x * x - 2 * x * x * x) * (3 * x * x - 2 * x * x * x) -
              (3 * x * x - 2 * x * x * x) =
            (x * x - x) * (x * x - x) * (4 * x * x - 4 * x - 3) := by ring
        rw [hident]
        have hsq : (x * x - x) * (x * x - x) ∈ I ^ (n + 2) := by
          have h2 : (x * x - x) * (x * x - x) ∈ I ^ (n + 1) * I ^ (n + 1) :=
            Ideal.mul_mem_mul hx hx
          rw [← pow_add] at h2
          exact Ideal.pow_le_pow_right (show n + 2 ≤ (n + 1) + (n + 1) by omega) h2
        have hmul := Ideal.mul_mem_mul hsq
          (Submodule.mem_top : (4 * x * x - 4 * x - 3) ∈ (⊤ : Ideal R))
        rwa [Ideal.mul_top] at hmul
      · simp only [map_sub, map_mul, hmk, map_ofNat]
        have he2 : e₀ * e₀ = e₀ := he₀
        have he3 : e₀ * e₀ * e₀ = e₀ := by rw [he2, he2]
        calc 3 * e₀ * e₀ - 2 * e₀ * e₀ * e₀
            = 3 * (e₀ * e₀) - 2 * (e₀ * e₀ * e₀) := by ring
          _ = 3 * e₀ - 2 * e₀ := by rw [he3, he2]
          _ = e₀ := by ring
  let f : R → R := fun t => 3 * t * t - 2 * t * t * t
  let y : ℕ → R := Nat.rec (f (Classical.choose (hstep 0))) (fun _ t => f t)
  have hy_mem : ∀ n : ℕ, y n * y n - y n ∈ I ^ (n + 1) ∧ Ideal.Quotient.mk I (y n) = e₀ := by
    intro n
    induction n with
    | zero =>
      have h0 := Classical.choose_spec (hstep 0)
      have hy0 : y 0 = 3 * Classical.choose (hstep 0) * Classical.choose (hstep 0) -
          2 * Classical.choose (hstep 0) * Classical.choose (hstep 0) * Classical.choose (hstep 0) := rfl
      have hident : y 0 * y 0 - y 0 =
          (Classical.choose (hstep 0) * Classical.choose (hstep 0) - Classical.choose (hstep 0)) *
          (Classical.choose (hstep 0) * Classical.choose (hstep 0) - Classical.choose (hstep 0)) *
          (4 * Classical.choose (hstep 0) * Classical.choose (hstep 0) -
            4 * Classical.choose (hstep 0) - 3) := by rw [hy0]; ring
      refine ⟨?_, ?_⟩
      · rw [hident]
        have hsq : (Classical.choose (hstep 0) * Classical.choose (hstep 0) - Classical.choose (hstep 0)) *
            (Classical.choose (hstep 0) * Classical.choose (hstep 0) - Classical.choose (hstep 0)) ∈
            I ^ 1 * I ^ 1 := Ideal.mul_mem_mul h0.1 h0.1
        rw [← pow_add] at hsq
        have hmul := Ideal.mul_mem_mul hsq (Submodule.mem_top :
          (4 * Classical.choose (hstep 0) * Classical.choose (hstep 0) -
            4 * Classical.choose (hstep 0) - 3) ∈ (⊤ : Ideal R))
        rw [Ideal.mul_top] at hmul
        exact Ideal.pow_le_pow_right (show 0 + 1 ≤ 1 + 1 by omega) hmul
      · have hmk := h0.2
        have he3 : e₀ * e₀ * e₀ = e₀ := by rw [he₀, he₀]
        rw [hy0]
        calc Ideal.Quotient.mk I (3 * Classical.choose (hstep 0) * Classical.choose (hstep 0) -
              2 * Classical.choose (hstep 0) * Classical.choose (hstep 0) * Classical.choose (hstep 0))
            = 3 * (e₀ * e₀) - 2 * (e₀ * e₀ * e₀) := by
                simp only [map_sub, map_mul, hmk, map_ofNat]; ring
          _ = 3 * e₀ - 2 * e₀ := by rw [he3, he₀]
          _ = e₀ := by ring
    | succ n ih =>
      obtain ⟨hmem, hmk⟩ := ih
      have hyn : y (n + 1) = 3 * y n * y n - 2 * y n * y n * y n := rfl
      have hident : y (n + 1) * y (n + 1) - y (n + 1) =
          (y n * y n - y n) * (y n * y n - y n) * (4 * y n * y n - 4 * y n - 3) := by rw [hyn]; ring
      refine ⟨?_, ?_⟩
      · rw [hident]
        have hsq : (y n * y n - y n) * (y n * y n - y n) ∈ I ^ (n + 1) * I ^ (n + 1) :=
          Ideal.mul_mem_mul hmem hmem
        rw [← pow_add] at hsq
        have hsq' : (y n * y n - y n) * (y n * y n - y n) ∈ I ^ (n + 1 + 1) :=
          Ideal.pow_le_pow_right (show n + 1 + 1 ≤ n + 1 + (n + 1) by omega) hsq
        have hmul := Ideal.mul_mem_mul hsq' (Submodule.mem_top : (4 * y n * y n - 4 * y n - 3) ∈ (⊤ : Ideal R))
        rwa [Ideal.mul_top] at hmul
      · have he3 : e₀ * e₀ * e₀ = e₀ := by rw [he₀, he₀]
        rw [hyn]
        calc Ideal.Quotient.mk I (3 * y n * y n - 2 * y n * y n * y n)
            = 3 * (e₀ * e₀) - 2 * (e₀ * e₀ * e₀) := by
                simp only [map_sub, map_mul, hmk, map_ofNat]; ring
          _ = 3 * e₀ - 2 * e₀ := by rw [he3, he₀]
          _ = e₀ := by ring
  have hy_mk : ∀ n : ℕ, Ideal.Quotient.mk I (y n) = e₀ := fun n => (hy_mem n).2
  have hy_diff : ∀ n : ℕ, y (n + 1) - y n ∈ I ^ n := fun n => by
    have hident : y (n + 1) - y n = (1 - 2 * y n) * (y n * y n - y n) := by
      dsimp only [y, f]; ring
    rw [hident]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ n) (hy_mem n).1)
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → y m ≡ y n [SMOD (I ^ m • (⊤ : Ideal R))] := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih (Nat.le_add_right m k) |>.trans ?_
      symm
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (Nat.le_add_right m k) (hy_diff (m + k))
  obtain ⟨e, he⟩ := IsAdicComplete.toIsPrecomplete.prec hcauchy
  have he_mod : ∀ n : ℕ, e - y n ∈ I ^ n := fun n => by
    have h := (he n).symm
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  have he_idem : e * e = e := by
    have hmem : e * e - e ∈ ⨅ n : ℕ, I ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      have h1 : e - y n ∈ I ^ n := he_mod n
      have h2 : y n * y n - y n ∈ I ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) (hy_mem n).1
      have hident : e * e - e = (e - y n) * (e + y n - 1) + (y n * y n - y n) := by ring
      rw [hident]
      have ha := Ideal.mul_mem_mul h1 (Submodule.mem_top : (e + y n - 1) ∈ (⊤ : Ideal R))
      rw [Ideal.mul_top] at ha
      exact Ideal.add_mem _ ha h2
    have hH : IsHausdorff I R := inferInstance
    exact sub_eq_zero.mp (hH.haus (e * e - e) fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact Ideal.mem_iInf.mp hmem n)
  have he_mk : Ideal.Quotient.mk I e = e₀ := by
    have h1 : e - y 1 ∈ I := by rw [← pow_one I]; exact he_mod 1
    have h0 : Ideal.Quotient.mk I (e - y 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [map_sub, hy_mk 1, sub_eq_zero] at h0
    exact h0
  exact ⟨e, he_idem, he_mk⟩

/-- Over a Noetherian local ring `R`, a finite étale `R`-algebra `S` whose special fiber has
`finrank = 1` over `ResidueField R` is isomorphic to `R` as an `R`-algebra. -/
theorem algEquiv_of_finiteEtale_rank_one_local
    {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S]
    [Module.Finite R S] [Algebra.Etale R S]
    (hrank :
      let : Algebra (ResidueField R) (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
        Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      Module.finrank (ResidueField R) (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 1) :
    Nonempty (S ≃ₐ[R] R) := by
  classical
  let K := ResidueField R
  let J : Ideal S := (maximalIdeal R).map (algebraMap R S)
  let : Algebra K (S ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  -- Step 1: `K ⊗[R] S ≃ₐ[K] S ⧸ J`, hence `S ⧸ J` is finite étale over the field `K`.
  let : Algebra K (K ⊗[R] S) := Algebra.TensorProduct.leftAlgebra
  let : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R S (K ⊗[R] S) := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R K r) ⊗ₜ[R] (1 : S) = (1 : K) ⊗ₜ[R] (algebraMap R S r)
    calc (algebraMap R K r) ⊗ₜ[R] (1 : S)
        = (r • (1 : K)) ⊗ₜ[R] (1 : S) := by rw [Algebra.algebraMap_eq_smul_one]
      _ = r • ((1 : K) ⊗ₜ[R] (1 : S)) := by rw [TensorProduct.smul_tmul']
      _ = (1 : K) ⊗ₜ[R] (r • (1 : S)) := by rw [TensorProduct.tmul_smul]
      _ = (1 : K) ⊗ₜ[R] (algebraMap R S r) := by rw [Algebra.algebraMap_eq_smul_one]
  have : IsScalarTower R K (K ⊗[R] S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : SMulCommClass K S (K ⊗[R] S) := ⟨fun k s x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.smul_def, mul_left_comm]
    | add u v hu hv =>
      simp only [smul_add, hu, hv]⟩
  have htoQuot_zero : ∀ s ∈ J, algebraMap S (K ⊗[R] S) s = 0 := by
    intro s hs
    let K0 : Ideal S :=
      { carrier := { z | algebraMap S (K ⊗[R] S) z = 0 }
        add_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_add, hx, hy, add_zero]
        zero_mem' := by simp only [Set.mem_ofPred_eq]; exact map_zero _
        smul_mem' := fun c {x} hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [smul_eq_mul, map_mul, hx, mul_zero] }
    have hsK0 : s ∈ K0 :=
      (Ideal.map_le_iff_le_comap.mpr fun r hr => by
        change algebraMap S (K ⊗[R] S) (algebraMap R S r) = 0
        rw [← IsScalarTower.algebraMap_apply R S (K ⊗[R] S),
          IsScalarTower.algebraMap_apply R K (K ⊗[R] S)]
        change algebraMap K (K ⊗[R] S) (algebraMap R K r) = 0
        rw [show algebraMap R K r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]) hs
    exact hsK0
  let ψ : (S ⧸ J) →ₐ[K] (K ⊗[R] S) :=
    { toRingHom := Ideal.Quotient.lift J (algebraMap S (K ⊗[R] S)) htoQuot_zero
      commutes' := fun c => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        change (1 : K) ⊗ₜ[R] (algebraMap R S r) = (algebraMap R K r) ⊗ₜ[R] (1 : S)
        calc (1 : K) ⊗ₜ[R] (algebraMap R S r)
            = (1 : K) ⊗ₜ[R] (r • (1 : S)) := by rw [Algebra.algebraMap_eq_smul_one]
          _ = r • ((1 : K) ⊗ₜ[R] (1 : S)) := by rw [TensorProduct.tmul_smul]
          _ = (r • (1 : K)) ⊗ₜ[R] (1 : S) := by rw [TensorProduct.smul_tmul']
          _ = (algebraMap R K r) ⊗ₜ[R] (1 : S) := by rw [Algebra.algebraMap_eq_smul_one] }
  have : IsScalarTower R K (S ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : (K ⊗[R] S) →ₐ[K] (S ⧸ J) :=
    Algebra.TensorProduct.lift (R := R) (S := K) (A := K) (B := S) (C := S ⧸ J)
      (Algebra.ofId K (S ⧸ J))
      (Ideal.Quotient.mkₐ R J)
      (fun _ _ => Commute.all _ _)
  have hφψ : φ.comp ψ = AlgHom.id K (S ⧸ J) := by
    ext z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    change φ ((1 : K) ⊗ₜ[R] s) = Ideal.Quotient.mk J s
    simp [φ, Algebra.TensorProduct.lift_tmul, map_one]
  have hψφ : ψ.comp φ = AlgHom.id K (K ⊗[R] S) := by
    apply Algebra.TensorProduct.ext'
    intro k s
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
    let k0 : K := Ideal.Quotient.mk (maximalIdeal R) r
    have h1 : (k0 ⊗ₜ[R] s : K ⊗[R] S) = (k0 ⊗ₜ[R] (1 : S)) * ((1 : K) ⊗ₜ[R] s) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change ψ (φ (k0 ⊗ₜ[R] s)) = k0 ⊗ₜ[R] s
    rw [h1, map_mul, map_mul]
    have hφ1 : φ (k0 ⊗ₜ[R] (1 : S)) = Ideal.Quotient.mk J (algebraMap R S r) := by
      have hk : k0 ⊗ₜ[R] (1 : S) = k0 • ((1 : K) ⊗ₜ[R] (1 : S)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hφ11 : φ ((1 : K) ⊗ₜ[R] (1 : S)) = 1 := by
        simp [φ, Algebra.TensorProduct.lift_tmul, map_one]
      rw [hk, map_smul, hφ11]
      change k0 • (1 : S ⧸ J) = Ideal.Quotient.mk J (algebraMap R S r)
      rw [Algebra.smul_def, mul_one]
      rfl
    have hφ2 : φ ((1 : K) ⊗ₜ[R] s) = Ideal.Quotient.mk J s := by
      simp [φ, Algebra.TensorProduct.lift_tmul, map_one]
    rw [hφ1, hφ2]
    simp only [ψ, AlgHom.coe_mk, Ideal.Quotient.lift_mk]
    change ((1 : K) ⊗ₜ[R] algebraMap R S r) * ((1 : K) ⊗ₜ[R] s) =
      (k0 ⊗ₜ[R] (1 : S)) * ((1 : K) ⊗ₜ[R] s)
    congr 1
    calc (1 : K) ⊗ₜ[R] (algebraMap R S r)
        = (1 : K) ⊗ₜ[R] (r • (1 : S)) := by rw [Algebra.algebraMap_eq_smul_one]
      _ = r • ((1 : K) ⊗ₜ[R] (1 : S)) := by rw [TensorProduct.tmul_smul]
      _ = (r • (1 : K)) ⊗ₜ[R] (1 : S) := by rw [TensorProduct.smul_tmul']
      _ = k0 ⊗ₜ[R] (1 : S) := by
        congr 1
        exact (Algebra.algebraMap_eq_smul_one r).symm
  let eKS : (K ⊗[R] S) ≃ₐ[K] (S ⧸ J) := AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  have hfin_quot : Module.Finite K (S ⧸ J) := Module.Finite.equiv eKS.toLinearEquiv
  have hEt_KS : Algebra.Etale K (S ⧸ J) := by
    have hfe_quot : Algebra.FormallyEtale K (S ⧸ J) := Algebra.FormallyEtale.of_equiv eKS
    have hft_quot : Algebra.FiniteType K (S ⧸ J) := inferInstance
    have hfp_quot : Algebra.FinitePresentation K (S ⧸ J) :=
      Algebra.FinitePresentation.of_finiteType.mp hft_quot
    exact ⟨hfe_quot, hfp_quot⟩
  have hrank' : Module.finrank K (S ⧸ J) = 1 := hrank
  obtain ⟨Idx, hfinI, Ai, hfieldAi, halgAi, ⟨eProd⟩⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod K (S ⧸ J)).mp hEt_KS.1
  let : Fintype Idx := Fintype.ofFinite Idx
  let : ∀ i, Field (Ai i) := hfieldAi
  let : ∀ i, Algebra K (Ai i) := halgAi
  have hnt_quot : Nontrivial (S ⧸ J) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have : Subsingleton (S ⧸ J) := subsingleton_of_zero_eq_one h
    rw [Module.finrank_zero_of_subsingleton] at hrank'
    omega
  have hneI : Nonempty Idx := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : (1 : S ⧸ J) = 0 := eProd.injective (by ext i; exact isEmptyElim i)
    exact one_ne_zero h0
  have hsubI : Subsingleton Idx := by
    refine ⟨fun i₁ i₂ => ?_⟩
    by_contra hne
    let v₁ : S ⧸ J := eProd.symm (Pi.single i₁ 1)
    let v₂ : S ⧸ J := eProd.symm (Pi.single i₂ 1)
    have hli : LinearIndependent K ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hprod : g 0 • Pi.single i₁ (1 : Ai i₁) + g 1 • Pi.single i₂ (1 : Ai i₂) = 0 := by
        have h1 := congrArg eProd hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          map_zero, v₁, v₂, AlgEquiv.apply_symm_apply] at h1
        exact h1
      fin_cases j
      · have := congrArg (fun f : ∀ i, Ai i => f i₁) hprod
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
        exact this
      · have := congrArg (fun f : ∀ i, Ai i => f i₂) hprod
        simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at this
        exact this
    have h2le : 2 ≤ Module.finrank K (S ⧸ J) := by
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at this
      exact this
    omega
  let : Nonempty Idx := hneI
  let : Unique Idx := { default := Classical.arbitrary Idx, uniq := fun i => Subsingleton.elim _ _ }
  have hfield_quot : IsField (S ⧸ J) := by
    let ePi : (∀ i : Idx, Ai i) ≃+* Ai default :=
      { toFun := fun f => f default
        invFun := Pi.single default
        left_inv := fun f => by ext i; rw [Subsingleton.elim i default, Pi.single_eq_same]
        right_inv := fun a => Pi.single_eq_same default a
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact (eProd.toMulEquiv.trans ePi).isField (Field.toIsField (Ai default))
  have hJ_max : J.IsMaximal := Ideal.Quotient.maximal_of_isField J hfield_quot
  have hnt_S : Nontrivial S := ⟨⟨0, 1, fun h => by
    have h1 : (1 : S ⧸ J) = 0 := by rw [← map_one (Ideal.Quotient.mk J), ← h, map_zero]
    exact one_ne_zero h1⟩⟩
  have : IsLocalRing S := by
    have hint : (algebraMap R S).IsIntegral := (Algebra.IsIntegral.of_finite R S).isIntegral
    have hmax_eq : ∀ m : Ideal S, m.IsMaximal → m = J := fun m hm => by
      have hcomap : (m.comap (algebraMap R S)).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R S) hint m
      have hcomap_eq : m.comap (algebraMap R S) = maximalIdeal R :=
        IsLocalRing.eq_maximalIdeal hcomap
      have hJ_le : J ≤ m := Ideal.map_le_iff_le_comap.mpr (hcomap_eq ▸ le_rfl)
      exact (hJ_max.eq_of_le hm.ne_top hJ_le).symm
    refine IsLocalRing.of_nonunits_add fun {a c} ha hc hac => ?_
    obtain ⟨m₁, hm₁, ham₁⟩ := Ideal.exists_le_maximal (Ideal.span {a})
      (Ideal.span_singleton_eq_top.not.mpr ha)
    obtain ⟨m₂, hm₂, hcm₂⟩ := Ideal.exists_le_maximal (Ideal.span {c})
      (Ideal.span_singleton_eq_top.not.mpr hc)
    have haJ : a ∈ J := (hmax_eq m₁ hm₁) ▸ ham₁ (Ideal.subset_span rfl)
    have hcJ : c ∈ J := (hmax_eq m₂ hm₂) ▸ hcm₂ (Ideal.subset_span rfl)
    have hacJ : a + c ∈ m₁ := m₁.add_mem (ham₁ (Ideal.subset_span rfl))
      ((hmax_eq m₁ hm₁).symm ▸ hcJ)
    exact hm₁.ne_top (Ideal.eq_top_of_isUnit_mem m₁ hacJ hac)
  have hflat : Module.Flat R S := Algebra.FormallySmooth.flat_of_local R S
  have hfree : Module.Free R S := Module.free_of_flat_of_isLocalRing
  let d : ℕ := Module.finrank R S
  let b : Module.Basis (Fin d) R S := Module.finBasis R S
  have hd_le : d ≤ 1 := by
    by_contra hgt; push Not at hgt
    let bbar : Fin d → (S ⧸ J) := fun i => Ideal.Quotient.mk J (b i)
    have hspan_top : Submodule.span K (Set.range bbar) = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← b.sum_repr s, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      have h1 : Ideal.Quotient.mk J (algebraMap R S (b.repr s i)) =
          algebraMap K (S ⧸ J) (algebraMap R K (b.repr s i)) := rfl
      change Ideal.Quotient.mk J (algebraMap R S (b.repr s i)) * Ideal.Quotient.mk J (b i) ∈ _
      rw [h1, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hex_nz : ∃ i₀ : Fin d, bbar i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : (1 : S ⧸ J) = 0 := by
        have hmem : (1 : S ⧸ J) ∈ Submodule.span K (Set.range bbar) := hspan_top ▸ Submodule.mem_top
        refine Submodule.span_induction (p := fun y _ => y = 0)
          (fun x hx => by rcases hx with ⟨i, rfl⟩; exact hall i)
          rfl (fun _ _ _ _ hx hy => by rw [hx, hy, add_zero])
          (fun c _ _ hx => by rw [hx, smul_zero]) hmem
      exact one_ne_zero h1
    obtain ⟨i₀, hi₀⟩ := hex_nz
    have hne_idx : ∃ i₁ : Fin d, i₁ ≠ i₀ := ⟨⟨if i₀.val = 0 then 1 else 0, by split_ifs <;> omega⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩
    obtain ⟨i₁, hi₁⟩ := hne_idx
    have hmem_span : bbar i₁ ∈ Submodule.span K {bbar i₀} := by
      have htop1 : Submodule.span K {bbar i₀} = ⊤ := by
        have hfin1 : Module.finrank K (Submodule.span K {bbar i₀}) = 1 := by
          rw [finrank_span_singleton hi₀]
        have hle1 : Module.finrank K (Submodule.span K {bbar i₀}) ≤ Module.finrank K (S ⧸ J) :=
          Submodule.finrank_le _
        have hpos : 0 < Module.finrank K (S ⧸ J) := Module.finrank_pos
        have heq : Module.finrank K (Submodule.span K {bbar i₀}) = Module.finrank K (S ⧸ J) := by omega
        exact Submodule.eq_top_of_finrank_eq heq
      rw [htop1]; exact Submodule.mem_top
    obtain ⟨cK, hcK⟩ := Submodule.mem_span_singleton.mp hmem_span
    obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective cK
    have hdiff_J : b i₁ - r₁ • b i₀ ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have hsm : Ideal.Quotient.mk J (r₁ • b i₀) = cK • bbar i₀ := by
        rw [Algebra.smul_def, map_mul, ← hr₁]
        change algebraMap K (S ⧸ J) (algebraMap R K r₁) * bbar i₀ = _
        rw [← Algebra.smul_def]; rfl
      rw [hsm]
      change bbar i₁ - cK • bbar i₀ = 0
      rw [← hcK, sub_self]
    have hmem_J_basis : ∀ z ∈ J, ∃ m : Fin d → R, (∀ k, m k ∈ maximalIdeal R) ∧ z = ∑ k, m k • b k := by
      intro z hz
      let K_basis : Ideal S :=
        { carrier := { w | ∃ m : Fin d → R, (∀ k, m k ∈ maximalIdeal R) ∧ w = ∑ k, m k • b k }
          add_mem' := fun {u v} ⟨mu, hmu, hu⟩ ⟨mv, hmv, hv⟩ => by
            refine ⟨mu + mv, fun k => Ideal.add_mem _ (hmu k) (hmv k), ?_⟩
            rw [hu, hv, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => (add_smul _ _ _).symm
          zero_mem' := ⟨0, fun _ => Ideal.zero_mem _, by simp⟩
          smul_mem' := fun s {u} ⟨mu, hmu, hu⟩ => by
            refine ⟨fun j => ∑ k : Fin d, mu k * b.repr (s * b k) j,
              fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hmu k), ?_⟩
            rw [hu, Finset.smul_sum]
            calc ∑ k : Fin d, s • (mu k • b k)
                = ∑ k : Fin d, mu k • (∑ j : Fin d, b.repr (s * b k) j • b j) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  conv_lhs => rw [Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self,
                    RingHom.id_apply, mul_left_comm, ← b.sum_repr (s * b k)]
                  rw [Algebra.smul_def]
              _ = ∑ k : Fin d, ∑ j : Fin d, (mu k * b.repr (s * b k) j) • b j := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
              _ = ∑ j : Fin d, (∑ k : Fin d, mu k * b.repr (s * b k) j) • b j := by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul ..).symm }
      have hle : (maximalIdeal R).map (algebraMap R S) ≤ K_basis :=
        Ideal.map_le_iff_le_comap.mpr fun r hr => by
          change ∃ m : Fin d → R, (∀ k, m k ∈ maximalIdeal R) ∧ algebraMap R S r = ∑ k, m k • b k
          refine ⟨fun k => r * b.repr 1 k, fun k => Ideal.mul_mem_right _ _ hr, ?_⟩
          calc algebraMap R S r = r • (1 : S) := Algebra.algebraMap_eq_smul_one r
            _ = r • ∑ k : Fin d, b.repr 1 k • b k := by rw [b.sum_repr 1]
            _ = ∑ k : Fin d, (r * b.repr 1 k) • b k := by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
      exact hle hz
    obtain ⟨m, hm, hdiff_eq⟩ := hmem_J_basis (b i₁ - r₁ • b i₀) hdiff_J
    let g : Fin d → R := fun k =>
      (if k = i₁ then 1 else 0) - (if k = i₀ then r₁ else 0) - m k
    have hg0 : ∑ k : Fin d, g k • b k = 0 := by
      have : ∑ k : Fin d, g k • b k =
          (∑ k : Fin d, (if k = i₁ then (1 : R) else 0) • b k) -
          (∑ k : Fin d, (if k = i₀ then r₁ else 0) • b k) -
          (∑ k : Fin d, m k • b k) := by simp only [g, sub_smul, Finset.sum_sub_distrib]
      rw [this, ← hdiff_eq]
      have h1 : ∑ k : Fin d, (if k = i₁ then (1 : R) else 0) • b k = b i₁ := by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ i₁)).elim
      have h2 : ∑ k : Fin d, (if k = i₀ then r₁ else 0) • b k = r₁ • b i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [h1, h2, sub_self]
    have h1_mem : (1 : R) - m i₁ = 0 := by
      have := (Fintype.linearIndependent_iff.mp b.linearIndependent) g hg0 i₁
      simpa [g, hi₁] using this
    have hm1 : (1 : R) ∈ maximalIdeal R := by
      have hsub : (1 : R) = (1 : R) - m i₁ + m i₁ := by ring
      rw [hsub, h1_mem, zero_add]; exact hm i₁
    exact one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr hm1)
  have hd_eq : d = 1 := by
    have hpos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have h1 : (1 : S) = 0 := by
        rw [← b.sum_repr (1 : S)]
        exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
      have h1' : (1 : S ⧸ J) = 0 := by rw [← map_one (Ideal.Quotient.mk J), show (1 : S) = 0 from h1, map_zero]
      exact one_ne_zero h1'
    omega
  let b1 : Module.Basis (Fin 1) R S := hd_eq ▸ b
  have h1_eq : (1 : S) = b1.repr 1 0 • b1 0 := by
    have := (b1.sum_repr (1 : S)).symm
    simpa [Fin.sum_univ_one] using this
  obtain ⟨c, hc⟩ : ∃ c : R, b1 0 * b1 0 = c • b1 0 :=
    ⟨b1.repr (b1 0 * b1 0) 0, by
      have := (b1.sum_repr (b1 0 * b1 0)).symm
      simpa [Fin.sum_univ_one] using this⟩
  have hb0_eq : b1 0 = c • (1 : S) := by
    calc b1 0 = (1 : S) * b1 0 := (one_mul _).symm
      _ = (b1.repr 1 0 • b1 0) * b1 0 := by conv_lhs => rw [h1_eq]
      _ = b1.repr 1 0 • (b1 0 * b1 0) := by rw [smul_mul_assoc]
      _ = b1.repr 1 0 • (c • b1 0) := by rw [hc]
      _ = c • (b1.repr 1 0 • b1 0) := by rw [smul_comm]
      _ = c • (1 : S) := by rw [← h1_eq]
  have halg_surj : Function.Surjective (Algebra.ofId R S) := by
    intro s
    refine ⟨b1.repr s 0 * c, ?_⟩
    change algebraMap R S (b1.repr s 0 * c) = s
    rw [map_mul, show algebraMap R S c = c • (1 : S) from Algebra.algebraMap_eq_smul_one c,
      ← hb0_eq, show algebraMap R S (b1.repr s 0) = (b1.repr s 0) • (1 : S) from
      Algebra.algebraMap_eq_smul_one _, smul_mul_assoc, one_mul]
    have hs_eq : (b1.repr s 0) • b1 0 = s := by
      have hrepr : s = ∑ i : Fin 1, b1.repr s i • b1 i := (b1.sum_repr s).symm
      simpa [Fin.sum_univ_one] using hrepr.symm
    exact hs_eq
  have halg_inj : Function.Injective (Algebra.ofId R S) := by
    intro x y hxy
    change algebraMap R S x = algebraMap R S y at hxy
    have h0 : algebraMap R S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsmul : (x - y) • b1 0 = 0 := by
      calc (x - y) • b1 0 = (x - y) • (c • (1 : S)) := by rw [hb0_eq]
        _ = c • ((x - y) • (1 : S)) := by rw [smul_comm]
        _ = c • algebraMap R S (x - y) := by rw [← Algebra.algebraMap_eq_smul_one]
        _ = 0 := by rw [h0, smul_zero]
    have hcoord := (Fintype.linearIndependent_iff.mp b1.linearIndependent) (fun _ => x - y)
      (by simpa [Fin.sum_univ_one] using hsmul) 0
    exact sub_eq_zero.mp hcoord
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId R S) ⟨halg_inj, halg_surj⟩).symm⟩

private lemma mem_ideal_map_pow_iff_of_basis {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {I : Ideal R} {d : ℕ} (b : Module.Basis (Fin d) R S) :
    ∀ (n : ℕ) (x : S),
      x ∈ (I.map (algebraMap R S)) ^ n ↔ ∀ i : Fin d, b.equivFun x i ∈ I ^ n := by
  classical
  let J : Ideal S := I.map (algebraMap R S)
  let eS : S ≃ₗ[R] (Fin d → R) := b.equivFun
  have hmul_decomp : ∀ (u v : S), u * v = ∑ k : Fin d, ∑ l : Fin d,
      (eS u k * eS v l) • (b k * b l) := fun u v => by
    have hu : u = ∑ k : Fin d, (eS u k) • b k := (b.sum_repr u).symm
    have hv : v = ∑ l : Fin d, (eS v l) • b l := (b.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm]
  have heS_mul : ∀ (u v : S) (i : Fin d), eS (u * v) i =
      ∑ k : Fin d, ∑ l : Fin d, (eS u k * eS v l) * eS (b k * b l) i := fun u v i => by
    have h1 : eS (u * v) i = eS (∑ k : Fin d, ∑ l : Fin d, (eS u k * eS v l) • (b k * b l)) i := by
      rw [← hmul_decomp u v]
    rw [h1, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hbase : ∀ x : S, x ∈ J ↔ ∀ i : Fin d, eS x i ∈ I := by
    intro x
    constructor
    · intro hx
      let K0 : Ideal S :=
        { carrier := { z | ∀ i : Fin d, eS z i ∈ I }
          add_mem' := fun {u v} hu hv i => by
            change eS (u + v) i ∈ I; rw [map_add, Pi.add_apply]; exact Ideal.add_mem _ (hu i) (hv i)
          zero_mem' := fun i => by change eS 0 i ∈ I; rw [map_zero, Pi.zero_apply]; exact Ideal.zero_mem _
          smul_mem' := fun s {u} hu i => by
            rw [smul_eq_mul, heS_mul s u i]
            refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
            rw [mul_assoc]
            exact Ideal.mul_mem_left _ (eS s k) (Ideal.mul_mem_right _ _ (hu l)) }
      have hle : I.map (algebraMap R S) ≤ K0 :=
        Ideal.map_le_iff_le_comap.mpr fun r hr => by
          change ∀ i : Fin d, eS (algebraMap R S r) i ∈ I
          intro i
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ hr
      exact hle hx
    · intro hx
      have hx_eq : x = ∑ i : Fin d, (eS x i) • b i := (b.sum_repr x).symm
      rw [hx_eq]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      have h3 : algebraMap R S (eS x i) * b i ∈ J * (⊤ : Ideal S) :=
        Submodule.mul_mem_mul (Ideal.mem_map_of_mem _ (hx i)) Submodule.mem_top
      rwa [Ideal.mul_top] at h3
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
    exact ⟨fun _ _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩
  | succ n ih =>
    intro x
    constructor
    · intro hx i
      refine Submodule.mul_induction_on (C := fun z => eS z i ∈ I ^ (n + 1)) hx ?_ ?_
      · intro a ha c hc
        have hj := (ih a).mp ha
        have hc' := (hbase c).mp hc
        change eS (a * c) i ∈ I ^ (n + 1)
        rw [heS_mul a c i]
        refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (hj k) (hc' l))
      · intro u v hu hv
        rw [map_add, Pi.add_apply]
        exact Ideal.add_mem _ hu hv
    · intro hx
      have hx_eq : x = ∑ i : Fin d, (eS x i) • b i := (b.sum_repr x).symm
      rw [hx_eq]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hi_mem : eS x i ∈ I ^ n * I := by rw [← pow_succ]; exact hx i
      refine Submodule.mul_induction_on (C := fun r => r • b i ∈ J ^ (n + 1)) hi_mem ?_ ?_
      · intro a ha c hc
        have hab : a • b i ∈ J ^ n := (ih (a • b i)).mpr fun k => by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ ha
        have hident : (a * c) • b i = (a • b i) * algebraMap R S c := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring
        rw [hident]
        exact Ideal.mul_mem_mul hab (Ideal.mem_map_of_mem _ hc)
      · intro u v hu hv
        rw [add_smul]
        exact Ideal.add_mem _ hu hv

/-- Any finite free `R`-algebra `S` over an `I`-adically complete ring `R` with
`StrongRankCondition R` is `J`-adically complete for `J = I.map (algebraMap R S)`. -/
theorem isAdicComplete_map_of_free
    {R S : Type*} [CommRing R] [StrongRankCondition R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] {I : Ideal R} [IsAdicComplete I R] :
    IsAdicComplete (I.map (algebraMap R S)) S := by
  classical
  let d : ℕ := Module.finrank R S
  let b : Module.Basis (Fin d) R S := Module.finBasis R S
  let eS : S ≃ₗ[R] (Fin d → R) := b.equivFun
  have hcoord_mem : ∀ (n : ℕ) (x : S), x ∈ (I.map (algebraMap R S)) ^ n ↔ ∀ i : Fin d, eS x i ∈ I ^ n :=
    mem_ideal_map_pow_iff_of_basis b
  have hprec : IsPrecomplete (I.map (algebraMap R S)) S := by
    refine ⟨fun {a} ha => ?_⟩
    have hcoord : ∀ i : Fin d, ∃ r : R, ∀ n : ℕ, r - eS (a n) i ∈ I ^ n := fun i => by
      have hcauchy_i : ∀ {m n : ℕ}, m ≤ n → eS (a m) i ≡ eS (a n) i [SMOD (I ^ m • (⊤ : Ideal R))] := by
        intro m n hmn
        have hmn' := ha hmn
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hcoord_mem m] at hmn'
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        simpa [map_sub] using hmn' i
      obtain ⟨r, hr⟩ := IsAdicComplete.toIsPrecomplete.prec hcauchy_i
      exact ⟨r, fun n => by
        have h := (hr n).symm
        rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h⟩
    choose r hr using hcoord
    refine ⟨eS.symm r, fun n => ?_⟩
    symm
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hcoord_mem n]
    intro i
    rw [map_sub, eS.apply_symm_apply]
    exact hr i n
  have hhaus : IsHausdorff (I.map (algebraMap R S)) S := by
    refine ⟨fun x hx => ?_⟩
    apply eS.injective
    ext i
    rw [map_zero, Pi.zero_apply]
    have hH : IsHausdorff I R := inferInstance
    exact hH.haus (eS x i) fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      have hxn := hx n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hcoord_mem n] at hxn
      simpa using hxn i
  exact {}

end DML.TameLift
