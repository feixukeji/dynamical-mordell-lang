import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# §19.1: Cycle Segmentation and Cyclic Products of Segment Return Differentials

Formalizes the combinatorial and linear-algebraic core of `main.tex` §19.1
(lines 3941–4001):
1. `exists_next_smooth_phase`, `smoothOrbit_return_eq_add_period`, and `cycle_segmentation`:
   breaking a finite reduction cycle of length `a ≥ 1` containing at least one
   smooth phase and at most `r` singular phases into `m ≥ 1` segments between
   successive smooth phases, each of length `1 ≤ len k ≤ r + 1` with `∑ len = a`.
2. `segment_degree_lt_prime` and `cycle_rank_not_dvd_prime`:
   when `p > max 2 (δ ^ (r + 1))`, every segment length `j ≤ r + 1` satisfies
   `δ ^ j < p`, so `p` divides neither any segment degree nor the cycle return rank.
3. `stableImage`, `finrank_stableImage_mul_comm`, and `cyclicProd_stableImage_finrank_eq`:
   for any cyclic product of segment return differentials `M 0, ..., M (m - 1)`,
   the dimension of the stable image `⨅ n, range (R ^ n)` is identical at all
   smooth phases (because `AB` and `BA` have identical nonzero generalized
   eigenspace dimensions over the algebraic closure).
4. `stableImage_finrank_trichotomy_two` and `invertible_of_cyclicProd_stableImage_dim_two`:
   in dimension `2`, the common stable image dimension is `0`, `1`, or `2`; in
   dimension `2`, every cyclic return differential is invertible (`lem:interp`).
-/

noncomputable section

namespace DML.ReturnResidueClass

open Module Module.End Finset
open scoped Classical Matrix

/-! ### Part 1: Cycle segmentation and prime threshold (§19.1) -/

/-- Modular addition on `Fin a` for `a > 0`. -/
def finAddNat {a : ℕ} (ha : 0 < a) (i : Fin a) (k : ℕ) : Fin a :=
  ⟨(i.val + k) % a, Nat.mod_lt _ ha⟩

theorem finAddNat_zero {a : ℕ} (ha : 0 < a) (i : Fin a) :
    finAddNat ha i 0 = i := by
  ext
  simp [finAddNat, Nat.mod_eq_of_lt i.isLt]

theorem finAddNat_add {a : ℕ} (ha : 0 < a) (i : Fin a) (k₁ k₂ : ℕ) :
    finAddNat ha (finAddNat ha i k₁) k₂ = finAddNat ha i (k₁ + k₂) := by
  ext
  simp only [finAddNat]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem finAddNat_period {a : ℕ} (ha : 0 < a) (i : Fin a) :
    finAddNat ha i a = i := by
  ext
  simp only [finAddNat]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Lift a predicate on `Fin a` to `ℕ` by reducing modulo `a`. -/
def phaseAt {a : ℕ} (ha : 0 < a) (smooth : Fin a → Prop) (n : ℕ) : Prop :=
  smooth ⟨n % a, Nat.mod_lt _ ha⟩

theorem phaseAt_add_period {a : ℕ} (ha : 0 < a) (smooth : Fin a → Prop) (n : ℕ) :
    phaseAt ha smooth (n + a) ↔ phaseAt ha smooth n := by
  simp [phaseAt, Nat.add_mod_right]

/-- In a cycle of length `a > 0` with at most `r` non-smooth phases, from any smooth
phase `i` there is a next smooth phase in `d` steps with `1 ≤ d ≤ min a (r + 1)`. -/
theorem exists_next_smooth_phase {a r : ℕ} (ha : 0 < a)
    (smooth : Fin a → Prop)
    (hsing : (Finset.univ.filter (fun i : Fin a => ¬ smooth i)).card ≤ r)
    {i : Fin a} (hi : smooth i) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ min a (r + 1) ∧
      smooth (finAddNat ha i d) ∧
      ∀ k : ℕ, 0 < k → k < d → ¬ smooth (finAddNat ha i k) := by
  let P (d : ℕ) : Prop := 0 < d ∧ smooth (finAddNat ha i d)
  have hPa : P a := ⟨ha, by rw [finAddNat_period]; exact hi⟩
  have hd_spec : P (Nat.find ⟨a, hPa⟩) := Nat.find_spec ⟨a, hPa⟩
  have hd_le_a : Nat.find ⟨a, hPa⟩ ≤ a := Nat.find_min' ⟨a, hPa⟩ hPa
  generalize hd_def : Nat.find ⟨a, hPa⟩ = d at hd_spec hd_le_a
  refine ⟨d, hd_spec.1, le_min hd_le_a ?_, hd_spec.2, ?_⟩
  · by_contra hgt
    push Not at hgt
    let S : Finset (Fin a) := (Finset.Icc 1 (d - 1)).image (finAddNat ha i)
    have hsub : S ⊆ Finset.univ.filter (fun x : Fin a => ¬ smooth x) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hk1 : 0 < k := by omega
      have hkd : k < d := by omega
      rw [← hd_def] at hkd
      have hnotP : ¬ P k := Nat.find_min ⟨a, hPa⟩ hkd
      exact fun hsm => hnotP ⟨hk1, hsm⟩
    have hcard : S.card = d - 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
        have haux : ∀ u v : ℕ, u ≤ v → v ≤ d - 1 →
            finAddNat ha i u = finAddNat ha i v → u = v := by
          intro u v huv hv_le hEq
          have hdiff : finAddNat ha i v = finAddNat ha (finAddNat ha i u) (v - u) := by
            have h1 : v = u + (v - u) := by omega
            calc finAddNat ha i v
                = finAddNat ha i (u + (v - u)) := congrArg (finAddNat ha i) h1
              _ = finAddNat ha (finAddNat ha i u) (v - u) := (finAddNat_add ha i u (v - u)).symm
          have heq : finAddNat ha (finAddNat ha i u) (v - u) = finAddNat ha i u :=
            hdiff.symm.trans hEq.symm
          have hmod : ((i.val + u) % a + (v - u)) % a = (i.val + u) % a := by
            have := congrArg Fin.val heq
            simpa [finAddNat, Nat.add_mod] using this
          have h1 : (i.val + u) % a < a := Nat.mod_lt _ ha
          have h2 : v - u < a := by have := hd_le_a; omega
          by_cases hlt : (i.val + u) % a + (v - u) < a
          · rw [Nat.mod_eq_of_lt hlt] at hmod
            omega
          · have hge : a ≤ (i.val + u) % a + (v - u) := by omega
            have hlt' : (i.val + u) % a + (v - u) - a < a := by omega
            have heq' : ((i.val + u) % a + (v - u) - a) % a = (i.val + u) % a + (v - u) - a :=
              Nat.mod_eq_of_lt hlt'
            rw [← Nat.mod_eq_sub_mod hge, hmod] at heq'
            omega
        rcases le_total y x with hyx | hxy_le
        · exact (haux y x hyx hx.2 hxy.symm).symm
        · exact haux x y hxy_le hy.2 hxy
    have := Finset.card_le_card hsub
    omega
  · intro k hk0 hkd
    rw [← hd_def] at hkd
    have hnotP : ¬ P k := Nat.find_min ⟨a, hPa⟩ hkd
    exact fun hsm => hnotP ⟨hk0, hsm⟩

/-- Minimality of the next smooth phase: any smooth `k ∈ (n, n + d]` equals `n + d`. -/
theorem eq_next_smooth_of_le {a : ℕ} (ha : 0 < a)
    (smooth : Fin a → Prop) {n d k : ℕ}
    (hd_min : ∀ j, 0 < j → j < d → ¬ phaseAt ha smooth (n + j))
    (hk_gt : n < k) (hk_le : k ≤ n + d) (hk_sm : phaseAt ha smooth k) :
    k = n + d := by
  by_contra hne
  have hlt : k - n < d := by omega
  have hpos : 0 < k - n := by omega
  have hnot : ¬ phaseAt ha smooth (n + (k - n)) := hd_min (k - n) hpos hlt
  rw [Nat.add_sub_of_le hk_gt.le] at hnot
  exact hnot hk_sm

/-- The next-smooth-phase orbit starting from a smooth index `n₀` returns to `n₀ + a`
for the first time in `m ≥ 1` strictly increasing steps, with step lengths in
`[1, min a (r + 1)]` summing to `a`. -/
theorem smoothOrbit_return_eq_add_period {a r : ℕ} (ha : 0 < a)
    (smooth : Fin a → Prop)
    (hsing : (Finset.univ.filter (fun i : Fin a => ¬ smooth i)).card ≤ r)
    {n₀ : ℕ} (hn₀ : phaseAt ha smooth n₀) :
    ∃ (m : ℕ) (len : Fin m → ℕ),
      0 < m ∧
      (∀ k : Fin m, 1 ≤ len k ∧ len k ≤ min a (r + 1)) ∧
      (∑ k : Fin m, len k = a) ∧
      (∀ k : Fin m, phaseAt ha smooth (n₀ + ∑ j ∈ Finset.univ.filter (· < k), len j)) := by
  let step (n : ℕ) : ℕ :=
    if h : phaseAt ha smooth n then
      Classical.choose (exists_next_smooth_phase ha smooth hsing (i := ⟨n % a, Nat.mod_lt _ ha⟩) h)
    else 0
  have hstep_spec : ∀ n, phaseAt ha smooth n →
      1 ≤ step n ∧ step n ≤ min a (r + 1) ∧
      phaseAt ha smooth (n + step n) ∧
      (∀ j, 0 < j → j < step n → ¬ phaseAt ha smooth (n + j)) := by
    intro n hn
    have h := Classical.choose_spec
      (exists_next_smooth_phase ha smooth hsing (i := ⟨n % a, Nat.mod_lt _ ha⟩) hn)
    have hstep_eq : step n = Classical.choose
        (exists_next_smooth_phase ha smooth hsing (i := ⟨n % a, Nat.mod_lt _ ha⟩) hn) := by
      simp only [step, hn, ↓reduceDIte]
    rw [hstep_eq]
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · dsimp only [phaseAt]
      have heq : (⟨(n + Classical.choose
          (exists_next_smooth_phase ha smooth hsing (i := ⟨n % a, Nat.mod_lt _ ha⟩) hn)) % a,
          Nat.mod_lt _ ha⟩ : Fin a) =
          finAddNat ha ⟨n % a, Nat.mod_lt _ ha⟩
            (Classical.choose (exists_next_smooth_phase ha smooth hsing
              (i := ⟨n % a, Nat.mod_lt _ ha⟩) hn)) := by
        ext; simp [finAddNat, Nat.add_mod]
      rw [heq]; exact h.2.2.1
    · intro j hj0 hjd
      dsimp only [phaseAt]
      have heq : (⟨(n + j) % a, Nat.mod_lt _ ha⟩ : Fin a) =
          finAddNat ha ⟨n % a, Nat.mod_lt _ ha⟩ j := by
        ext; simp [finAddNat, Nat.add_mod]
      rw [heq]; exact h.2.2.2 j hj0 hjd
  have hstep_pos_of_sm : ∀ n, phaseAt ha smooth n → 1 ≤ step n :=
    fun n hn => (hstep_spec n hn).1
  let orb : ℕ → ℕ := Nat.rec n₀ (fun _ prev => prev + step prev)
  have horb_sm : ∀ k, phaseAt ha smooth (orb k) := by
    intro k
    induction k with
    | zero => exact hn₀
    | succ k ih =>
      change phaseAt ha smooth (orb k + step (orb k))
      exact (hstep_spec (orb k) ih).2.2.1
  have horb_strict : StrictMono orb := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    change orb k < orb k + step (orb k)
    have := hstep_pos_of_sm (orb k) (horb_sm k)
    omega
  have hex_ge : ∃ k, n₀ + a ≤ orb k := ⟨a, by
    have : ∀ k, n₀ + k ≤ orb k := fun k => by
      induction k with
      | zero => simp [orb]
      | succ k ih =>
        change n₀ + (k + 1) ≤ orb k + step (orb k)
        have := hstep_pos_of_sm (orb k) (horb_sm k)
        omega
    exact this a⟩
  have hm_pos : 0 < @Nat.find _ (Classical.decPred _) hex_ge := by
    by_contra h0
    have hm0 : @Nat.find _ (Classical.decPred _) hex_ge = 0 := by omega
    have hge : n₀ + a ≤ orb 0 := hm0 ▸ @Nat.find_spec _ (Classical.decPred _) hex_ge
    change n₀ + a ≤ n₀ at hge
    omega
  generalize hm_def : @Nat.find _ (Classical.decPred _) hex_ge = m
  have hm_pos' : 0 < m := hm_def ▸ hm_pos
  have hm_eq : orb m = n₀ + a := by
    have hge : n₀ + a ≤ orb m := hm_def ▸ @Nat.find_spec _ (Classical.decPred _) hex_ge
    have hlt : orb (m - 1) < n₀ + a := by
      have hm1 : m - 1 < @Nat.find _ (Classical.decPred _) hex_ge := by omega
      have hnot := @Nat.find_min _ (Classical.decPred _) hex_ge (m := m - 1) hm1
      omega
    have horb_m : orb m = orb (m - 1) + step (orb (m - 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [horb_m] at hge ⊢
    exact (eq_next_smooth_of_le (d := step (orb (m - 1))) ha smooth
      (fun j hj0 hjd => (hstep_spec (orb (m - 1)) (horb_sm (m - 1))).2.2.2 j hj0 hjd)
      (by omega) hge ((phaseAt_add_period ha smooth n₀).mpr hn₀)).symm
  have hsum_range : ∀ n : ℕ, ∑ k ∈ Finset.range n, step (orb k) = orb n - n₀ := by
    intro n
    induction n with
    | zero => simp [orb]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hlt : n₀ ≤ orb n := horb_strict.monotone (Nat.zero_le n)
      have hlt2 : orb n < orb (n + 1) := horb_strict (Nat.lt_succ_self n)
      change (orb n - n₀) + step (orb n) = (orb n + step (orb n)) - n₀
      omega
  refine ⟨m, fun k => step (orb k.val), hm_pos', ?_, ?_, ?_⟩
  · intro k
    exact ⟨hstep_pos_of_sm _ (horb_sm k.val), (hstep_spec _ (horb_sm k.val)).2.1⟩
  · have htot : ∑ k : Fin m, step (orb k.val) = ∑ k ∈ Finset.range m, step (orb k) := by
      simp only [Fin.sum_univ_eq_sum_range (fun k => step (orb k))]
    rw [htot, hsum_range m, hm_eq]
    omega
  · intro k
    have hsum : ∑ j ∈ Finset.univ.filter (· < k), step (orb j.val) =
        ∑ j ∈ Finset.range k.val, step (orb j) := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨⟨j, lt_trans hj k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      · intro _ _; rfl
    have h0 : n₀ ≤ orb k.val := horb_strict.monotone (Nat.zero_le k.val)
    rw [hsum, hsum_range k.val, Nat.add_sub_of_le h0]
    exact horb_sm k.val

/-- Break a cycle of length `a > 0` with at least one smooth phase `i₀` and at most `r`
singular phases into `m ≥ 1` segments between successive smooth phases, each of
length `1 ≤ len k ≤ r + 1`, summing to `a`. -/
theorem cycle_segmentation {a r : ℕ} (ha : 0 < a)
    (smooth : Fin a → Prop)
    (i₀ : Fin a) (hi₀ : smooth i₀)
    (hsing : (Finset.univ.filter (fun i : Fin a => ¬ smooth i)).card ≤ r) :
    ∃ (m : ℕ) (len : Fin m → ℕ),
      0 < m ∧
      (∀ k : Fin m, 1 ≤ len k ∧ len k ≤ r + 1) ∧
      (∑ k : Fin m, len k = a) ∧
      (∀ k : Fin m, smooth (finAddNat ha i₀ (∑ j ∈ Finset.univ.filter (· < k), len j))) := by
  have hn₀ : phaseAt ha smooth i₀.val := by
    simpa [phaseAt, Nat.mod_eq_of_lt i₀.isLt] using hi₀
  obtain ⟨m, len, hm, hlen, hsum, hsm⟩ :=
    smoothOrbit_return_eq_add_period (r := r) ha smooth hsing hn₀
  refine ⟨m, len, hm, ?_, hsum, ?_⟩
  · intro k
    exact ⟨(hlen k).1, (hlen k).2.trans (min_le_right _ _)⟩
  · intro k
    exact hsm k

/-- Under the prime threshold `p > max(2, δ^(r + 1))` with `δ ≥ 1`, we have `2 < p`,
`δ < p`, and `δ ^ j < p` for every segment length `j ≤ r + 1`. -/
theorem segment_degree_lt_prime {p δ r j : ℕ} (hδ : 1 ≤ δ)
    (hthresh : max 2 (δ ^ (r + 1)) < p) (hj : j ≤ r + 1) :
    2 < p ∧ δ < p ∧ δ ^ j < p ∧ ¬ p ∣ δ ^ j := by
  have hp2 : 2 < p := lt_of_le_of_lt (le_max_left _ _) hthresh
  have hδr : δ ^ (r + 1) < p := lt_of_le_of_lt (le_max_right _ _) hthresh
  have hδp : δ < p := by
    have hle : δ ≤ δ ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) δ
    exact lt_of_le_of_lt hle hδr
  have hδj : δ ^ j < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hδ hj) hδr
  have hndvd : ¬ p ∣ δ ^ j := Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hδ) hδj
  exact ⟨hp2, hδp, hδj, hndvd⟩

/-- Product of positive segment degrees `1 ≤ b k ≤ δ ^ (len k)` is not divisible by `p`
when `p > max(2, δ^(r + 1))`. -/
theorem cycle_rank_not_dvd_prime {p δ m : ℕ} (hp : p.Prime) (hδ : 1 ≤ δ)
    (hthresh : max 2 (δ ^ (r + 1)) < p)
    (len b : Fin m → ℕ) (hlen : ∀ k, len k ≤ r + 1)
    (hb_pos : ∀ k, 1 ≤ b k) (hb : ∀ k, b k ≤ δ ^ (len k)) :
    (∀ k, ¬ p ∣ b k) ∧ ¬ p ∣ ∏ k, b k := by
  have hnd : ∀ k, ¬ p ∣ b k := fun k =>
    Nat.not_dvd_of_pos_of_lt (hb_pos k)
      (lt_of_le_of_lt (hb k) (segment_degree_lt_prime hδ hthresh (hlen k)).2.2.1)
  refine ⟨hnd, ?_⟩
  rw [Prime.dvd_finsetProd_iff hp.prime]
  rintro ⟨k, _, hk⟩
  exact hnd k hk

/-! ### Part 2: Stable image and `AB` vs `BA` nonzero eigenvalue multiplicity -/

/-- The stable image of an endomorphism `f`: the intersection of all forward images
`range (f ^ n)`. -/
def stableImage {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) : Submodule K V :=
  ⨅ n : ℕ, LinearMap.range (f ^ n)

theorem mem_stableImage_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (v : V) :
    v ∈ stableImage f ↔ ∀ n : ℕ, v ∈ LinearMap.range (f ^ n) :=
  Submodule.mem_iInf _

theorem stableImage_le_range_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (n : ℕ) :
    stableImage f ≤ LinearMap.range (f ^ n) :=
  iInf_le _ n

theorem range_pow_antitone {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) {m n : ℕ} (h : m ≤ n) :
    LinearMap.range (f ^ n) ≤ LinearMap.range (f ^ m) := by
  have hsub : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  rw [hsub, pow_add]
  rintro _ ⟨x, rfl⟩
  exact ⟨(f ^ (n - m)) x, by simp [Module.End.mul_apply]⟩

/-- Fitting stabilization: in a finite-dimensional space of dimension `d`, the
stable image equals `range (f ^ d)`. -/
theorem stableImage_eq_range_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    stableImage f = LinearMap.range (f ^ (finrank K V)) := by
  apply le_antisymm (stableImage_le_range_pow f _)
  have hstab_of_eq : ∀ k : ℕ,
      LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) →
      ∀ n : ℕ, k ≤ n → LinearMap.range (f ^ n) = LinearMap.range (f ^ k) := by
    intro k hk n hkn
    induction n with
    | zero =>
      have : k = 0 := by omega
      subst this; rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hkn with hEq | hLt
      · rw [hEq]
      · have hn : k ≤ n := by omega
        refine le_antisymm ((range_pow_antitone f (Nat.le_succ n)).trans (ih hn).le) ?_
        intro y hy
        have hy1 : y ∈ LinearMap.range (f ^ (k + 1)) := hk ▸ hy
        obtain ⟨x, hx⟩ := hy1
        have hmem : (f ^ k) x ∈ LinearMap.range (f ^ k) := ⟨x, rfl⟩
        rw [← ih hn] at hmem
        obtain ⟨z, hz⟩ := hmem
        refine ⟨z, ?_⟩
        rw [pow_succ', Module.End.mul_apply, hz, ← hx, pow_succ', Module.End.mul_apply]
  by_contra hnotle
  have hex_eq : ∃ k ≤ finrank K V,
      LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ finrank K V,
        LinearMap.range (f ^ (k + 1)) < LinearMap.range (f ^ k) := fun k hk =>
      lt_of_le_of_ne (range_pow_antitone f (Nat.le_succ k)) (hno k hk)
    have hdim_drop : ∀ n ≤ finrank K V + 1,
        finrank K (LinearMap.range (f ^ n)) + n ≤ finrank K V := by
      intro n hn
      induction n with
      | zero =>
        rw [add_zero, pow_zero, Module.End.one_eq_id]
        exact Submodule.finrank_le (LinearMap.range LinearMap.id)
      | succ n ih =>
        have h1 := ih (by omega)
        have hlt := hstrict n (by omega)
        have hfin : finrank K (LinearMap.range (f ^ (n + 1))) <
            finrank K (LinearMap.range (f ^ n)) := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    have := hdim_drop (finrank K V + 1) le_rfl
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hex_eq
  have hle_k : LinearMap.range (f ^ (finrank K V)) ≤ LinearMap.range (f ^ k) := by
    rw [← hstab_of_eq k hk_eq (finrank K V) hk_le]
  refine hnotle (le_iInf fun n => ?_)
  rcases le_or_gt k n with hkn | hnk
  · rw [hstab_of_eq k hk_eq n hkn]
    exact hle_k
  · exact range_pow_antitone f (show n ≤ finrank K V from (lt_of_lt_of_le hnk hk_le).le)

/-- An endomorphism `f` is injective on its maximal generalized eigenspace for any
nonzero scalar `μ ≠ 0`. -/
theorem injective_on_maxGenEigenspace_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (f : Module.End K V) {μ : K} (hμ : μ ≠ 0)
    {v : V} (hv : v ∈ f.maxGenEigenspace μ) (hfv : f v = 0) : v = 0 := by
  have hpow : ∀ n : ℕ, ((f - μ • 1) ^ n) v = (-μ) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hfv, zero_sub,
        smul_neg, smul_smul, pow_succ']
      simp [mul_comm]
  rw [mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  rw [hpow k] at hk
  have hne : (-μ) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hμ)
  exact (smul_eq_zero.mp hk).resolve_left hne

/-- Commutation identity `B ∘ (A * B - μ • 1)^n = (B * A - μ • 1)^n ∘ B`. -/
private theorem comp_mul_sub_pow_B {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A B : Module.End K V) (μ : K) (n : ℕ) (v : V) :
    B (((A * B - μ • 1) ^ n) v) = (((B * A - μ • 1) ^ n) (B v)) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have hcomm : ∀ u : V, B ((A * B - μ • 1) u) = (B * A - μ • 1) (B u) := fun u => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, map_smul]
    rw [pow_succ', Module.End.mul_apply, hcomm, ih, ← Module.End.mul_apply, ← pow_succ']

/-- Commutation identity `A ∘ (B * A - μ • 1)^n = (A * B - μ • 1)^n ∘ A`. -/
private theorem comp_mul_sub_pow_A {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A B : Module.End K V) (μ : K) (n : ℕ) (w : V) :
    A (((B * A - μ • 1) ^ n) w) = (((A * B - μ • 1) ^ n) (A w)) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have hcomm : ∀ u : V, A ((B * A - μ • 1) u) = (A * B - μ • 1) (A u) := fun u => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, map_smul]
    rw [pow_succ', Module.End.mul_apply, hcomm, ih, ← Module.End.mul_apply, ← pow_succ']

/-- `B` maps `(A * B).maxGenEigenspace μ` into `(B * A).maxGenEigenspace μ` injectively
whenever `μ ≠ 0`, and symmetrically `A` maps `(B * A).maxGenEigenspace μ` into
`(A * B).maxGenEigenspace μ` injectively. -/
private theorem mapsTo_maxGenEigenspace_injective_B {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (A B : Module.End K V) {μ : K} (hμ : μ ≠ 0) :
    ∃ hmaps : ∀ v ∈ (A * B).maxGenEigenspace μ, B v ∈ (B * A).maxGenEigenspace μ,
      Function.Injective (B.restrict hmaps) := by
  have hmaps : ∀ v ∈ (A * B).maxGenEigenspace μ, B v ∈ (B * A).maxGenEigenspace μ := by
    intro v hv
    rw [mem_maxGenEigenspace] at hv ⊢
    obtain ⟨n, hn⟩ := hv
    exact ⟨n, by rw [← comp_mul_sub_pow_B, hn, map_zero]⟩
  refine ⟨hmaps, ?_⟩
  intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
  apply Subtype.ext
  change v₁ = v₂
  have hBv : B (v₁ - v₂) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hEq
  have hv_sub : v₁ - v₂ ∈ (A * B).maxGenEigenspace μ := Submodule.sub_mem _ hv₁ hv₂
  rw [mem_maxGenEigenspace] at hv_sub
  obtain ⟨k, hk⟩ := hv_sub
  have hpow : ∀ j : ℕ, ((A * B - μ • 1) ^ j) (v₁ - v₂) = (-μ) ^ j • (v₁ - v₂) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
        hBv, map_zero, zero_sub, smul_neg, smul_smul, pow_succ']
      simp [mul_comm]
  rw [hpow k] at hk
  have hne : (-μ) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hμ)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hk).resolve_left hne)

private theorem mapsTo_maxGenEigenspace_injective_A {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (A B : Module.End K V) {μ : K} (hμ : μ ≠ 0) :
    ∃ hmaps : ∀ w ∈ (B * A).maxGenEigenspace μ, A w ∈ (A * B).maxGenEigenspace μ,
      Function.Injective (A.restrict hmaps) := by
  have hmaps : ∀ w ∈ (B * A).maxGenEigenspace μ, A w ∈ (A * B).maxGenEigenspace μ := by
    intro w hw
    rw [mem_maxGenEigenspace] at hw ⊢
    obtain ⟨n, hn⟩ := hw
    exact ⟨n, by rw [← comp_mul_sub_pow_A, hn, map_zero]⟩
  refine ⟨hmaps, ?_⟩
  intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hEq
  apply Subtype.ext
  change w₁ = w₂
  have hAw : A (w₁ - w₂) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hEq
  have hw_sub : w₁ - w₂ ∈ (B * A).maxGenEigenspace μ := Submodule.sub_mem _ hw₁ hw₂
  rw [mem_maxGenEigenspace] at hw_sub
  obtain ⟨k, hk⟩ := hw_sub
  have hpow : ∀ j : ℕ, ((B * A - μ • 1) ^ j) (w₁ - w₂) = (-μ) ^ j • (w₁ - w₂) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
        hAw, map_zero, zero_sub, smul_neg, smul_smul, pow_succ']
      simp [mul_comm]
  rw [hpow k] at hk
  have hne : (-μ) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hμ)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hk).resolve_left hne)

/-- For any `A, B : End K V` and `μ ≠ 0`, `(A * B).maxGenEigenspace μ` and
`(B * A).maxGenEigenspace μ` have the exact same dimension. -/
theorem finrank_maxGenEigenspace_mul_comm {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A B : Module.End K V) {μ : K} (hμ : μ ≠ 0) :
    finrank K ((A * B).maxGenEigenspace μ) = finrank K ((B * A).maxGenEigenspace μ) := by
  obtain ⟨hAB, hinjAB⟩ := mapsTo_maxGenEigenspace_injective_B A B hμ
  obtain ⟨hBA, hinjBA⟩ := mapsTo_maxGenEigenspace_injective_A A B hμ
  have hle1 : finrank K ((A * B).maxGenEigenspace μ) ≤
      finrank K ((B * A).maxGenEigenspace μ) :=
    LinearMap.finrank_le_finrank_of_injective (f := B.restrict hAB) hinjAB
  have hle2 : finrank K ((B * A).maxGenEigenspace μ) ≤
      finrank K ((A * B).maxGenEigenspace μ) :=
    LinearMap.finrank_le_finrank_of_injective (f := A.restrict hBA) hinjBA
  exact le_antisymm hle1 hle2

/-- Dimension of a finite independent supremum equals the sum of dimensions. -/
private theorem finrank_biSup_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p : ι → Submodule K V)
    (hp : iSupIndep p) (S : Finset ι) :
    finrank K (⨆ i ∈ S, p i : Submodule K V) = ∑ i ∈ S, finrank K (p i) := by
  induction S using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), p i : Submodule K V) = (⊥ : Submodule K V) := by simp
    rw [hbot, Finset.sum_empty, finrank_bot]
  | @insert a s ha ih =>
    have hsup : (⨆ i ∈ insert a s, p i : Submodule K V) =
        p a ⊔ (⨆ i ∈ s, p i : Submodule K V) :=
      Finset.iSup_insert a s p
    have hdisj : Disjoint (p a) (⨆ i ∈ s, p i : Submodule K V) := by
      have hle : (⨆ i ∈ s, p i : Submodule K V) ≤ ⨆ (i : ι) (_ : i ≠ a), p i :=
        iSup₂_le fun i hi => le_iSup₂_of_le i (fun h => ha (h ▸ hi)) le_rfl
      exact (hp a).mono_right hle
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i : Submodule K V)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd
    rw [hsup, hadd, ih, Finset.sum_insert ha]

/-- Any `iSup` of submodules of a finite-dimensional vector space equals a finite
sub-supremum (extracting a `Finset` covering a finite basis). -/
private theorem exists_finset_iSup_eq_of_iSup_eq_top {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : ι → Submodule K V) (htop : ⨆ i, p i = ⊤) :
    ∃ S : Finset ι, (⨆ i ∈ S, p i : Submodule K V) = ⊤ := by
  let b := Module.finBasis K V
  have hmem : ∀ j : Fin (finrank K V), ∃ S : Finset ι, b j ∈ (⨆ i ∈ S, p i : Submodule K V) := by
    intro j
    have hj : b j ∈ ⨆ i, p i := htop ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hj
    obtain ⟨c, hc1, hc2⟩ := hj
    exact ⟨c.support, by
      rw [← hc2, Finsupp.sum]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hle : p i ≤ (⨆ j ∈ c.support, p j : Submodule K V) :=
        le_iSup₂ (f := fun j (_ : j ∈ c.support) => p j) i hi
      exact hle (hc1 i)⟩
  choose Sj hSj using hmem
  refine ⟨Finset.univ.biUnion Sj, ?_⟩
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j : Fin (finrank K V), b.repr v j • b j := (b.sum_repr v).symm
  rw [hv]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have hle : (⨆ i ∈ Sj j, p i : Submodule K V) ≤
      (⨆ i ∈ Finset.univ.biUnion Sj, p i : Submodule K V) :=
    iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩) le_rfl
  exact hle (hSj j)

/-- Over an algebraically closed field, there is a finite set `S` of eigenvalues
containing `0` whose generalized eigenspaces span `V` and have dimensions summing
to `finrank K V`. -/
theorem exists_finset_maxGenEigenspace_sum {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    ∃ S : Finset K,
      finrank K (f.maxGenEigenspace 0) +
        ∑ μ ∈ S.erase 0, finrank K (f.maxGenEigenspace μ) = finrank K V := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_iSup_eq_of_iSup_eq_top f.maxGenEigenspace
    (iSup_maxGenEigenspace_eq_top f)
  let S : Finset K := insert 0 S₀
  have hiSup : (⨆ μ ∈ S, f.maxGenEigenspace μ : Submodule K V) = ⊤ := by
    rw [eq_top_iff, ← hS₀]
    exact iSup₂_le fun μ hμ => le_iSup₂_of_le μ (Finset.mem_insert_of_mem hμ) le_rfl
  have hsum : ∑ μ ∈ S, finrank K (f.maxGenEigenspace μ) = finrank K V := by
    rw [← finrank_biSup_of_iSupIndep f.maxGenEigenspace (independent_maxGenEigenspace f) S,
      hiSup, finrank_top]
  rw [← Finset.add_sum_erase S _ (Finset.mem_insert_self 0 S₀)] at hsum
  exact ⟨S, hsum⟩

/-- Over an algebraically closed field, `stableImage f` equals the supremum of all
nonzero maximal generalized eigenspaces, and its dimension equals the sum of their
dimensions (the number of nonzero eigenvalues counted with algebraic multiplicity). -/
theorem stableImage_eq_iSup_maxGenEigenspace_ne_zero {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    stableImage f = (⨆ (μ : K) (_ : μ ≠ 0), f.maxGenEigenspace μ : Submodule K V) := by
  have hle : (⨆ (μ : K) (_ : μ ≠ 0), f.maxGenEigenspace μ : Submodule K V) ≤ stableImage f := by
    refine iSup₂_le fun μ hμ => ?_
    have hmaps : ∀ x ∈ f.maxGenEigenspace μ, f x ∈ f.maxGenEigenspace μ :=
      fun x hx => mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
    have hinj : Function.Injective (f.restrict hmaps) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hEq
      apply Subtype.ext
      have hsub : f (x - y) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hEq
      exact sub_eq_zero.mp (injective_on_maxGenEigenspace_of_ne_zero f hμ
        (Submodule.sub_mem _ hx hy) hsub)
    have hsurj : Function.Surjective (f.restrict hmaps) :=
      LinearMap.surjective_of_injective hinj
    have hsurj_pow : ∀ n : ℕ, Function.Surjective ((f.restrict hmaps) ^ n) := by
      intro n
      induction n with
      | zero => exact Function.surjective_id
      | succ n ih =>
        intro x
        obtain ⟨y, hy⟩ := hsurj x
        obtain ⟨z, hz⟩ := ih y
        refine ⟨z, ?_⟩
        rw [pow_succ', Module.End.mul_apply, hz, hy]
    intro v hv
    rw [mem_stableImage_iff]
    intro n
    obtain ⟨⟨x, hx⟩, hxv⟩ := hsurj_pow n ⟨v, hv⟩
    refine ⟨x, ?_⟩
    have hpow_coe : ∀ k (u : f.maxGenEigenspace μ),
        (((f.restrict hmaps) ^ k) u : V) = (f ^ k) u.1 := by
      intro k
      induction k with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change f ((((f.restrict hmaps) ^ k) u) : V) = f ((f ^ k) u.1)
        rw [ih u]
    have hval : (((f.restrict hmaps) ^ n) ⟨x, hx⟩ : V) = v := congrArg Subtype.val hxv
    rw [hpow_coe n ⟨x, hx⟩] at hval
    exact hval
  have hfin_eq : finrank K (stableImage f) =
      finrank K (⨆ (μ : K) (_ : μ ≠ 0), f.maxGenEigenspace μ : Submodule K V) := by
    obtain ⟨S, hS⟩ := exists_finset_maxGenEigenspace_sum f
    have hker_eq : LinearMap.ker (f ^ finrank K V) = f.maxGenEigenspace 0 := by
      rw [maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
        zero_smul, sub_zero]
    have hdim_add : finrank K (stableImage f) + finrank K (f.maxGenEigenspace 0) = finrank K V := by
      rw [← hker_eq, stableImage_eq_range_finrank]
      exact LinearMap.finrank_range_add_finrank_ker (f ^ finrank K V)
    let S' := S.erase 0
    have hle' : (⨆ μ ∈ S', f.maxGenEigenspace μ : Submodule K V) ≤
        (⨆ (μ : K) (_ : μ ≠ 0), f.maxGenEigenspace μ : Submodule K V) :=
      iSup₂_le fun μ hμ => le_iSup₂_of_le μ (Finset.mem_erase.mp hμ).1 le_rfl
    apply le_antisymm
    · have h1 : finrank K (⨆ μ ∈ S', f.maxGenEigenspace μ : Submodule K V) ≤
          finrank K (⨆ (μ : K) (_ : μ ≠ 0), f.maxGenEigenspace μ : Submodule K V) :=
        Submodule.finrank_mono hle'
      rw [finrank_biSup_of_iSupIndep f.maxGenEigenspace (independent_maxGenEigenspace f) S'] at h1
      dsimp only [S'] at h1
      omega
    · exact Submodule.finrank_mono hle
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq.symm).symm

theorem finrank_stableImage_eq_sum_nonzero_eigs {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    ∃ S : Finset K,
      (∀ μ : K, f.maxGenEigenspace μ ≠ ⊥ → μ ≠ 0 → μ ∈ S) ∧
      finrank K (stableImage f) = ∑ μ ∈ S.erase 0, finrank K (f.maxGenEigenspace μ) := by
  have : Fintype { μ : K // f.maxGenEigenspace μ ≠ ⊥ } :=
    (independent_maxGenEigenspace f).fintypeNeBotOfFiniteDimensional
  let S : Finset K := Finset.univ.image (fun x : { μ : K // f.maxGenEigenspace μ ≠ ⊥ } => x.1)
  have hmemS : ∀ μ : K, f.maxGenEigenspace μ ≠ ⊥ → μ ∈ S := by
    intro μ h
    exact Finset.mem_image.mpr ⟨⟨μ, h⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨S₀, hS₀⟩ := exists_finset_maxGenEigenspace_sum f
  refine ⟨S ∪ S₀, fun μ hne _ => Finset.mem_union_left _ (hmemS μ hne), ?_⟩
  rw [stableImage_eq_iSup_maxGenEigenspace_ne_zero f]
  let Sall := S ∪ S₀
  have hsup_eq : (⨆ (μ : K) (_ : μ ≠ 0), f.maxGenEigenspace μ : Submodule K V) =
      (⨆ μ ∈ Sall.erase 0, f.maxGenEigenspace μ : Submodule K V) := by
    apply le_antisymm
    · refine iSup₂_le fun μ hμ => ?_
      by_cases hbot : f.maxGenEigenspace μ = ⊥
      · rw [hbot]; exact bot_le
      · exact le_iSup₂_of_le μ
          (Finset.mem_erase.mpr ⟨hμ, Finset.mem_union_left _ (hmemS μ hbot)⟩) le_rfl
    · exact iSup₂_le fun μ hμ => le_iSup₂_of_le μ (Finset.mem_erase.mp hμ).1 le_rfl
  rw [hsup_eq, finrank_biSup_of_iSupIndep f.maxGenEigenspace (independent_maxGenEigenspace f)]

/-- From `A.rank = r`, there exist `r` columns of `A` whose submatrix `A.submatrix id τ`
has rank `r` (and `r` rows forming an invertible `r × r` submatrix). -/
private theorem exists_invertible_submatrix_of_rank {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (σ τ : Fin A.rank ↪ Fin n), (A.submatrix σ τ).det ≠ 0 := by
  -- First extract `A.rank` linearly independent columns of `A`.
  let v : Fin n → (Fin n → K) := fun j => A.col j
  obtain ⟨I, hI_sub : I ⊆ Set.range v, hI_span, hI_ind⟩ :=
    exists_linearIndependent K (Set.range v)
  have : Finite I := Set.Finite.to_subtype ((Set.finite_range v).subset hI_sub)
  have hI_fin : I.Finite := Set.toFinite I
  let Iset : Finset (Fin n → K) := hI_fin.toFinset
  have hmemI : ∀ x, x ∈ Iset ↔ x ∈ I := fun x => Set.Finite.mem_toFinset hI_fin
  have hli_col : LinearIndependent K (fun x : Iset => (x.1 : Fin n → K)) :=
    hI_ind.comp (fun x : Iset => ⟨x.1, (hmemI x).mp x.2⟩)
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hcardI : Fintype.card Iset = A.rank := by
    have hsp : Submodule.span K (Set.range (fun x : Iset => (x.1 : Fin n → K))) =
        Submodule.span K (Set.range v) := by
      have hrng : Set.range (fun x : Iset => (x.1 : Fin n → K)) = I := by
        ext y; simp only [Set.mem_range]
        exact ⟨fun ⟨⟨x, hx⟩, h⟩ => h ▸ (hmemI x).mp hx, fun hy => ⟨⟨y, (hmemI y).mpr hy⟩, rfl⟩⟩
      rw [hrng]
      simpa [Iset, Set.Finite.coe_toFinset] using hI_span
    have h1 : finrank K (Submodule.span K (Set.range (fun x : Iset => (x.1 : Fin n → K)))) =
        Fintype.card Iset := Module.finrank_eq_card_basis (Module.Basis.span hli_col)
    rw [hsp, ← A.rank_eq_finrank_span_cols] at h1
    exact h1.symm
  let eI : Fin A.rank ≃ Iset := (Fintype.equivFinOfCardEq hcardI).symm
  have hpick : ∀ k : Fin A.rank, ∃ j : Fin n, A.col j = (eI k).1 := fun k =>
    hI_sub ((hmemI _).mp (eI k).2)
  choose τf hτf using hpick
  have hτ_inj : Function.Injective τf := by
    intro a b h
    apply eI.injective
    apply Subtype.ext
    rw [← hτf a, ← hτf b, h]
  let τ : Fin A.rank ↪ Fin n := ⟨τf, hτ_inj⟩
  have hli_cols : LinearIndependent K (fun k : Fin A.rank => A.col (τ k)) := by
    have heq : (fun k : Fin A.rank => A.col (τ k)) = (fun x : Iset => (x.1 : Fin n → K)) ∘ eI := by
      funext k; exact hτf k
    rw [heq]
    exact hli_col.comp eI eI.injective
  -- Now extract `A.rank` linearly independent rows of `B := A.submatrix id τ`!
  let B : Matrix (Fin n) (Fin A.rank) K := A.submatrix id τ
  have hB_rank : B.rank = A.rank := by
    have h1 := B.rank_eq_finrank_span_cols
    have hcolB : B.col = fun k : Fin A.rank => A.col (τ k) := rfl
    rw [h1, hcolB]
    exact (Module.finrank_eq_card_basis (Module.Basis.span hli_cols)).trans (Fintype.card_fin _)
  have hBt_rank : Bᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose, hB_rank]
  -- Extract `A.rank` linearly independent columns of `Bᵀ` (= rows of `B`).
  let u : Fin n → (Fin A.rank → K) := fun i => Bᵀ.col i
  obtain ⟨J, hJ_sub : J ⊆ Set.range u, hJ_span, hJ_ind⟩ :=
    exists_linearIndependent K (Set.range u)
  have : Finite J := Set.Finite.to_subtype ((Set.finite_range u).subset hJ_sub)
  have hJ_fin : J.Finite := Set.toFinite J
  let Jset : Finset (Fin A.rank → K) := hJ_fin.toFinset
  have hmemJ : ∀ y, y ∈ Jset ↔ y ∈ J := fun y => Set.Finite.mem_toFinset hJ_fin
  have hli_row : LinearIndependent K (fun y : Jset => (y.1 : Fin A.rank → K)) :=
    hJ_ind.comp (fun y : Jset => ⟨y.1, (hmemJ y).mp y.2⟩)
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hcardJ : Fintype.card Jset = A.rank := by
    have hsp : Submodule.span K (Set.range (fun y : Jset => (y.1 : Fin A.rank → K))) =
        Submodule.span K (Set.range u) := by
      have hrng : Set.range (fun y : Jset => (y.1 : Fin A.rank → K)) = J := by
        ext y; simp only [Set.mem_range]
        exact ⟨fun ⟨⟨x, hx⟩, h⟩ => h ▸ (hmemJ x).mp hx, fun hy => ⟨⟨y, (hmemJ y).mpr hy⟩, rfl⟩⟩
      rw [hrng]
      simpa [Jset, Set.Finite.coe_toFinset] using hJ_span
    have h1 : finrank K (Submodule.span K (Set.range (fun y : Jset => (y.1 : Fin A.rank → K)))) =
        Fintype.card Jset := Module.finrank_eq_card_basis (Module.Basis.span hli_row)
    rw [hsp, ← Bᵀ.rank_eq_finrank_span_cols, hBt_rank] at h1
    exact h1.symm
  let eJ : Fin A.rank ≃ Jset := (Fintype.equivFinOfCardEq hcardJ).symm
  have hpickR : ∀ k : Fin A.rank, ∃ i : Fin n, B i = (eJ k).1 := fun k =>
    hJ_sub ((hmemJ _).mp (eJ k).2)
  choose σf hσf using hpickR
  have hσ_inj : Function.Injective σf := by
    intro a b h
    apply eJ.injective
    apply Subtype.ext
    rw [← hσf a, ← hσf b, h]
  let σ : Fin A.rank ↪ Fin n := ⟨σf, hσ_inj⟩
  have hli_rows : LinearIndependent K (fun k : Fin A.rank => B (σ k)) := by
    have heq : (fun k : Fin A.rank => B (σ k)) = (fun y : Jset => (y.1 : Fin A.rank → K)) ∘ eJ := by
      funext k; exact hσf k
    rw [heq]
    exact hli_row.comp eJ eJ.injective
  refine ⟨σ, τ, ?_⟩
  -- Show `(A.submatrix σ τ).det ≠ 0` because `B.submatrix σ id` has linearly independent rows!
  intro hdet0
  have hdetB : (B.submatrix σ id).det = 0 := by
    simpa [B, Matrix.submatrix_submatrix] using hdet0
  have hinj_mul : Function.Injective (B.submatrix σ id)ᵀ.mulVec := by
    intro x y hxy
    have hsub : (B.submatrix σ id)ᵀ.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hsum : ∑ k : Fin A.rank, (x k - y k) • B (σ k) = 0 := by
      ext l
      have hl := congrFun hsub l
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq] at hl
      simpa [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hl
    have h0 := (Fintype.linearIndependent_iff.mp hli_rows) (fun k => x k - y k) hsum
    ext j
    exact sub_eq_zero.mp (h0 j)
  have hbij : Function.Bijective (Matrix.toLin' (B.submatrix σ id)ᵀ) := by
    refine ⟨hinj_mul, LinearMap.injective_iff_surjective.mp hinj_mul⟩
  have hunit_toLin : IsUnit (Matrix.toLin' (B.submatrix σ id)ᵀ) := by
    let e := LinearEquiv.ofBijective (Matrix.toLin' (B.submatrix σ id)ᵀ) hbij
    refine ⟨⟨Matrix.toLin' (B.submatrix σ id)ᵀ, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · apply LinearMap.ext; intro v
      simp [e, Module.End.mul_apply]
    · apply LinearMap.ext; intro v
      rw [Module.End.mul_apply, Module.End.one_apply]
      exact e.symm_apply_apply v
  have hunit_mat : IsUnit (B.submatrix σ id)ᵀ := by
    rcases hunit_toLin with ⟨u, hu⟩
    let m : Matrix (Fin A.rank) (Fin A.rank) K := Matrix.toLin'.symm u.inv
    refine ⟨⟨(B.submatrix σ id)ᵀ, m, ?_, ?_⟩, ?_⟩
    · apply LinearEquiv.injective Matrix.toLin'
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      have h1 : Matrix.toLin' m = u.inv := Matrix.toLin'.apply_symm_apply u.inv
      rw [h1, ← hu]
      exact u.val_inv
    · apply LinearEquiv.injective Matrix.toLin'
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      have h1 : Matrix.toLin' m = u.inv := Matrix.toLin'.apply_symm_apply u.inv
      rw [h1, ← hu]
      exact u.inv_val
    · apply Matrix.toLin'.injective
      change Matrix.toLin' (B.submatrix σ id)ᵀ = Matrix.toLin' (B.submatrix σ id)ᵀ
      rfl
  have hdet_t : IsUnit (B.submatrix σ id)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det (B.submatrix σ id)ᵀ).mp hunit_mat
  rw [Matrix.det_transpose] at hdet_t
  exact hdet_t.ne_zero hdetB

/-- From an invertible `r × r` submatrix `A.submatrix σ τ`, the `r` columns `A.col (τ j)`
are linearly independent, so `r ≤ A.rank`. -/
private theorem rank_ge_of_submatrix_det_ne_zero {K : Type*} [Field K] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (σ τ : Fin r ↪ Fin n)
    (hdet : (A.submatrix σ τ).det ≠ 0) : r ≤ A.rank := by
  have hli_cols : LinearIndependent K (fun j : Fin r => A.col (τ j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hmul : (A.submatrix σ τ).mulVec g = 0 := by
      ext i
      have hgi := congrFun hg (σ i)
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.submatrix_apply, Matrix.col_apply] at hgi ⊢
      rw [← hgi]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    have h0 : g = 0 := by
      by_contra hne
      have hunit : IsUnit (A.submatrix σ τ) :=
        (Matrix.isUnit_iff_isUnit_det (A.submatrix σ τ)).mpr (isUnit_iff_ne_zero.mpr hdet)
      rcases hunit with ⟨u, hu⟩
      have h1 : (↑u⁻¹ : Matrix (Fin r) (Fin r) K).mulVec ((A.submatrix σ τ).mulVec g) = g := by
        rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]
      rw [hmul, Matrix.mulVec_zero] at h1
      exact hne h1.symm
    exact congrFun h0 j
  have hsub : Submodule.span K (Set.range (fun j : Fin r => A.col (τ j))) ≤
      Submodule.span K (Set.range A.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨τ j, rfl⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 : finrank K (Submodule.span K (Set.range (fun j : Fin r => A.col (τ j)))) =
      Fintype.card (Fin r) := Module.finrank_eq_card_basis (Module.Basis.span hli_cols)
  rw [h2, Fintype.card_fin] at h1
  rwa [← A.rank_eq_finrank_span_cols] at h1

/-- Helper: mapping a matrix by an injective ring homomorphism preserves its rank. -/
private theorem matrix_rank_map_injective {K Ω : Type*} [Field K] [Field Ω]
    (φ : K →+* Ω) (hφ : Function.Injective φ) {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    (M.map φ).rank = M.rank := by
  apply le_antisymm
  · obtain ⟨σ, τ, hdet⟩ := exists_invertible_submatrix_of_rank (M.map φ)
    have hdetM : (M.submatrix σ τ).det ≠ 0 := by
      intro h0
      have hmap : ((M.submatrix σ τ).map φ).det = φ (M.submatrix σ τ).det := by
        exact (RingHom.map_det φ (M.submatrix σ τ)).symm
      have hsub : (M.submatrix σ τ).map φ = (M.map φ).submatrix σ τ := rfl
      rw [hsub, h0, map_zero] at hmap
      exact hdet hmap
    exact rank_ge_of_submatrix_det_ne_zero M σ τ hdetM
  · obtain ⟨σ, τ, hdet⟩ := exists_invertible_submatrix_of_rank M
    have hdetM : ((M.map φ).submatrix σ τ).det ≠ 0 := by
      have hmap : ((M.submatrix σ τ).map φ).det = φ (M.submatrix σ τ).det :=
        (RingHom.map_det φ (M.submatrix σ τ)).symm
      have hsub : (M.submatrix σ τ).map φ = (M.map φ).submatrix σ τ := rfl
      rw [← hsub, hmap]
      exact (map_ne_zero_iff φ hφ).mpr hdet
    exact rank_ge_of_submatrix_det_ne_zero (M.map φ) σ τ hdetM

/-- Helper: `Matrix.toLin' (A ^ k) = (Matrix.toLin' A) ^ k`. -/
private theorem matrix_toLin'_pow {Ω : Type*} [Field Ω] {n : ℕ} (A : Matrix (Fin n) (Fin n) Ω)
    (k : ℕ) : Matrix.toLin' (A ^ k) = (Matrix.toLin' A) ^ k := by
  induction k with
  | zero =>
    ext v i
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]
    rfl

/-- For any endomorphism `f : Module.End K V` over a field `K`, the base-changed
endomorphism over `AlgebraicClosure K` has the same stable-image dimension. -/
theorem finrank_stableImage_baseChange {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    let n := finrank K V
    let b := Module.finBasis K V
    let M := LinearMap.toMatrix b b f
    let Ω := AlgebraicClosure K
    let fΩ : Module.End Ω (Fin n → Ω) := Matrix.toLin' (M.map (algebraMap K Ω))
    finrank K (stableImage f) = finrank Ω (stableImage fΩ) := by
  intro n b M Ω fΩ
  have hK : finrank K (stableImage f) = (M ^ n).rank := by
    rw [stableImage_eq_range_finrank]
    have hpow_mat : LinearMap.toMatrix b b (f ^ n) = M ^ n :=
      (LinearMap.toMatrix_pow b f n).symm
    have hrange : finrank K (LinearMap.range (f ^ n)) =
        finrank K (LinearMap.range (Matrix.toLin' (M ^ n))) := by
      let e : V ≃ₗ[K] (Fin n → K) := b.equivFun
      have hcomp : ∀ x : V, e ((f ^ n) x) = (Matrix.toLin' (M ^ n)) (e x) := by
        intro x
        have h1 := LinearMap.toMatrix_mulVec_repr b b (f ^ n) x
        rw [hpow_mat] at h1
        ext i
        have hi := congrFun h1 i
        change (b.repr ((f ^ n) x)) i = ((M ^ n).mulVec (b.repr x)) i
        exact hi.symm
      have hmap : (LinearMap.range (f ^ n)).map e.toLinearMap =
          LinearMap.range (Matrix.toLin' (M ^ n)) := by
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨e x, (hcomp x).symm⟩
        · rintro ⟨u, rfl⟩
          refine ⟨(f ^ n) (e.symm u), ⟨e.symm u, rfl⟩, ?_⟩
          change e ((f ^ n) (e.symm u)) = (Matrix.toLin' (M ^ n)) u
          rw [hcomp, e.apply_symm_apply]
      rw [← hmap]
      exact (LinearEquiv.finrank_map_eq e (LinearMap.range (f ^ n))).symm
    rw [hrange]
    have htoLinK : Matrix.toLin' (M ^ n) =
        Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) (M ^ n) := rfl
    rw [htoLinK]
    exact (Matrix.rank_eq_finrank_range_toLin (M ^ n) (Pi.basisFun K (Fin n))
      (Pi.basisFun K (Fin n))).symm
  have hΩ : finrank Ω (stableImage fΩ) = (M ^ n).rank := by
    rw [stableImage_eq_range_finrank]
    have hdim : finrank Ω (Fin n → Ω) = n := by simp
    rw [hdim, ← matrix_toLin'_pow]
    have hpow2 : (M.map (algebraMap K Ω)) ^ n = (M ^ n).map (algebraMap K Ω) := by
      exact (map_pow (RingHom.mapMatrix (algebraMap K Ω)) M n).symm
    rw [hpow2]
    have htoLin : Matrix.toLin' ((M ^ n).map (algebraMap K Ω)) =
        Matrix.toLin (Pi.basisFun Ω (Fin n)) (Pi.basisFun Ω (Fin n))
          ((M ^ n).map (algebraMap K Ω)) := rfl
    rw [htoLin]
    have h1 := (Matrix.rank_eq_finrank_range_toLin ((M ^ n).map (algebraMap K Ω))
      (Pi.basisFun Ω (Fin n)) (Pi.basisFun Ω (Fin n))).symm
    rw [h1]
    exact matrix_rank_map_injective (algebraMap K Ω) (algebraMap K Ω).injective (M ^ n)
  exact hK.trans hΩ.symm

/-- Fundamental `AB` vs `BA` stable-image invariance: for any two endomorphisms
`A, B : End K V` of a finite-dimensional vector space over ANY field `K`,
`A * B` and `B * A` have the exact same stable-image dimension (equal to their
common number of nonzero eigenvalues counted with algebraic multiplicity). -/
theorem finrank_stableImage_mul_comm {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A B : Module.End K V) :
    finrank K (stableImage (A * B)) = finrank K (stableImage (B * A)) := by
  let n := finrank K V
  let b := Module.finBasis K V
  let MA := LinearMap.toMatrix b b A
  let MB := LinearMap.toMatrix b b B
  let Ω := AlgebraicClosure K
  let AΩ : Module.End Ω (Fin n → Ω) := Matrix.toLin' (MA.map (algebraMap K Ω))
  let BΩ : Module.End Ω (Fin n → Ω) := Matrix.toLin' (MB.map (algebraMap K Ω))
  have hAB_mat : LinearMap.toMatrix b b (A * B) = MA * MB :=
    LinearMap.toMatrix_comp b b b A B
  have hBA_mat : LinearMap.toMatrix b b (B * A) = MB * MA :=
    LinearMap.toMatrix_comp b b b B A
  have hABΩ : Matrix.toLin' ((LinearMap.toMatrix b b (A * B)).map (algebraMap K Ω)) = AΩ * BΩ := by
    rw [hAB_mat, Matrix.map_mul, Matrix.toLin'_mul]
    rfl
  have hBAΩ : Matrix.toLin' ((LinearMap.toMatrix b b (B * A)).map (algebraMap K Ω)) = BΩ * AΩ := by
    rw [hBA_mat, Matrix.map_mul, Matrix.toLin'_mul]
    rfl
  rw [finrank_stableImage_baseChange (A * B), finrank_stableImage_baseChange (B * A)]
  change finrank Ω (stableImage (Matrix.toLin' ((LinearMap.toMatrix b b (A * B)).map (algebraMap K Ω)))) =
    finrank Ω (stableImage (Matrix.toLin' ((LinearMap.toMatrix b b (B * A)).map (algebraMap K Ω))))
  rw [hABΩ, hBAΩ]
  obtain ⟨SAB, hSABmem, hSAB_sum⟩ := finrank_stableImage_eq_sum_nonzero_eigs (AΩ * BΩ)
  obtain ⟨SBA, hSBAmem, hSBA_sum⟩ := finrank_stableImage_eq_sum_nonzero_eigs (BΩ * AΩ)
  rw [hSAB_sum, hSBA_sum]
  let S1 := (SAB ∪ SBA).erase 0
  have hS1_sub1 : SAB.erase 0 ⊆ S1 :=
    Finset.erase_subset_erase 0 Finset.subset_union_left
  have hS1_sub2 : SBA.erase 0 ⊆ S1 :=
    Finset.erase_subset_erase 0 Finset.subset_union_right
  have hS1_0 : ∀ μ ∈ S1, μ ≠ 0 := fun μ hμ => (Finset.mem_erase.mp hμ).1
  have hA : ∑ μ ∈ SAB.erase 0, finrank Ω ((AΩ * BΩ).maxGenEigenspace μ) =
      ∑ μ ∈ S1, finrank Ω ((AΩ * BΩ).maxGenEigenspace μ) := by
    refine Finset.sum_subset hS1_sub1 fun μ hμ1 hμn => ?_
    by_cases hbot : (AΩ * BΩ).maxGenEigenspace μ = ⊥
    · rw [hbot, finrank_bot]
    · exfalso
      exact hμn (Finset.mem_erase.mpr ⟨hS1_0 μ hμ1, hSABmem μ hbot (hS1_0 μ hμ1)⟩)
  have hB : ∑ μ ∈ SBA.erase 0, finrank Ω ((BΩ * AΩ).maxGenEigenspace μ) =
      ∑ μ ∈ S1, finrank Ω ((BΩ * AΩ).maxGenEigenspace μ) := by
    refine Finset.sum_subset hS1_sub2 fun μ hμ1 hμn => ?_
    by_cases hbot : (BΩ * AΩ).maxGenEigenspace μ = ⊥
    · rw [hbot, finrank_bot]
    · exfalso
      exact hμn (Finset.mem_erase.mpr ⟨hS1_0 μ hμ1, hSBAmem μ hbot (hS1_0 μ hμ1)⟩)
  rw [hA, hB]
  refine Finset.sum_congr rfl fun μ hμ1 => ?_
  exact finrank_maxGenEigenspace_mul_comm AΩ BΩ (hS1_0 μ hμ1)

/-! ### Part 3: Cyclic products of segment differentials & 2D trichotomy (§19.1) -/

/-- Product of `k` consecutive segment endomorphisms starting at index `a` modulo `m`:
`M a * M (a + 1) * ... * M (a + k - 1)`. -/
def segProdRec {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (hm : 0 < m) (M : Fin m → Module.End K V) : ℕ → ℕ → Module.End K V
  | _, 0 => 1
  | a, k + 1 => segProdRec hm M a k * M ⟨(a + k) % m, Nat.mod_lt _ hm⟩

theorem segProdRec_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (hm : 0 < m) (M : Fin m → Module.End K V) (a : ℕ) :
    segProdRec hm M a 1 = M ⟨a % m, Nat.mod_lt _ hm⟩ := by
  simp [segProdRec]

theorem segProdRec_congr {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (hm : 0 < m) (M : Fin m → Module.End K V) {a b : ℕ} (hab : a % m = b % m) (k : ℕ) :
    segProdRec hm M a k = segProdRec hm M b k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [segProdRec, segProdRec, ih hab]
    congr 1
    apply congrArg M
    ext
    change (a + k) % m = (b + k) % m
    simp [Nat.add_mod, hab]

theorem segProdRec_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (hm : 0 < m) (M : Fin m → Module.End K V) (a k₁ k₂ : ℕ) :
    segProdRec hm M a (k₁ + k₂) =
      segProdRec hm M a k₁ * segProdRec hm M (a + k₁) k₂ := by
  induction k₂ with
  | zero => simp [segProdRec]
  | succ k₂ ih =>
    have h1 : segProdRec hm M a (k₁ + (k₂ + 1)) =
        segProdRec hm M a ((k₁ + k₂) + 1) := congrArg (segProdRec hm M a) (by omega)
    rw [h1, segProdRec, ih, segProdRec, mul_assoc]
    congr 1
    congr 1
    apply congrArg M
    ext
    change (a + (k₁ + k₂)) % m = (a + k₁ + k₂) % m
    rw [Nat.add_assoc]

/-- The cyclic return product starting at smooth phase `i` along `m` segments:
`R i = M (i + m - 1) * ... * M (i + 1) * M i`. -/
def cyclicProd {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (hm : 0 < m) (M : Fin m → Module.End K V) (i : Fin m) : Module.End K V :=
  segProdRec hm M i.val m

theorem cyclicProd_mul_comm_step {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (hm : 0 < m) (M : Fin m → Module.End K V) (i : Fin m) :
    let i' : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
    cyclicProd hm M i =
      M i * segProdRec hm M (i.val + 1) (m - 1) ∧
    cyclicProd hm M i' =
      segProdRec hm M (i.val + 1) (m - 1) * M i := by
  intro i'
  constructor
  · unfold cyclicProd
    have hm_eq : m = 1 + (m - 1) := by omega
    have h1 : segProdRec hm M i.val m =
        segProdRec hm M i.val (1 + (m - 1)) := congrArg (segProdRec hm M i.val) hm_eq
    rw [h1, segProdRec_add, segProdRec_one]
    congr 1
    congr 1
    ext
    change i.val % m = i.val
    exact Nat.mod_eq_of_lt i.isLt
  · unfold cyclicProd
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have h1 : segProdRec hm M i'.val m =
        segProdRec hm M i'.val ((m - 1) + 1) := congrArg (segProdRec hm M i'.val) hm_eq
    rw [h1, segProdRec]
    refine congrArg₂ (· * ·) ?_ (congrArg M ?_)
    · exact segProdRec_congr hm M (by
        simp only [i']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) (m - 1)
    · ext
      change (i'.val + (m - 1)) % m = i.val
      simp only [i']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : i.val + 1 + (m - 1) = i.val + m := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Main linear-algebra theorem of §19.1 (`main.tex` lines 3995–4000):
all cyclic products `R i` of segment return differentials `M 0, ..., M (m - 1)`
have the exact same stable-image dimension (equal to their common number of nonzero
eigenvalues counted with algebraic multiplicity). -/
theorem cyclicProd_stableImage_finrank_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {m : ℕ} (hm : 0 < m)
    (M : Fin m → Module.End K V) (i j : Fin m) :
    finrank K (stableImage (cyclicProd hm M i)) =
      finrank K (stableImage (cyclicProd hm M j)) := by
  have hstep : ∀ k : Fin m,
      finrank K (stableImage (cyclicProd hm M k)) =
      finrank K (stableImage (cyclicProd hm M ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩)) := by
    intro k
    obtain ⟨h1, h2⟩ := cyclicProd_mul_comm_step hm M k
    rw [h1, h2]
    exact finrank_stableImage_mul_comm _ _
  have hind : ∀ d : ℕ, ∀ i j : Fin m, (j.val + d) % m = i.val →
      finrank K (stableImage (cyclicProd hm M i)) =
      finrank K (stableImage (cyclicProd hm M j)) := by
    intro d
    induction d with
    | zero =>
      intro i j h
      have heq : j = i := by
        ext; rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt] at h; exact h
      rw [heq]
    | succ d ih =>
      intro i j h
      let j' : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
      rw [hstep j]
      apply ih i j'
      simp only [j']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j.val + 1 + d = j.val + (d + 1) := by omega
      rw [this]
      exact h
  let d := (i.val + m - j.val) % m
  apply hind d i j
  have h1 : (j.val + (i.val + m - j.val)) % m = i.val := by
    have : j.val + (i.val + m - j.val) = i.val + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### Part 4: Dimension-2 trichotomy and invertibility in dimension 2 (`lem:interp`) -/

/-- If `finrank K (stableImage f) = finrank K V`, then `f` is bijective and a unit. -/
theorem bijective_and_isUnit_of_stableImage_finrank_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V)
    (hdim : finrank K (stableImage f) = finrank K V) :
    Function.Bijective f ∧ IsUnit f := by
  have htop : stableImage f = ⊤ :=
    Submodule.eq_top_of_finrank_eq hdim
  have hrange : LinearMap.range f = ⊤ := by
    rw [← top_le_iff, ← htop]
    exact stableImage_le_range_pow f 1
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hsurj
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  have hunit : IsUnit f := by
    let e : V ≃ₗ[K] V := LinearEquiv.ofBijective f hbij
    refine ⟨⟨f, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · ext v; simp [e]
    · ext v; simp [e]
  exact ⟨hbij, hunit⟩

/-- In dimension 2, the stable-image dimension of any endomorphism is `0`, `1`, or `2`. -/
theorem stableImage_finrank_trichotomy_two {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : finrank K V = 2) (f : Module.End K V) :
    finrank K (stableImage f) = 0 ∨
    finrank K (stableImage f) = 1 ∨
    finrank K (stableImage f) = 2 := by
  have hle : finrank K (stableImage f) ≤ 2 := hV ▸ Submodule.finrank_le (stableImage f)
  omega

/-- Closing theorem of §19.1 (`main.tex` lines 3995–4000):
for a 2D return differential cycle, the stable-image dimension is constant across all
smooth phases and equals `0`, `1`, or `2`; when it equals `2`, every cyclic return
differential is bijective and invertible (so `lem:interp` applies). -/
theorem invertible_of_cyclicProd_stableImage_dim_two {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : finrank K V = 2)
    {m : ℕ} (hm : 0 < m) (M : Fin m → Module.End K V)
    (i₀ : Fin m) (h2 : finrank K (stableImage (cyclicProd hm M i₀)) = 2) :
    (∀ i : Fin m, finrank K (stableImage (cyclicProd hm M i)) = 2) ∧
    (∀ i : Fin m, Function.Bijective (cyclicProd hm M i) ∧ IsUnit (cyclicProd hm M i)) := by
  have hall : ∀ i : Fin m, finrank K (stableImage (cyclicProd hm M i)) = 2 := fun i =>
    (cyclicProd_stableImage_finrank_eq hm M i i₀).trans h2
  exact ⟨hall, fun i => bijective_and_isUnit_of_stableImage_finrank_eq (cyclicProd hm M i) (hV ▸ hall i)⟩

end DML.ReturnResidueClass
