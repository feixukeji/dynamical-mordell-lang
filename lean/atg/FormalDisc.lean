module

public import StalkDML
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! Commutative-algebra core of Paper §6 Lemma `lem:ball` and the 1D formal disc
evaluation at `z = p` (for Theorem 1.7):
1. `automorphism_mod_pow_of_injective_lift`: an injective local lift `lam₀ : R →+* A`
   with compatible backward local lifts forces a local endomorphism `Φ` of an
   `m`-adically complete Noetherian local ring `R` with finite residue field to act
   as a permutation on `R ⧸ m_R ^ ℓ` for every `ℓ`.
2. `periodicTail_of_eventually_id_mod_pow` and `ball_dml_of_injective_lift`:
   deduces `PeriodicTail` via `DML.Newton.padic_zeros`.
3. `domain_of_nondivisor_domain_quot`, `injective_of_prime_chain`, and
   `injective_of_dim_chain`: Krull-dimension injectivity for `lam₀ : R →+* A`.
4. `mvPowerSeriesFinOneEquiv`, `disc_eval_preimages`, `disc_eval_boundary_ne_zero`,
   and their `MvPowerSeries (Fin 1)` / `PowerSeries.eval₂Hom` specializations. -/

@[expose] public noncomputable section
namespace DML.FormalDisc
open Function IsLocalRing
open scoped fwdDiff

/-! ### Part 1: Automorphism modulo `m_R ^ ℓ` from an injective lift -/

/-- Any self-map whose `(d + a)`-th iterate equals its `a`-th iterate (`0 < d`)
has an explicit positive idempotent iterate `m = (a + 1) * d`. -/
theorem eventually_idempotent_iterate {α : Type*} (F : α → α) {a d : ℕ} (hd : 0 < d)
    (h : ∀ x : α, F^[d + a] x = F^[a] x) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : α, F^[m] (F^[m] x) = F^[m] x := by
  let m := (a + 1) * d
  have hmul : ∀ k : ℕ, ∀ x : α, F^[a + k * d] x = F^[a] x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Nat.succ_mul, ← Nat.add_assoc, iterate_add_apply, ih (F^[d] x),
        ← iterate_add_apply, Nat.add_comm a d, h x]
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos a) hd
  refine ⟨m, hm_pos, fun x => ?_⟩
  have ham : a ≤ m := (Nat.le_succ a).trans (Nat.le_mul_of_pos_right (a + 1) hd)
  let q₁ := (m - a) / d
  let q₂ := (m + m - a) / d
  let s := (m - a) % d
  have h1 : a + q₁ * d + s = m := by
    have hdiv : d * q₁ + s = m - a := Nat.div_add_mod (m - a) d
    have : a + (d * q₁ + s) = m := by omega
    linarith [Nat.mul_comm d q₁]
  have hmod : (m + m - a) % d = s := by
    have hmd : d ∣ m := ⟨a + 1, Nat.mul_comm _ _⟩
    have heq : m + m - a = (m - a) + m := by omega
    rw [heq, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hmd, add_zero, Nat.mod_mod]
  have h2 : a + q₂ * d + s = m + m := by
    have hdiv : d * q₂ + s = m + m - a := by
      simpa [q₂, hmod] using Nat.div_add_mod (m + m - a) d
    have : a + (d * q₂ + s) = m + m := by omega
    linarith [Nat.mul_comm d q₂]
  calc F^[m] (F^[m] x)
      = F^[m + m] x := (iterate_add_apply F m m x).symm
    _ = F^[a + q₂ * d + s] x := by rw [h2]
    _ = F^[s + (a + q₂ * d)] x := by rw [Nat.add_comm (a + q₂ * d) s]
    _ = F^[s] (F^[a + q₂ * d] x) := iterate_add_apply F s (a + q₂ * d) x
    _ = F^[s] (F^[a] x) := by rw [hmul q₂ x]
    _ = F^[s] (F^[a + q₁ * d] x) := by rw [hmul q₁ x]
    _ = F^[s + (a + q₁ * d)] x := (iterate_add_apply F s (a + q₁ * d) x).symm
    _ = F^[a + q₁ * d + s] x := by rw [Nat.add_comm s (a + q₁ * d)]
    _ = F^[m] x := by rw [h1]

/-- Positive multiples of an idempotent iterate coincide with it. -/
private theorem iterate_mul_of_idempotent {α : Type*} (F : α → α) {m : ℕ}
    (hidem : ∀ x : α, F^[m] (F^[m] x) = F^[m] x) :
    ∀ t : ℕ, ∀ x : α, F^[m * (t + 1)] x = F^[m] x := by
  intro t
  induction t with
  | zero => intro x; simp
  | succ t ih =>
    intro x
    rw [Nat.mul_succ, iterate_add_apply, ih (F^[m] x), hidem x]

/-- The ring endomorphism induced by `Φ` on `R ⧸ maximalIdeal R ^ n`. -/
private def quotMap {R : Type*} [CommRing R] [IsLocalRing R] (Φ : R →+* R) [IsLocalHom Φ]
    (n : ℕ) : R ⧸ maximalIdeal R ^ n →+* R ⧸ maximalIdeal R ^ n :=
  Ideal.Quotient.lift (maximalIdeal R ^ n)
    ((Ideal.Quotient.mk (maximalIdeal R ^ n)).comp Φ)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (DML.Stalk.maps_power Φ n ha))

private theorem quotMap_mk {R : Type*} [CommRing R] [IsLocalRing R] (Φ : R →+* R)
    [IsLocalHom Φ] (n : ℕ) (r : R) :
    quotMap Φ n (Ideal.Quotient.mk (maximalIdeal R ^ n) r) =
      Ideal.Quotient.mk (maximalIdeal R ^ n) (Φ r) := rfl

private theorem ringHom_pow_succ_apply {R : Type*} [CommRing R] (f : R →+* R) (k : ℕ) (x : R) :
    (f ^ (k + 1)) x = f ((f ^ k) x) := by
  rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]

private theorem quotMap_pow_mk {R : Type*} [CommRing R] [IsLocalRing R] (Φ : R →+* R)
    [IsLocalHom Φ] (n k : ℕ) (r : R) :
    (quotMap Φ n ^ k) (Ideal.Quotient.mk (maximalIdeal R ^ n) r) =
      Ideal.Quotient.mk (maximalIdeal R ^ n) ((Φ ^ k) r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ringHom_pow_succ_apply, ringHom_pow_succ_apply, ih, quotMap_mk]

private theorem factorPow_comp_quotMap {R : Type*} [CommRing R] [IsLocalRing R] (Φ : R →+* R)
    [IsLocalHom Φ] {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal R) hle).comp (quotMap Φ n) =
      (quotMap Φ m).comp (Ideal.Quotient.factorPow (maximalIdeal R) hle) := by
  ext r
  have hmk : Ideal.Quotient.factorPow (maximalIdeal R) hle
      (Ideal.Quotient.mk (maximalIdeal R ^ n) r) =
      Ideal.Quotient.mk (maximalIdeal R ^ m) r := rfl
  change Ideal.Quotient.factorPow (maximalIdeal R) hle
      (Ideal.Quotient.mk (maximalIdeal R ^ n) (Φ r)) =
    quotMap Φ m (Ideal.Quotient.factorPow (maximalIdeal R) hle (Ideal.Quotient.mk (maximalIdeal R ^ n) r))
  rw [hmk]
  exact rfl

private theorem factorPow_comp_quotMap_pow {R : Type*} [CommRing R] [IsLocalRing R] (Φ : R →+* R)
    [IsLocalHom Φ] {m n : ℕ} (hle : m ≤ n) (k : ℕ) :
    (Ideal.Quotient.factorPow (maximalIdeal R) hle).comp (quotMap Φ n ^ k) =
      (quotMap Φ m ^ k).comp (Ideal.Quotient.factorPow (maximalIdeal R) hle) := by
  ext r
  have hmk : Ideal.Quotient.factorPow (maximalIdeal R) hle
      (Ideal.Quotient.mk (maximalIdeal R ^ n) r) =
      Ideal.Quotient.mk (maximalIdeal R ^ m) r := rfl
  induction k with
  | zero => simp [hmk]
  | succ k ih =>
    have ih' : Ideal.Quotient.factorPow (maximalIdeal R) hle
        ((quotMap Φ n ^ k) (Ideal.Quotient.mk (maximalIdeal R ^ n) r)) =
        (quotMap Φ m ^ k) (Ideal.Quotient.mk (maximalIdeal R ^ m) r) := by
      rw [← hmk]; exact ih
    have h1 := RingHom.congr_fun (factorPow_comp_quotMap Φ hle)
      ((quotMap Φ n ^ k) (Ideal.Quotient.mk (maximalIdeal R ^ n) r))
    simp only [RingHom.comp_apply] at h1 ⊢
    simp only [RingHom.comp_apply] at ih ⊢
    rw [ringHom_pow_succ_apply, ringHom_pow_succ_apply, h1, ih', hmk, ← ringHom_pow_succ_apply]

/-- If `R` is an `m`-adically complete Noetherian local ring with finite residue field,
`A` is a Noetherian local ring, `Φ : R →+* R` is local, and `lam₀ : R →+* A` is an injective
local ring hom admitting compatible local lifts `lamj ∘ Φ^j = lam₀` for all `j ≥ 1`, then `Φ`
induces a permutation on every quotient `R ⧸ maximalIdeal R ^ ℓ`. -/
theorem automorphism_mod_pow_of_injective_lift
    {R A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (Φ : R →+* R) [IsLocalHom Φ]
    (lam₀ : R →+* A) [IsLocalHom lam₀] (hlam₀ : Function.Injective lam₀)
    (hlift : ∀ j : ℕ, 1 ≤ j → ∃ lamj : R →+* A, IsLocalHom lamj ∧ lamj.comp (Φ ^ j) = lam₀) :
    ∀ ℓ : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ r : R, (Φ ^ q) r - r ∈ maximalIdeal R ^ ℓ := by
  classical
  have hex : ∀ n : ℕ, ∃ m : ℕ, 0 < m ∧
      ∀ x : R ⧸ maximalIdeal R ^ n,
        (quotMap Φ n ^ m) ((quotMap Φ n ^ m) x) = (quotMap Φ n ^ m) x := by
    intro n
    have : Finite (R ⧸ maximalIdeal R ^ n) := inferInstance
    obtain ⟨a, d, hd, heq⟩ :=
      DML.repeat_pair (not_injective_infinite_finite (fun k : ℕ => (⇑(quotMap Φ n))^[k]))
    have hiter : ∀ k x, (quotMap Φ n ^ k) x = (⇑(quotMap Φ n))^[k] x := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro x
        rw [ringHom_pow_succ_apply, iterate_succ_apply', ih]
    obtain ⟨m, hm_pos, hm_idem⟩ :=
      eventually_idempotent_iterate (⇑(quotMap Φ n)) hd (fun x => congrFun heq x)
    exact ⟨m, hm_pos, fun x => by simpa only [hiter] using hm_idem x⟩
  choose m hm_pos hm_idem using hex
  let J : ℕ → ℕ := fun n => (n + 1) * ∏ i ∈ Finset.range (n + 1), m i
  have hJ_pos : ∀ n : ℕ, 0 < J n := fun n =>
    Nat.mul_pos (Nat.succ_pos n) (Finset.prod_pos fun i _ => hm_pos i)
  have hJ_dvd : ∀ {i n : ℕ}, i ≤ n → m i ∣ J n := by
    intro i n hin
    refine dvd_mul_of_dvd_right ?_ (n + 1)
    exact Finset.dvd_prod_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
  have hJ_eq : ∀ {i n : ℕ} (h : i ≤ n),
      quotMap Φ i ^ (J n) = quotMap Φ i ^ (J i) := by
    intro i n hin
    have hi : m i ∣ J i := hJ_dvd le_rfl
    have hn : m i ∣ J n := hJ_dvd hin
    obtain ⟨t₁, ht₁⟩ := hi
    obtain ⟨t₂, ht₂⟩ := hn
    have htp := hm_pos i
    have hJpi := hJ_pos i
    have hJpn := hJ_pos n
    have hidem := hm_idem i
    ext x
    simp only [RingHom.comp_apply]
    have h1 : (quotMap Φ i ^ (J i)) (Ideal.Quotient.mk (maximalIdeal R ^ i) x) =
        (⇑(quotMap Φ i))^[m i] (Ideal.Quotient.mk (maximalIdeal R ^ i) x) := by
      have ht1 : m i * t₁ = m i * (t₁ - 1 + 1) := by
        rcases Nat.eq_zero_or_pos t₁ with rfl | h
        · simp at ht₁; omega
        · congr 1; omega
      rw [ht₁, ht1]
      simpa only [RingHom.coe_pow] using iterate_mul_of_idempotent _ hidem (t₁ - 1)
        (Ideal.Quotient.mk (maximalIdeal R ^ i) x)
    have h2 : (quotMap Φ i ^ (J n)) (Ideal.Quotient.mk (maximalIdeal R ^ i) x) =
        (⇑(quotMap Φ i))^[m i] (Ideal.Quotient.mk (maximalIdeal R ^ i) x) := by
      have ht2 : m i * t₂ = m i * (t₂ - 1 + 1) := by
        rcases Nat.eq_zero_or_pos t₂ with rfl | h'
        · simp at ht₂; omega
        · congr 1; omega
      rw [ht₂, ht2]
      simpa only [RingHom.coe_pow] using iterate_mul_of_idempotent _ hidem (t₂ - 1)
        (Ideal.Quotient.mk (maximalIdeal R ^ i) x)
    rw [h1, h2]
  let e : (n : ℕ) → R →+* R ⧸ maximalIdeal R ^ n :=
    fun n => (quotMap Φ n ^ J n).comp (Ideal.Quotient.mk (maximalIdeal R ^ n))
  have hcompat : ∀ {k n : ℕ} (hle : k ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal R) hle).comp (e n) = e k := by
    intro k n hle
    ext r
    have hpow := RingHom.congr_fun (factorPow_comp_quotMap_pow Φ hle (J n))
      (Ideal.Quotient.mk (maximalIdeal R ^ n) r)
    simp only [RingHom.comp_apply] at hpow ⊢
    change Ideal.Quotient.factorPow (maximalIdeal R) hle
        ((quotMap Φ n ^ J n) (Ideal.Quotient.mk (maximalIdeal R ^ n) r)) =
      (quotMap Φ k ^ J k) (Ideal.Quotient.mk (maximalIdeal R ^ k) r)
    rw [hpow, hJ_eq hle]
    rfl
  let E : R →+* R := IsAdicComplete.liftRingHom (maximalIdeal R) e hcompat
  have hE_mk : ∀ (n : ℕ) (r : R),
      Ideal.Quotient.mk (maximalIdeal R ^ n) (E r) =
        Ideal.Quotient.mk (maximalIdeal R ^ n) ((Φ ^ J n) r) := by
    intro n r
    rw [IsAdicComplete.mk_liftRingHom (maximalIdeal R) e hcompat n r]
    exact quotMap_pow_mk Φ n (J n) r
  have hE_idem : ∀ r : R, E (E r) = E r := by
    intro r
    have hfun : (⇑E) = (⇑E) ∘ (⇑E) := by
      apply IsHausdorff.funext' (maximalIdeal R)
      intro n x
      simp only [Function.comp_apply]
      have hmk : Ideal.Quotient.mk (maximalIdeal R ^ n) (E x) =
          (quotMap Φ n ^ J n) (Ideal.Quotient.mk (maximalIdeal R ^ n) x) :=
        IsAdicComplete.mk_liftRingHom (maximalIdeal R) e hcompat n x
      have hidem : (quotMap Φ n ^ J n) ((quotMap Φ n ^ J n)
          (Ideal.Quotient.mk (maximalIdeal R ^ n) x)) =
          (quotMap Φ n ^ J n) (Ideal.Quotient.mk (maximalIdeal R ^ n) x) := by
        have hJm : quotMap Φ n ^ J n = quotMap Φ n ^ m n := by
          obtain ⟨t, ht⟩ := hJ_dvd (le_rfl : n ≤ n)
          have htp := hm_pos n
          have hJpn := hJ_pos n
          have ht1 : m n * t = m n * (t - 1 + 1) := by
            rcases Nat.eq_zero_or_pos t with rfl | h
            · simp at ht; omega
            · congr 1; omega
          refine RingHom.ext fun y => ?_
          rw [ht, ht1]
          simpa only [RingHom.coe_pow] using
            iterate_mul_of_idempotent _ (hm_idem n) (t - 1) y
        have h := hm_idem n (Ideal.Quotient.mk (maximalIdeal R ^ n) x)
        rwa [← hJm] at h
      calc Ideal.Quotient.mk (maximalIdeal R ^ n) (E x)
          = Ideal.Quotient.mk (maximalIdeal R ^ n) ((Φ ^ J n) x) := hE_mk n x
        _ = (quotMap Φ n ^ J n) (Ideal.Quotient.mk (maximalIdeal R ^ n) x) :=
              (quotMap_pow_mk Φ n (J n) x).symm
        _ = (quotMap Φ n ^ J n) ((quotMap Φ n ^ J n)
              (Ideal.Quotient.mk (maximalIdeal R ^ n) x)) := hidem.symm
        _ = (quotMap Φ n ^ J n) (Ideal.Quotient.mk (maximalIdeal R ^ n) (E x)) := by rw [hmk]
        _ = Ideal.Quotient.mk (maximalIdeal R ^ n) ((Φ ^ J n) (E x)) :=
              quotMap_pow_mk Φ n (J n) (E x)
        _ = Ideal.Quotient.mk (maximalIdeal R ^ n) (E (E x)) := (hE_mk n (E x)).symm
    exact (congrFun hfun r).symm
  have hE_inj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hmem : lam₀ b ∈ ⨅ n : ℕ, maximalIdeal A ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      obtain ⟨lamj, _, hcomp⟩ := hlift (J n) (hJ_pos n)
      have hb_pow : (Φ ^ J n) b ∈ maximalIdeal R ^ n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hE_mk n b, hb, map_zero]
      rw [← hcomp, RingHom.comp_apply]
      exact DML.Stalk.maps_power lamj n hb_pow
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top] at hmem
    exact hlam₀ (by simpa using hmem)
  have hE_id : ∀ r : R, E r = r := fun r => hE_inj (hE_idem r)
  intro ℓ
  refine ⟨J ℓ, hJ_pos ℓ, fun r => ?_⟩
  rw [← Ideal.Quotient.eq, ← hE_mk ℓ r, hE_id r]

/-! ### Part 2: `PeriodicTail` from eventual identity modulo powers of `m_R` -/

private theorem surjective_of_eventually_id_mod_pow {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (Φ : R →+* R) [IsLocalHom Φ]
    (hper : ∀ ℓ : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ r : R, (Φ ^ q) r - r ∈ maximalIdeal R ^ ℓ) :
    Function.Surjective Φ := by
  have hmul_pow : ∀ {k d : ℕ}, (∀ u : R, (Φ ^ k) u - u ∈ maximalIdeal R ^ d) →
      ∀ (t : ℕ) (s : R), (Φ ^ (t * k)) s - s ∈ maximalIdeal R ^ d := by
    intro k d hk t
    induction t with
    | zero => intro s; simp
    | succ t ih =>
      intro s
      rw [Nat.succ_mul, pow_add, RingHom.mul_def, RingHom.comp_apply]
      have heq : (Φ ^ (t * k)) ((Φ ^ k) s) - s =
          ((Φ ^ (t * k)) ((Φ ^ k) s) - (Φ ^ k) s) + ((Φ ^ k) s - s) := by
        ring
      rw [heq]
      exact Ideal.add_mem _ (ih _) (hk s)
  intro r
  have hQ_exists : ∀ m : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ s : R, (Φ ^ q) s - s ∈ maximalIdeal R ^ (m + 1) :=
    fun m => hper (m + 1)
  choose q hq_pos hq_mem using hQ_exists
  let Q : ℕ → ℕ := fun n => ∏ i ∈ Finset.range (n + 1), q i
  have hQ_ge1 : ∀ n : ℕ, 1 ≤ Q n := fun n =>
    Finset.prod_pos fun i _ => hq_pos i
  have hQ_dvd : ∀ n : ℕ, q n ∣ Q n := fun n =>
    Finset.dvd_prod_of_mem q (Finset.mem_range.mpr (Nat.lt_succ_self n))
  let a : ℕ → R := fun n => (Φ ^ (Q n - 1)) r
  have hprec_gen : ∀ (n k m : ℕ), 1 ≤ k → q n ∣ k → m = k * q (n + 1) →
      (Φ ^ (m - 1)) r - (Φ ^ (k - 1)) r ∈ maximalIdeal R ^ n := by
    intro n k m hk hqk hm_eq
    have hstep_eq : (Φ ^ (m - 1)) r - (Φ ^ (k - 1)) r =
        (Φ ^ (k - 1)) ((Φ ^ ((q (n + 1) - 1) * k)) r - r) := by
      have hpow : m - 1 = (k - 1) + (q (n + 1) - 1) * k := by
        have hq1 := hq_pos (n + 1)
        have hsub : (q (n + 1) - 1) * k + k = m := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hq1),
            mul_comm, hm_eq]
        omega
      rw [hpow, pow_add, RingHom.mul_def, RingHom.comp_apply, map_sub]
    rw [hstep_eq]
    have := DML.Stalk.local_power Φ (k - 1)
    obtain ⟨t, ht⟩ := hqk
    have hstep_mem : (Φ ^ ((q (n + 1) - 1) * k)) r - r ∈ maximalIdeal R ^ (n + 1) := by
      have hrearr : (q (n + 1) - 1) * k = ((q (n + 1) - 1) * t) * q n := by
        rw [ht]; ring
      rw [hrearr]
      exact hmul_pow (hq_mem n) ((q (n + 1) - 1) * t) r
    have hmem := DML.Stalk.maps_power (Φ ^ (k - 1)) (n + 1) hstep_mem
    exact Ideal.pow_le_pow_right (Nat.le_succ n)
      (by simpa only [map_sub] using hmem)
  have hprec : ∀ n : ℕ, a (n + 1) - a n ∈ maximalIdeal R ^ n := fun n =>
    hprec_gen n (Q n) (Q (n + 1)) (hQ_ge1 n) (hQ_dvd n)
      (Finset.prod_range_succ (fun i => q i) (n + 1))
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      a m ≡ a n [SMOD (maximalIdeal R ^ m • (⊤ : Ideal R))] := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : a (m + k) ≡ a (m + k + 1) [SMOD (maximalIdeal R ^ m • (⊤ : Ideal R))] := by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have h := Submodule.neg_mem _ (Ideal.pow_le_pow_right (Nat.le_add_right m k) (hprec (m + k)))
        simpa only [neg_sub] using h
      exact ih (Nat.le_add_right m k) |>.trans hstep
  obtain ⟨b, hb⟩ := IsAdicComplete.toIsPrecomplete.prec hcauchy
  refine ⟨b, ?_⟩
  have hQ_mem : ∀ k : ℕ, (Φ ^ Q k) r - r ∈ maximalIdeal R ^ (k + 1) := by
    intro k
    obtain ⟨t, ht⟩ := hQ_dvd k
    rw [ht]
    simpa only [mul_comm] using hmul_pow (hq_mem k) t r
  have hmem : Φ b - r ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    have hb' : b - a (n + 1) ∈ maximalIdeal R ^ (n + 1) := by
      have h := (hb (n + 1)).symm
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
      exact h
    have hfb : Φ b - Φ (a (n + 1)) ∈ maximalIdeal R ^ (n + 1) := by
      rw [← map_sub]
      exact DML.Stalk.maps_power Φ (n + 1) hb'
    have hfar : Φ (a (n + 1)) - r ∈ maximalIdeal R ^ (n + 1) := by
      have hcomp : Φ (a (n + 1)) = (Φ ^ Q (n + 1)) r := by
        dsimp only [a]
        have h1 : Q (n + 1) = (Q (n + 1) - 1) + 1 := (Nat.sub_add_cancel (hQ_ge1 (n + 1))).symm
        conv_rhs => rw [h1, pow_succ', RingHom.mul_def, RingHom.comp_apply]
      rw [hcomp]
      exact Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) (hQ_mem (n + 1))
    have hsum : Φ b - r = (Φ b - Φ (a (n + 1))) + (Φ (a (n + 1)) - r) := by ring
    rw [hsum]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ n) hfb)
      (Ideal.pow_le_pow_right (Nat.le_succ n) hfar)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hmem
  exact sub_eq_zero.mp hmem

private theorem deep_of_eventually_id_mod_pow {R S : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing S]
    (Φ : R →+* R) [IsLocalHom Φ]
    (hper : ∀ ℓ : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ r : R, (Φ ^ q) r - r ∈ maximalIdeal R ^ ℓ)
    (x : R →+* S) [IsLocalHom x] : DML.Stalk.Deep Φ x := by
  have hsurj : ∀ k : ℕ, Function.Surjective (Φ ^ k) := by
    intro k
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih =>
      rw [pow_succ', RingHom.mul_def]
      exact (surjective_of_eventually_id_mod_pow Φ hper).comp ih
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hmem : b ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      obtain ⟨q, hq, hq_mem⟩ := hper n
      have hpow : (Φ ^ q) b = 0 := by
        have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
        rw [hq1, pow_succ, RingHom.mul_def, RingHom.comp_apply, hb, map_zero]
      have hsub : b = -((Φ ^ q) b - b) := by rw [hpow]; ring
      rw [hsub]
      exact Submodule.neg_mem _ (hq_mem b)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hmem
    exact hmem
  have hinj_pow : ∀ k : ℕ, Function.Injective (Φ ^ k) := by
    intro k
    induction k with
    | zero => exact Function.injective_id
    | succ k ih =>
      rw [pow_succ', RingHom.mul_def]
      exact hinj.comp ih
  intro d
  let e : R ≃+* R := RingEquiv.ofBijective (Φ ^ d) ⟨hinj_pow d, hsurj d⟩
  let ψ : R →+* R := e.symm.toRingHom
  have hloc_ψ : IsLocalHom ψ := ⟨fun {u} hu => by
    have h : IsUnit (e.toRingHom (e.symm.toRingHom u)) := hu.map e.toRingHom
    have hcomp : e.toRingHom (e.symm.toRingHom u) = u := e.apply_symm_apply u
    rwa [hcomp] at h⟩
  have : IsLocalHom ψ := hloc_ψ
  have : IsLocalHom (x.comp ψ) := RingHom.isLocalHom_comp x ψ
  refine ⟨x.comp ψ, inferInstance, ?_⟩
  ext r
  calc x (ψ ((Φ ^ d) r)) = x (e.symm (e r)) := rfl
    _ = x r := by rw [e.symm_apply_apply]

/-- Direct `PeriodicTail` criterion from eventual identity modulo powers of `m_R`. -/
theorem periodicTail_of_eventually_id_mod_pow
    {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing S] [IsLocalRing S]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {d : ℕ} (ram : maximalIdeal S ^ d ≤ Ideal.span {(p : S)})
    (sep : ∀ a : S, (∀ u : S →+ ℤ_[p], u a = 0) → a = 0)
    (x : R →+* S) [IsLocalHom x]
    (Φ : R →+* R) [IsLocalHom Φ]
    (hper : ∀ ℓ : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ r : R, (Φ ^ q) r - r ∈ maximalIdeal R ^ ℓ)
    (T : Set R) :
    PeriodicTail (fun n : ℕ => ∀ r ∈ T, x ((Φ ^ n) r) = 0) := by
  obtain ⟨q, hq, hqd⟩ := hper (1 + d)
  have hdel : ∀ r : R, (Φ ^ (q + q)) r - (Φ ^ q) r ∈ maximalIdeal R ^ (1 + d) := by
    intro r
    have hstep : (Φ ^ (q + q)) r - (Φ ^ q) r = (Φ ^ q) ((Φ ^ q) r - r) := by
      rw [pow_add, RingHom.mul_def, RingHom.comp_apply, map_sub]
    rw [hstep]
    have := DML.Stalk.local_power Φ q
    exact DML.Stalk.maps_power (Φ ^ q) (1 + d) (hqd r)
  have deep := deep_of_eventually_id_mod_pow Φ hper x
  apply PeriodicTail.of_classes hq
  intro i
  let seq : T × (S →+ ℤ_[p]) → ℕ → ℚ_[p] :=
    fun t n => t.2 (x ((Φ ^ (q * n)) ((Φ ^ i.val) t.1.val)))
  have hbound : ∀ t (j : ℕ), ‖(Δ_[1]^[j] (seq t)) 0‖ ≤ ‖(p : ℚ_[p])‖ ^ j := by
    intro t j
    let r₀ := (Φ ^ i.val) t.1.val
    let u := t.2
    let e : R →+ ℚ_[p] := PadicInt.Coe.ringHom.toAddMonoidHom.comp (u.comp x.toAddMonoidHom)
    change ‖(Δ_[1]^[j] (fun n : ℕ => e ((Φ ^ (q * n)) r₀))) 0‖ ≤ ‖(p : ℚ_[p])‖ ^ j
    rw [DML.Stalk.forward_difference Φ e q r₀ j 0, Nat.mul_zero, pow_zero]
    change ‖(u (x ((DML.Stalk.step Φ q)^[j] r₀)) : ℚ_[p])‖ ≤ _
    apply DML.Stalk.project_bound u j
    obtain ⟨y, _, hy_eq⟩ := deep (q * j)
    have hm := DML.Stalk.maps_power y (d * j) (DML.Stalk.delayed_order Φ hdel r₀ j)
    rw [pow_mul] at hm
    have hm' := Ideal.pow_right_mono ram j hm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm'
    rw [← hy_eq]
    exact hm'
  have hh := DML.Newton.padic_zeros hp seq hbound
  have he : ∀ n : ℕ, (∀ r ∈ T, x ((Φ ^ (q * n + i.val)) r) = 0) ↔ ∀ t, seq t n = 0 := by
    intro n
    constructor
    · intro hx t
      have h := hx t.1.val t.1.property
      change (t.2 (x ((Φ ^ (q * n)) ((Φ ^ i.val) t.1.val))) : ℚ_[p]) = 0
      have hcomp : (Φ ^ (q * n)) ((Φ ^ i.val) t.1.val) = (Φ ^ (q * n + i.val)) t.1.val := by
        rw [pow_add, RingHom.mul_def, RingHom.comp_apply]
      rw [hcomp, h, map_zero, PadicInt.coe_zero]
    · intro hx r hr
      exact sep _ fun u => by
        have h := hx (⟨r, hr⟩, u)
        change (u (x ((Φ ^ (q * n)) ((Φ ^ i.val) r))) : ℚ_[p]) = 0 at h
        have hcomp : (Φ ^ (q * n)) ((Φ ^ i.val) r) = (Φ ^ (q * n + i.val)) r := by
          rw [pow_add, RingHom.mul_def, RingHom.comp_apply]
        rw [hcomp] at h
        exact PadicInt.coe_eq_zero.mp h
  simp only [he]
  exact hh

/-- Combined Paper §6 Lemma `lem:ball` DML theorem: an injective local lift `lam₀ : R →+* A`
with arbitrarily deep local lifts along `Φ` forces `PeriodicTail` for any target `x : R →+* S`. -/
theorem ball_dml_of_injective_lift
    {R S A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing S] [IsLocalRing S]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {d : ℕ} (ram : maximalIdeal S ^ d ≤ Ideal.span {(p : S)})
    (sep : ∀ a : S, (∀ u : S →+ ℤ_[p], u a = 0) → a = 0)
    (x : R →+* S) [IsLocalHom x]
    (Φ : R →+* R) [IsLocalHom Φ]
    (lam₀ : R →+* A) [IsLocalHom lam₀] (hlam₀ : Function.Injective lam₀)
    (hlift : ∀ j : ℕ, 1 ≤ j → ∃ lamj : R →+* A, IsLocalHom lamj ∧ lamj.comp (Φ ^ j) = lam₀)
    (T : Set R) :
    PeriodicTail (fun n : ℕ => ∀ r ∈ T, x ((Φ ^ n) r) = 0) :=
  periodicTail_of_eventually_id_mod_pow hp ram sep x Φ
    (automorphism_mod_pow_of_injective_lift Φ lam₀ hlam₀ hlift) T

/-! ### Part 3: Domain criterion and Krull-dimension injectivity -/

private theorem pow_mul_eq_zero_of_nzd {R : Type*} [CommRing R] {p : R}
    (hnd : ∀ x : R, p * x = 0 → x = 0) :
    ∀ (k : ℕ) (x : R), p ^ k * x = 0 → x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ', mul_assoc] at hx
    exact ih x (hnd _ hx)

/-- If `R` is a Noetherian local ring, `p ∈ m_R` is a nonzerodivisor, and `R ⧸ (p)` is
an integral domain, then `R` is an integral domain. -/
theorem domain_of_nondivisor_domain_quot
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {p : R} (hp : p ∈ maximalIdeal R) (hnd : ∀ x : R, p * x = 0 → x = 0)
    [IsDomain (R ⧸ Ideal.span {p})] : IsDomain R := by
  suffices NoZeroDivisors R from NoZeroDivisors.to_isDomain R
  have hp_span : Ideal.span {p} ≤ maximalIdeal R :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
  have hp_pow_span : ∀ k : ℕ, Ideal.span {p ^ k} ≤ maximalIdeal R ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Ideal.span_singleton_one, Ideal.one_eq_top]
    | succ k ih =>
      rw [← Ideal.span_singleton_pow, pow_succ, pow_succ]
      exact Ideal.mul_mono (by rw [Ideal.span_singleton_pow]; exact ih) hp_span
  have hmul_zero : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b = 0 → a = 0 := by
    intro a b ha hb hab
    have hexM : ∃ M : ℕ, b ∉ Ideal.span {p ^ M} := by
      have hne_iInf : b ∉ (⨅ M : ℕ, maximalIdeal R ^ M) := by
        rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top]
        exact hb
      rw [Ideal.mem_iInf] at hne_iInf
      push Not at hne_iInf
      obtain ⟨M, hM⟩ := hne_iInf
      exact ⟨M, fun h => hM (hp_pow_span M h)⟩
    classical
    let M₀ := Nat.find hexM
    have hM₀_not : b ∉ Ideal.span {p ^ M₀} := Nat.find_spec hexM
    have hM₀_pos : 0 < M₀ := by
      by_contra h0
      have hM0 : M₀ = 0 := by omega
      rw [hM0, pow_zero, Ideal.span_singleton_one] at hM₀_not
      exact hM₀_not Submodule.mem_top
    let j₀ := M₀ - 1
    have hj₀_succ : j₀ + 1 = M₀ := Nat.sub_add_cancel hM₀_pos
    have hb_in : b ∈ Ideal.span {p ^ j₀} :=
      not_not.mp (Nat.find_min hexM (show j₀ < M₀ by omega))
    obtain ⟨b₀, hb_eq⟩ := Ideal.mem_span_singleton.mp hb_in
    have hb₀_not : b₀ ∉ Ideal.span {p} := by
      intro hmem
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      apply hM₀_not
      rw [← hj₀_succ]
      exact Ideal.mem_span_singleton.mpr ⟨c, by rw [hb_eq, pow_succ]; ring⟩
    have hab₀ : a * b₀ = 0 := by
      apply pow_mul_eq_zero_of_nzd hnd j₀
      calc p ^ j₀ * (a * b₀) = a * (p ^ j₀ * b₀) := by ring
        _ = a * b := by rw [← hb_eq]
        _ = 0 := hab
    have hdiv_a : ∀ k : ℕ, ∃ a' : R, a = p ^ k * a' ∧ a' * b₀ = 0 := by
      intro k
      induction k with
      | zero => exact ⟨a, by simp, hab₀⟩
      | succ k ih =>
        obtain ⟨a', ha_eq, ha'b₀⟩ := ih
        have hq : Ideal.Quotient.mk (Ideal.span {p}) a' *
            Ideal.Quotient.mk (Ideal.span {p}) b₀ = 0 := by
          rw [← map_mul, ha'b₀, map_zero]
        have ha'0 : Ideal.Quotient.mk (Ideal.span {p}) a' = 0 :=
          (mul_eq_zero.mp hq).resolve_right
            (fun h => hb₀_not (Ideal.Quotient.eq_zero_iff_mem.mp h))
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha'0)
        have hcb₀ : c * b₀ = 0 := hnd (c * b₀) (by
          calc p * (c * b₀) = (p * c) * b₀ := (mul_assoc p c b₀).symm
            _ = a' * b₀ := by rw [← hc]
            _ = 0 := ha'b₀)
        exact ⟨c, by calc a = p ^ k * a' := ha_eq
            _ = p ^ k * (p * c) := by rw [hc]
            _ = p ^ (k + 1) * c := by rw [pow_succ]; ring, hcb₀⟩
    have ha_mem : a ∈ ⨅ k : ℕ, maximalIdeal R ^ k := by
      rw [Ideal.mem_iInf]
      intro k
      obtain ⟨a', ha_eq, _⟩ := hdiv_a k
      exact hp_pow_span k (Ideal.mem_span_singleton.mpr ⟨a', ha_eq⟩)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at ha_mem
    exact ha_mem
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  exact hne.1 (hmul_zero hne.1 hne.2 hab)

/-- If `R` is an integral domain of Krull dimension `N + 1` and `lam₀ : R →+* A` pulls back a
strictly increasing chain of `N + 2` prime ideals `Q 0 = ⊥ < Q 1 < ... < Q (N + 1)` in `A`
to a strictly increasing chain in `R`, then `lam₀` is injective. -/
theorem injective_of_prime_chain
    {R A : Type*} [CommRing R] [IsDomain R] [CommRing A]
    (N : ℕ) (hdim : ringKrullDim R = ((N + 1 : ℕ) : WithBot ℕ∞))
    (lam₀ : R →+* A)
    (Q : Fin (N + 2) → Ideal A) [∀ i, (Q i).IsPrime]
    (hP : StrictMono (fun i => (Q i).comap lam₀)) :
    Function.Injective lam₀ := by
  suffices hker : RingHom.ker lam₀ = ⊥ from
    fun b₁ b₂ h => sub_eq_zero.mp (by
      have : b₁ - b₂ ∈ RingHom.ker lam₀ := by rw [RingHom.mem_ker, map_sub, h, sub_self]
      rw [hker, Ideal.mem_bot] at this
      exact this)
  by_contra hne
  obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hr_nzd : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr_ne
  have hspan : Ideal.span {r} ≤ RingHom.ker lam₀ :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr hr_mem
  have hnt : Nontrivial (R ⧸ Ideal.span {r}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop => by
      have h1_ker : (1 : R) ∈ RingHom.ker lam₀ := hspan (htop ▸ Submodule.mem_top)
      have hlam1 : (1 : A) = 0 := by simpa [RingHom.mem_ker] using h1_ker
      have hQ1_top : Q ⟨1, by omega⟩ = ⊤ :=
        eq_top_iff.mpr fun y _ => by
          rw [← mul_one y, hlam1, mul_zero]
          exact (Q ⟨1, by omega⟩).zero_mem
      exact Ideal.IsPrime.ne_top (inferInstance : (Q ⟨1, by omega⟩).IsPrime) hQ1_top
  have : Nonempty (PrimeSpectrum.zeroLocus (R := R) (Ideal.span {r})) := by
    rw [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty, ne_eq,
      PrimeSpectrum.zeroLocus_empty_iff_eq_top]
    exact Ideal.Quotient.nontrivial_iff.mp hnt
  have hge : ((N + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {r}) := by
    rw [ringKrullDim_quotient]
    let l : LTSeries (PrimeSpectrum.zeroLocus (R := R) (Ideal.span {r})) :=
      { length := N + 1
        toFun := fun k => ⟨⟨(Q ⟨k.val, by omega⟩).comap lam₀, inferInstance⟩,
          fun x hx => by
            have hx_span : x ∈ Ideal.span {r} := SetLike.mem_coe.mp hx
            have hx_ker : x ∈ RingHom.ker lam₀ := hspan hx_span
            rw [RingHom.mem_ker] at hx_ker
            exact Ideal.mem_comap.mpr (by simp [hx_ker])⟩
        step := fun k => hP (show k.val < k.val + 1 by omega) }
    exact_mod_cast Order.le_krullDim_iff.mpr ⟨l, rfl⟩
  have hle_dim : ringKrullDim (R ⧸ Ideal.span {r}) + 1 ≤ ((N + 1 : ℕ) : WithBot ℕ∞) := by
    calc ringKrullDim (R ⧸ Ideal.span {r}) + 1
        ≤ ringKrullDim R := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr_nzd
      _ = ((N + 1 : ℕ) : WithBot ℕ∞) := hdim
  have hle_N : ringKrullDim (R ⧸ Ideal.span {r}) ≤ (N : WithBot ℕ∞) := by
    cases h : ringKrullDim (R ⧸ Ideal.span {r}) with
    | bot => exact bot_le
    | coe a =>
      rw [h] at hle_dim
      cases a with
      | top =>
        simp at hle_dim
        cases hle_dim
      | coe k =>
        have hk : k + 1 ≤ N + 1 := by
          have : ((k + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((N + 1 : ℕ) : WithBot ℕ∞) := by
            simpa using hle_dim
          exact_mod_cast this
        exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  exact not_lt_of_ge hge (lt_of_le_of_lt hle_N (by norm_cast; omega))

/-- Tail inclusion `{j : Fin N // m ≤ j.val} ↪ Fin N`. -/
def finTailEmb (N m : ℕ) : {j : Fin N // m ≤ j.val} ↪ Fin N :=
  ⟨fun j => j.val, fun _ _ h => Subtype.ext h⟩

private theorem killCompl_fin_zero {S : Type*} [CommRing S] (N : ℕ)
    (f : MvPowerSeries (Fin N) S)
    (hf : MvPowerSeries.killCompl (R := S) (finTailEmb N 0) f = 0) : f = 0 := by
  have hge : ∀ j : Fin N, 0 ≤ j.val := fun j => Nat.zero_le j.val
  let eqv : {j : Fin N // 0 ≤ j.val} ≃ Fin N :=
    { toFun := fun j => j.val
      invFun := fun j => ⟨j, hge j⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  ext d
  let d' : {j : Fin N // 0 ≤ j.val} →₀ ℕ := Finsupp.equivMapDomain eqv.symm d
  have hd_eq : Finsupp.embDomain (finTailEmb N 0) d' = d := by
    ext j
    rw [Finsupp.embDomain_apply]
    have hmem : ∃ a : {t : Fin N // 0 ≤ t.val}, (finTailEmb N 0) a = j :=
      ⟨eqv.symm j, eqv.apply_symm_apply j⟩
    simp only [hmem, ↓reduceDIte]
    have hch : hmem.choose = eqv.symm j :=
      eqv.injective (hmem.choose_spec.trans (eqv.apply_symm_apply j).symm)
    rw [hch]
    have h1 := Finsupp.equivMapDomain_apply eqv.symm d (eqv.symm j)
    rw [eqv.symm_symm, eqv.apply_symm_apply] at h1
    exact h1
  have h0 := congrArg (MvPowerSeries.coeff d') hf
  rw [MvPowerSeries.coeff_killCompl, hd_eq, MvPowerSeries.coeff_zero] at h0
  exact h0

private theorem finSucc_symm_C_mem_span {S : Type*} [CommRing S] (N m : ℕ)
    (a : MvPowerSeries (Fin N) S)
    (ha : a ∈ Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < m})) :
    (MvPowerSeries.finSuccEquiv S N).symm (PowerSeries.C a) ∈
      Ideal.span (MvPowerSeries.X '' {j : Fin (N + 1) | j.val < m + 1}) := by
  let φ : MvPowerSeries (Fin N) S →+* MvPowerSeries (Fin (N + 1)) S :=
    (MvPowerSeries.finSuccEquiv S N).symm.toRingHom.comp PowerSeries.C
  change φ a ∈ Ideal.span (MvPowerSeries.X '' {j : Fin (N + 1) | j.val < m + 1})
  refine Submodule.span_induction
    (p := fun x _ => φ x ∈ Ideal.span (MvPowerSeries.X '' {j : Fin (N + 1) | j.val < m + 1}))
    ?_ (by rw [map_zero]; exact Ideal.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
    (fun r _ _ hx => by
      rw [smul_eq_mul, map_mul]
      exact (Ideal.span (MvPowerSeries.X '' {j : Fin (N + 1) | j.val < m + 1})).mul_mem_left
        (φ r) hx) ha
  rintro _ ⟨j, hj, rfl⟩
  rw [Set.mem_ofPred_eq] at hj
  have hj' : j.succ ∈ {i : Fin (N + 1) | i.val < m + 1} := by
    simp only [Set.mem_ofPred_eq, Fin.val_succ]
    omega
  have hmem : MvPowerSeries.X (R := S) j.succ ∈
      Ideal.span (MvPowerSeries.X '' {i : Fin (N + 1) | i.val < m + 1}) :=
    Ideal.subset_span ⟨j.succ, hj', rfl⟩
  have hφ : φ (MvPowerSeries.X j) = MvPowerSeries.X j.succ := by
    apply (MvPowerSeries.finSuccEquiv S N).injective
    simp [φ]
  rwa [hφ]

/-- The kernel of `MvPowerSeries.killCompl` for `finTailEmb N m` is the
ideal generated by `{X j | j.val < m}`. -/
theorem ker_killCompl_fin {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    (N : ℕ) :
    ∀ {m : ℕ}, m ≤ N →
      RingHom.ker (MvPowerSeries.killCompl (R := S) (finTailEmb N m)).toRingHom =
        Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < m}) := by
  induction N with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    have hempty : {j : Fin 0 | j.val < 0} = ∅ := by ext j; exact Fin.elim0 j
    rw [hempty, Set.image_empty, Ideal.span_empty]
    ext f
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_bot]
    exact ⟨killCompl_fin_zero 0 f, fun h => by simp [h]⟩
  | succ N ih =>
    intro m hm
    let P := MvPowerSeries (Fin (N + 1)) S
    let e := finTailEmb (N + 1) m
    let I : Ideal P := Ideal.span (MvPowerSeries.X '' {j : Fin (N + 1) | j.val < m})
    change RingHom.ker (MvPowerSeries.killCompl (R := S) e).toRingHom = I
    apply le_antisymm
    · intro f hf
      by_cases hm0 : m = 0
      · subst hm0
        have hbot : I = ⊥ := by
          have hempty : {j : Fin (N + 1) | j.val < 0} = ∅ := by
            ext j; simp
          dsimp only [I]
          rw [hempty, Set.image_empty, Ideal.span_empty]
        rw [hbot, Ideal.mem_bot]
        exact killCompl_fin_zero (N + 1) f hf
      · let F := MvPowerSeries.finSuccEquiv S N f
        have hkf : MvPowerSeries.killCompl (R := S) e f = 0 := hf
        have hcoeff0 : PowerSeries.coeff 0 F ∈
            Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < m - 1}) := by
          have hm' : m - 1 ≤ N := by omega
          rw [← ih hm', RingHom.mem_ker]
          ext d
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coeff_killCompl,
            MvPowerSeries.coeff_zero]
          dsimp only [F]
          let e' := finTailEmb N (m - 1)
          let dFin : Fin N →₀ ℕ := Finsupp.embDomain e' d
          rw [MvPowerSeries.coeff_coeff_finSuccEquiv f]
          let d' : {j : Fin (N + 1) // m ≤ j.val} →₀ ℕ :=
            Finsupp.onFinset
              (Finset.univ.filter fun j : {j : Fin (N + 1) // m ≤ j.val} =>
                Finsupp.cons 0 dFin j.val ≠ 0)
              (fun j => Finsupp.cons 0 dFin j.val)
              (fun j hj => by simp [hj])
          have hd_apply : ∀ j : {t : Fin (N + 1) // m ≤ t.val},
              d' j = Finsupp.cons 0 dFin j.val := fun _ => rfl
          have hd_eq : Finsupp.embDomain e d' = Finsupp.cons 0 dFin := by
            ext i
            rw [Finsupp.embDomain_apply]
            cases i using Fin.cases with
            | zero =>
              have hnot : ¬ ∃ a : {t : Fin (N + 1) // m ≤ t.val}, e a = 0 := by
                rintro ⟨j, hjeq⟩
                have hjm : m ≤ j.val.val := j.property
                have h0 : j.val.val = 0 := congrArg Fin.val hjeq
                omega
              simp only [hnot, ↓reduceDIte, Finsupp.cons_zero]
            | succ j =>
              by_cases hjm : m ≤ j.val + 1
              · let idx : {t : Fin (N + 1) // m ≤ t.val} := ⟨j.succ, hjm⟩
                have hmem_e : ∃ a : {t : Fin (N + 1) // m ≤ t.val}, e a = j.succ := ⟨idx, rfl⟩
                simp only [hmem_e, ↓reduceDIte]
                have hch : hmem_e.choose = idx := e.injective hmem_e.choose_spec
                rw [hch, hd_apply]
              · have hnot_e : ¬ ∃ a : {t : Fin (N + 1) // m ≤ t.val}, e a = j.succ := by
                  rintro ⟨a, ha⟩
                  have : a.val.val = j.val + 1 := congrArg Fin.val ha
                  have := a.property
                  omega
                have hnot' : ¬ ∃ a : {t : Fin N // m - 1 ≤ t.val}, e' a = j := by
                  rintro ⟨t, hteq⟩
                  have : t.val = j.val := congrArg Fin.val hteq
                  have ht : m - 1 ≤ t.val := t.property
                  omega
                simp only [hnot_e, ↓reduceDIte, Finsupp.cons_succ]
                dsimp only [dFin]
                rw [Finsupp.embDomain_apply]
                simp only [hnot', ↓reduceDIte]
          have h0 := congrArg (MvPowerSeries.coeff d') hkf
          rw [MvPowerSeries.coeff_killCompl, hd_eq, MvPowerSeries.coeff_zero] at h0
          exact h0
        let H : PowerSeries (MvPowerSeries (Fin N) S) :=
          PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) F)
        have hFH : F = PowerSeries.C (PowerSeries.coeff 0 F) + PowerSeries.X * H := by
          ext k
          cases k with
          | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
          | succ k => simp [H, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        have hf_eq : f = (MvPowerSeries.finSuccEquiv S N).symm (PowerSeries.C (PowerSeries.coeff 0 F)) +
            MvPowerSeries.X (0 : Fin (N + 1)) * (MvPowerSeries.finSuccEquiv S N).symm H := by
          calc f = (MvPowerSeries.finSuccEquiv S N).symm F := (AlgEquiv.symm_apply_apply _ _).symm
            _ = (MvPowerSeries.finSuccEquiv S N).symm
                  (PowerSeries.C (PowerSeries.coeff 0 F) + PowerSeries.X * H) := by
                conv_lhs => rw [hFH]
            _ = (MvPowerSeries.finSuccEquiv S N).symm (PowerSeries.C (PowerSeries.coeff 0 F)) +
                  MvPowerSeries.X (0 : Fin (N + 1)) * (MvPowerSeries.finSuccEquiv S N).symm H := by
                rw [map_add, map_mul]
                congr 2
                apply (MvPowerSeries.finSuccEquiv S N).injective
                simp [MvPowerSeries.finSuccEquiv_X_zero]
        have hX0_mem : MvPowerSeries.X (0 : Fin (N + 1)) ∈ I :=
          Ideal.subset_span ⟨0, by simp only [Set.mem_ofPred_eq, Fin.val_zero]; omega, rfl⟩
        have hmi : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
        have hmem0 := finSucc_symm_C_mem_span N (m - 1) _ hcoeff0
        rw [hmi] at hmem0
        rw [hf_eq]
        exact Ideal.add_mem I hmem0 (Ideal.mul_mem_right _ I hX0_mem)
    · rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hnot : j ∉ Set.range e := by
        rintro ⟨k, rfl⟩
        exact Nat.not_lt.mpr k.property hj
      exact MvPowerSeries.killCompl_X_eq_zero hnot

/-- Paper §6 Krull-dimension injectivity on `MvPowerSeries (Fin N) S`:
if `R` is a domain of Krull dimension `N + 1`, `lam₀ p = C π` with `π ≠ 0`, `(π)` is prime in `S`,
and every coordinate `X i` satisfies `C π ^ c * X i ∈ range lam₀`, then `lam₀` is injective. -/
theorem injective_of_dim_chain
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [IsLocalRing S]
    [IsNoetherianRing S]
    (N : ℕ) (hdim : ringKrullDim R = ((N + 1 : ℕ) : WithBot ℕ∞))
    (lam₀ : R →+* MvPowerSeries (Fin N) S)
    (p : R) (π : S) (hπ : π ≠ 0) (hπ_prime : (Ideal.span {π}).IsPrime)
    (hlamp : lam₀ p = MvPowerSeries.C π)
    (hcoord : ∀ i : Fin N, ∃ c : ℕ, ∃ r : R,
      lam₀ r = (MvPowerSeries.C π) ^ c * MvPowerSeries.X i) :
    Function.Injective lam₀ := by
  have : Nontrivial S := ⟨1, 0, fun h => hπ (by simpa using h.symm)⟩
  have : (Ideal.span {π}).IsPrime := hπ_prime
  have : IsLocalRing (S ⧸ Ideal.span {π}) := by
    refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy => ?_
    rw [mem_nonunits_iff] at hx hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : a ∈ maximalIdeal S := by
      by_contra hna
      exact hx (IsUnit.map (Ideal.Quotient.mk (Ideal.span {π}))
        ((IsLocalRing.notMem_maximalIdeal (R := S) (x := a)).mp hna))
    have hb : b ∈ maximalIdeal S := by
      by_contra hnb
      exact hy (IsUnit.map (Ideal.Quotient.mk (Ideal.span {π}))
        ((IsLocalRing.notMem_maximalIdeal (R := S) (x := b)).mp hnb))
    rcases hxy with ⟨u, hu⟩
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : S ⧸ Ideal.span {π})
    have hsub : (a + b) * c - 1 ∈ Ideal.span {π} := by
      refine Ideal.Quotient.eq.mp ?_
      rw [map_mul, map_add, map_one, hc, ← hu]
      exact u.mul_inv
    have hπ_m : π ∈ maximalIdeal S := by
      by_contra hπn
      exact hπ_prime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span rfl)
          ((IsLocalRing.notMem_maximalIdeal (R := S) (x := π)).mp hπn))
    have h1 : (1 : S) ∈ maximalIdeal S := by
      have hsub' := Ideal.sub_mem _
        (Ideal.mul_mem_right c _ (Ideal.add_mem _ ha hb))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_m) hsub)
      rw [sub_sub_cancel] at hsub'
      exact hsub'
    exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let A := MvPowerSeries (Fin N) S
  let Q : Fin (N + 2) → Ideal A := fun k =>
    if k.val = N + 1 then
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {π})).comp
        (MvPowerSeries.constantCoeff : A →+* S))
    else
      Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < k.val})
  have hQ_prime : ∀ k : Fin (N + 2), (Q k).IsPrime := by
    intro k
    by_cases hk : k.val = N + 1
    · simp only [Q, hk, ↓reduceIte]
      exact RingHom.ker_isPrime
        ((Ideal.Quotient.mk (Ideal.span {π})).comp (MvPowerSeries.constantCoeff : A →+* S))
    · simp only [Q, hk, ↓reduceIte]
      have hker := ker_killCompl_fin (S := S) N (show k.val ≤ N by omega)
      rw [← hker]
      have : IsDomain (MvPowerSeries {j : Fin N // k.val ≤ j.val} S) :=
        NoZeroDivisors.to_isDomain _
      exact RingHom.ker_isPrime _
  have hkill_mem : ∀ (k : ℕ) (hk : k ≤ N) (x : A),
      x ∈ Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < k}) →
      MvPowerSeries.killCompl (R := S) (finTailEmb N k) x = 0 := by
    intro k hk x hx
    have hker := ker_killCompl_fin (S := S) N hk
    rw [← hker] at hx
    exact hx
  have hP : StrictMono (fun i => (Q i).comap lam₀) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have hle : (Q i.castSucc).comap lam₀ ≤ (Q i.succ).comap lam₀ := by
      have hi_ne1 : i.castSucc.val ≠ N + 1 := by simp only [Fin.val_castSucc]; omega
      by_cases hs : i.succ.val = N + 1
      · simp only [Q, hi_ne1, hs, ↓reduceIte]
        intro x hx
        rw [Ideal.mem_comap] at hx ⊢
        have hx' : lam₀ x ∈ Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < N}) := by
          have hs' : i.val + 1 = N + 1 := hs
          have hiN : i.castSucc.val = N := by simp only [Fin.val_castSucc]; omega
          rwa [hiN] at hx
        have hcc0 : MvPowerSeries.constantCoeff (lam₀ x) = 0 := by
          have hle_cc : Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < N}) ≤
              RingHom.ker (MvPowerSeries.constantCoeff : A →+* S) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, _, rfl⟩
            simp
          exact hle_cc hx'
        rw [RingHom.mem_ker, RingHom.comp_apply, hcc0, map_zero]
      · simp only [Q, hi_ne1, hs, ↓reduceIte]
        exact Ideal.comap_mono (Ideal.span_mono (Set.image_mono fun j hj => by
          simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ] at hj ⊢; omega))
    have hne : (Q i.castSucc).comap lam₀ ≠ (Q i.succ).comap lam₀ := by
      intro heq
      have hi_ne1 : i.castSucc.val ≠ N + 1 := by simp only [Fin.val_castSucc]; omega
      by_cases hs : i.succ.val = N + 1
      · have hi_eq : i.val = N := by simp only [Fin.val_succ] at hs; omega
        have hp_mem : p ∈ (Q i.succ).comap lam₀ := by
          rw [Ideal.mem_comap]
          simp only [Q, hs, ↓reduceIte]
          rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hlamp,
            MvPowerSeries.constantCoeff_C]
          exact Ideal.subset_span rfl
        rw [← heq] at hp_mem
        have hx' : lam₀ p ∈ Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < N}) := by
          have h1 : lam₀ p ∈ Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < i.castSucc.val}) := by
            simpa only [Q, hi_ne1, ↓reduceIte] using Ideal.mem_comap.mp hp_mem
          simpa only [Fin.val_castSucc, hi_eq] using h1
        have hkill := hkill_mem N le_rfl (lam₀ p) hx'
        have hC_id : MvPowerSeries.killCompl (R := S) (finTailEmb N N) (MvPowerSeries.C π) =
            MvPowerSeries.C π := by simp
        rw [hlamp, hC_id] at hkill
        have h0 := congrArg (MvPowerSeries.coeff 0) hkill
        simp [MvPowerSeries.coeff_C, MvPowerSeries.coeff_zero, hπ] at h0
      · have hi_lt : i.val < N := by simp only [Fin.val_succ] at hs; omega
        let idx : Fin N := ⟨i.val, hi_lt⟩
        obtain ⟨c, r, hr⟩ := hcoord idx
        have hr_mem : r ∈ (Q i.succ).comap lam₀ := by
          rw [Ideal.mem_comap]
          have hs_ne1 : i.succ.val ≠ N + 1 := hs
          dsimp only [Q]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hs_ne1), hr]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨idx, by simp [idx], rfl⟩)
        rw [← heq] at hr_mem
        have hrx' : lam₀ r ∈ Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < i.val}) := by
          have h1 : lam₀ r ∈ Ideal.span (MvPowerSeries.X '' {j : Fin N | j.val < i.castSucc.val}) := by
            simpa only [Q, hi_ne1, ↓reduceIte] using Ideal.mem_comap.mp hr_mem
          simpa only [Fin.val_castSucc] using h1
        have hkill := hkill_mem i.val (by omega) (lam₀ r) hrx'
        let sub_idx : {j : Fin N // i.val ≤ j.val} := ⟨idx, le_rfl⟩
        have hval : MvPowerSeries.killCompl (R := S) (finTailEmb N i.val) (lam₀ r) =
            MvPowerSeries.C (π ^ c) * MvPowerSeries.X sub_idx := by
          rw [hr, map_mul, map_pow]
          have hC : MvPowerSeries.killCompl (R := S) (finTailEmb N i.val) (MvPowerSeries.C π) =
              MvPowerSeries.C π := by simp
          have hX : MvPowerSeries.killCompl (R := S) (finTailEmb N i.val) (MvPowerSeries.X idx) =
              MvPowerSeries.X sub_idx :=
            MvPowerSeries.killCompl_X sub_idx
          rw [hC, hX, ← map_pow]
        rw [hval] at hkill
        have hC_ne : (MvPowerSeries.C (π ^ c) :
            MvPowerSeries {j : Fin N // i.val ≤ j.val} S) ≠ 0 := by
          intro h0
          have := congrArg (MvPowerSeries.constantCoeff) h0
          simp [pow_ne_zero c hπ] at this
        have hX_ne : (MvPowerSeries.X sub_idx :
            MvPowerSeries {j : Fin N // i.val ≤ j.val} S) ≠ 0 := by
          intro h0
          have := congrArg (MvPowerSeries.coeff (Finsupp.single sub_idx 1)) h0
          simp [MvPowerSeries.coeff_X] at this
        exact mul_ne_zero hC_ne hX_ne hkill
    exact ⟨hle, fun h => hne (le_antisymm hle h)⟩
  exact injective_of_prime_chain N hdim lam₀ Q hP

/-! ### Part 4: 1D formal disc isomorphism, evaluation, preimages, and boundary open locus -/

/-- Canonical ring isomorphism `MvPowerSeries (Fin 1) S ≃+* PowerSeries S`. -/
noncomputable def mvPowerSeriesFinOneEquiv (S : Type*) [CommRing S] :
    MvPowerSeries (Fin 1) S ≃+* PowerSeries S :=
  let f : Fin 1 → Unit := fun _ => ()
  let g : Unit → Fin 1 := fun _ => 0
  haveI : Filter.TendstoCofinite f := inferInstance
  haveI : Filter.TendstoCofinite g := inferInstance
  { toFun := MvPowerSeries.rename f
    invFun := MvPowerSeries.rename g
    left_inv := fun p => by
      rw [MvPowerSeries.rename_rename f g p]
      have hgf : g ∘ f = id := funext fun _ => Subsingleton.elim _ _
      simp only [hgf, MvPowerSeries.rename_id_apply]
    right_inv := fun p => by
      rw [MvPowerSeries.rename_rename g f p]
      have hfg : f ∘ g = id := funext fun _ => rfl
      simp only [hfg, MvPowerSeries.rename_id_apply]
    map_mul' := map_mul (MvPowerSeries.rename f)
    map_add' := map_add (MvPowerSeries.rename f) }

@[simp]
theorem mvPowerSeriesFinOneEquiv_C (S : Type*) [CommRing S] (r : S) :
    mvPowerSeriesFinOneEquiv S (MvPowerSeries.C r) = PowerSeries.C r :=
  MvPowerSeries.rename_C (R := S) (f := fun _ : Fin 1 => ()) r

@[simp]
theorem mvPowerSeriesFinOneEquiv_X (S : Type*) [CommRing S] :
    mvPowerSeriesFinOneEquiv S (MvPowerSeries.X 0) = PowerSeries.X :=
  MvPowerSeries.rename_X (R := S) (f := fun _ : Fin 1 => ()) (0 : Fin 1)

/-- Evaluating a compatible family `lamj : R →+* PowerSeries S` along an evaluation
homomorphism `ev : PowerSeries S →+* S` produces a base point `y₀ : R →+* S` and
compatible preimages `yj j` along `f ^ j`. -/
theorem disc_eval_preimages
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* R) (ev : PowerSeries S →+* S)
    (lam₀ : R →+* PowerSeries S) (lamj : ℕ → (R →+* PowerSeries S))
    (hlift : ∀ j : ℕ, 1 ≤ j → (lamj j).comp (f ^ j) = lam₀) :
    let y₀ : R →+* S := ev.comp lam₀
    let yj : ℕ → (R →+* S) := fun j => ev.comp (lamj j)
    ∀ j : ℕ, 1 ≤ j → (yj j).comp (f ^ j) = y₀ := by
  intro y₀ yj j hj
  dsimp only [yj, y₀]
  rw [RingHom.comp_assoc, hlift j hj]

/-- Instantiation of `disc_eval_preimages` with `PowerSeries.eval₂Hom` at any `z₀ : S`
satisfying `PowerSeries.HasEval z₀` (e.g. `z₀ ∈ maximalIdeal S` in the `m`-adic topology). -/
theorem disc_eval_preimages_of_hasEval
    {R S : Type*} [CommRing R] [CommRing S]
    [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S]
    [T2Space S] [CompleteSpace S]
    (f : R →+* R) (z₀ : S) (hz₀ : PowerSeries.HasEval z₀)
    (lam₀ : R →+* PowerSeries S) (lamj : ℕ → (R →+* PowerSeries S))
    (hlift : ∀ j : ℕ, 1 ≤ j → (lamj j).comp (f ^ j) = lam₀) :
    ∃ (y₀ : R →+* S) (yj : ℕ → (R →+* S)),
      (∀ j : ℕ, 1 ≤ j → (yj j).comp (f ^ j) = y₀) ∧
      (∀ r : R, y₀ r = PowerSeries.eval₂ (RingHom.id S) z₀ (lam₀ r)) := by
  let ev : PowerSeries S →+* S := PowerSeries.eval₂Hom (φ := RingHom.id S) continuous_id hz₀
  refine ⟨ev.comp lam₀, fun j => ev.comp (lamj j),
    disc_eval_preimages f ev lam₀ lamj hlift, fun r => ?_⟩
  exact congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id S) continuous_id hz₀) (lam₀ r)

private theorem pow_mem_nzd {S : Type*} [CommRing S] {p : S} (hp : p ∈ nonZeroDivisors S) :
    ∀ n : ℕ, p ^ n ∈ nonZeroDivisors S := by
  intro n
  induction n with
  | zero => rw [pow_zero]; exact Submonoid.one_mem _
  | succ n ih =>
    rw [pow_succ']
    exact mul_mem_nonZeroDivisors.mpr ⟨hp, ih⟩

/-- If `ev : PowerSeries S →+* S` sends `C r ↦ r` and `X ↦ z₀`, and a boundary element
`g ∈ R` maps under `lam₀` to `(C p) ^ h * X ^ b * u` with `u` a unit in `PowerSeries S`, then
`(ev.comp lam₀) g = p ^ h * z₀ ^ b * ev u` with `ev u` a unit in `S`, which is nonzero whenever
`S` is nontrivial and `p, z₀ ∈ nonZeroDivisors S` (in particular in any integral domain with
`p ≠ 0` and `z₀ ≠ 0`). -/
theorem disc_eval_boundary_ne_zero
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (ev : PowerSeries S →+* S) (z₀ p : S)
    (hevC : ∀ r : S, ev (PowerSeries.C r) = r) (hevX : ev PowerSeries.X = z₀)
    (lam₀ : R →+* PowerSeries S) (g : R) (h b : ℕ) (u : PowerSeries S)
    (hu : IsUnit u) (himg : lam₀ g = (PowerSeries.C p) ^ h * PowerSeries.X ^ b * u)
    (hp : p ∈ nonZeroDivisors S) (hz₀ : z₀ ∈ nonZeroDivisors S) :
    IsUnit (ev u) ∧ (ev.comp lam₀) g = p ^ h * z₀ ^ b * ev u ∧ (ev.comp lam₀) g ≠ 0 := by
  have hev_g : (ev.comp lam₀) g = p ^ h * z₀ ^ b * ev u := by
    simp only [RingHom.comp_apply, himg, map_mul, map_pow, hevC, hevX]
  have hu_ev : IsUnit (ev u) := hu.map ev
  refine ⟨hu_ev, hev_g, ?_⟩
  intro h0
  rw [hev_g] at h0
  have hpow : p ^ h * z₀ ^ b ∈ nonZeroDivisors S :=
    mul_mem_nonZeroDivisors.mpr ⟨pow_mem_nzd hp h, pow_mem_nzd hz₀ b⟩
  rcases mem_nonZeroDivisors_iff.mp hpow with ⟨hL, _⟩
  exact hu_ev.ne_zero (hL (ev u) h0)

/-- `MvPowerSeries (Fin 1) S` specialization of `disc_eval_preimages` and
`disc_eval_boundary_ne_zero`: evaluating at `z₀` sends a boundary element
`lam₀ g = (C p) ^ h * (X 0) ^ b * u` (with `IsUnit u`) to `p ^ h * z₀ ^ b * unit ≠ 0`
(which is `p ^ (h + b) * unit ≠ 0` at `z₀ = p`). -/
theorem disc_eval_mv_boundary_ne_zero
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (f : R →+* R) (ev : PowerSeries S →+* S) (z₀ p : S)
    (hevC : ∀ r : S, ev (PowerSeries.C r) = r) (hevX : ev PowerSeries.X = z₀)
    (lam₀ : R →+* MvPowerSeries (Fin 1) S) (lamj : ℕ → (R →+* MvPowerSeries (Fin 1) S))
    (hlift : ∀ j : ℕ, 1 ≤ j → (lamj j).comp (f ^ j) = lam₀)
    (g : R) (h b : ℕ) (u : MvPowerSeries (Fin 1) S) (hu : IsUnit u)
    (himg : lam₀ g = (MvPowerSeries.C p) ^ h * (MvPowerSeries.X 0) ^ b * u)
    (hp : p ∈ nonZeroDivisors S) (hz₀ : z₀ ∈ nonZeroDivisors S) :
    let e := mvPowerSeriesFinOneEquiv S
    let evM : MvPowerSeries (Fin 1) S →+* S := ev.comp e.toRingHom
    let y₀ : R →+* S := evM.comp lam₀
    (∀ j : ℕ, 1 ≤ j → ((evM.comp (lamj j))).comp (f ^ j) = y₀) ∧
    IsUnit (evM u) ∧ y₀ g = p ^ h * z₀ ^ b * evM u ∧ y₀ g ≠ 0 := by
  intro e evM y₀
  have hpre : ∀ j : ℕ, 1 ≤ j → (evM.comp (lamj j)).comp (f ^ j) = y₀ := by
    intro j hj
    dsimp only [y₀, evM]
    rw [RingHom.comp_assoc, hlift j hj]
  have himg' : e (lam₀ g) = (PowerSeries.C p) ^ h * PowerSeries.X ^ b * e u := by
    rw [himg, map_mul, map_mul, map_pow, map_pow, mvPowerSeriesFinOneEquiv_C,
      mvPowerSeriesFinOneEquiv_X]
  have hu' : IsUnit (e u) := hu.map e.toRingHom
  obtain ⟨hu_ev, hev_g, hne⟩ :=
    disc_eval_boundary_ne_zero ev z₀ p hevC hevX (e.toRingHom.comp lam₀) g h b (e u) hu' himg' hp hz₀
  exact ⟨hpre, hu_ev, hev_g, hne⟩

end DML.FormalDisc
