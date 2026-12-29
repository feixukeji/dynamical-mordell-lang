import GeometricQuadratic
import MaximalTangent
import PolarizedRank

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem slow_attraction_three {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f]
    (hr : coverDegree f ≤ 2^2) {p : X} (hp : p ∈ maximalCycles f 2)
    (bad : ∀ n : ℕ, ¬ localIdeal f p (3*n) ≤ maximalIdeal (X.Os p)^(2^n+1)) :
    False := by
  classical
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨hc,a,ha,hfa,_,ht⟩ := hp
  let g := morphismIterate f a
  have := iterate_dominant f a
  obtain ⟨_,_⟩ := finite_flat_iterate f a
  have hg : g p = p := (iterate_apply f a p).trans hfa
  have hr' : coverDegree g ≤ (2^a)^2 := by
    change coverDegree (morphismIterate f a) ≤ _
    rw [degree_iterate f a, ← pow_mul, Nat.mul_comm a 2, pow_mul]
    exact Nat.pow_le_pow_left hr a
  let t := Real.sqrt ((2:ℝ)^a)
  have htwo : (1:ℝ) < 2^a := one_lt_pow₀ (by norm_num) ha.ne'
  have ht1 : 1 < t := by
    dsimp [t]
    exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using htwo)
  have ht2 : t^2 = (2:ℝ)^a := Real.sq_sqrt (by positivity)
  have htlt : t < ((2^a : ℕ) : ℝ) := by
    push_cast
    nlinarith
  obtain ⟨k,hk,hk'⟩ := ht.exceeds ht1.le htlt
  have hmul (i j : ℕ) : attract g p i * attract g p j ≤ attract g p (i+j) :=
    attract_mul_le π dim g hc hg hr' i j
  have hcube : (attract g p k)^3 ≤ attract g p (3*k) := by
    calc
      _ = attract g p k * (attract g p k * attract g p k) := by ring
      _ ≤ attract g p k * attract g p (k+k) := Nat.mul_le_mul_left _ (hmul k k)
      _ ≤ attract g p (k+(k+k)) := hmul _ _
      _ = _ := by congr 1; omega
  have hlarge : 2^(a*k) < (attract g p k)^3 := by
    have hk'' : t^k < (attract g p k : ℝ) := hk'
    have hpow : (2:ℝ)^(a*k) ≤ (t^k)^3 := by
      rw [pow_mul]
      have ht3 : (2:ℝ)^a ≤ t^3 := by nlinarith
      calc
        _ ≤ (t^3)^k := pow_le_pow_left₀ (by positivity) ht3 _
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hh : (2:ℝ)^(a*k) < (attract g p k : ℝ)^3 :=
      hpow.trans_lt (pow_lt_pow_left₀ hk'' (by positivity) (by decide))
    exact_mod_cast hh
  have hle : 2^(a*k)+1 ≤ attract g p (3*k) := (Nat.succ_le_iff).mpr (hlarge.trans_le hcube)
  have hbad : ¬ localIdeal g p (3*k) ≤ maximalIdeal (X.Os p)^(2^(a*k)+1) := by
    intro hh
    apply bad (a*k)
    change DML.Extension.fibreIdeal (morphismIterate f (3 * (a*k))) p ≤ _
    change DML.Extension.fibreIdeal (morphismIterate (morphismIterate f a) (3*k)) p ≤ _ at hh
    rw [iterate_mul_hom, show a*(3*k) = 3*(a*k) by ring] at hh
    exact hh
  exact hbad ((localIdeal_le_attract π dim g hc hg hr' (3*k)).trans
    (Ideal.pow_le_pow_right hle))

set_option backward.isDefEq.respectTransparency false in
theorem slow_quadratic_three {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p : space K} (hm : p ∈ maximalCycles f 2)
    (bad : ∀ n : ℕ, ¬ localIdeal f p (3*n) ≤ maximalIdeal ((space K).Os p)^(2^n+1)) :
    False := by
  have := integral K
  have hdim := rank_two (base K) (surface K)
  have := hdim.smooth
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim, hdim.rdim])
  have hr := polarized_rank (base K) (surface K) f hf (ample K) (by decide : 1 < 2) hp
  exact slow_attraction_three (base K) (surface K) f hr hm bad

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem slow_attraction_stride {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f] (_hf : f ≫ π = π)
    {d b k : ℕ} (hd : 1 < d) (hb : 0 < b) (hk : 0 < k) (hbk : b < d^k)
    (hr : coverDegree f ≤ d^2) {p : X} (hp : p ∈ maximalCycles f d)
    (bad : ∀ n : ℕ, ¬ localIdeal f p (k*n) ≤ maximalIdeal (X.Os p)^(b^n+1)) :
    False := by
  classical
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨hc,a,ha,hfa,_,ht⟩ := hp
  let g := morphismIterate f a
  have := iterate_dominant f a
  obtain ⟨_,_⟩ := finite_flat_iterate f a
  have hg : g p = p := (iterate_apply f a p).trans hfa
  have hr' : coverDegree g ≤ (d^a)^2 := by
    change coverDegree (morphismIterate f a) ≤ _
    rw [degree_iterate f a, ← pow_mul, Nat.mul_comm a 2, pow_mul]
    exact Nat.pow_le_pow_left hr a
  let t : ℝ := ((b:ℝ)^a) ^ ((k:ℝ)⁻¹)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htk : t^k = (b:ℝ)^a := Real.rpow_inv_natCast_pow (by positivity) hk.ne'
  have ht1 : 1 ≤ t := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1) ht0 hk.ne').mp
    rw [one_pow, htk]
    exact one_le_pow₀ (by exact_mod_cast hb)
  have htlt : t < ((d^a : ℕ) : ℝ) := by
    apply (pow_lt_pow_iff_left₀ ht0 (by positivity) hk.ne').mp
    rw [htk]
    have hh : (b:ℝ) < (d:ℝ)^k := by exact_mod_cast hbk
    have hh' := pow_lt_pow_left₀ hh (by positivity) ha.ne'
    push_cast
    rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    exact hh'
  obtain ⟨j,hj,hj'⟩ := ht.exceeds ht1 htlt
  have hmul (i j : ℕ) : attract g p i * attract g p j ≤ attract g p (i+j) :=
    attract_mul_le π dim g hc hg hr' i j
  have hpow (l : ℕ) : (attract g p j)^l ≤ attract g p (l*j) := by
    induction l with
    | zero => simpa using one_le_attract π dim g hc hg hr' 0
    | succ l ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ ih).trans (hmul _ _)
  have hlarge : b^(a*j) < (attract g p j)^k := by
    have hh : t^j < (attract g p j : ℝ) := hj'
    have hh' := pow_lt_pow_left₀ hh (by positivity : 0 ≤ t^j) hk.ne'
    have he : (t^j)^k = (b:ℝ)^(a*j) := by
      rw [← pow_mul, Nat.mul_comm j k, pow_mul, htk, ← pow_mul]
    rw [he] at hh'
    exact_mod_cast hh'
  have hle : b^(a*j)+1 ≤ attract g p (k*j) :=
    (Nat.succ_le_iff).mpr (hlarge.trans_le (hpow k))
  have hbad : ¬ localIdeal g p (k*j) ≤ maximalIdeal (X.Os p)^(b^(a*j)+1) := by
    intro hh
    apply bad (a*j)
    change DML.Extension.fibreIdeal (morphismIterate f (k*(a*j))) p ≤ _
    change DML.Extension.fibreIdeal (morphismIterate (morphismIterate f a) (k*j)) p ≤ _ at hh
    rw [iterate_mul_hom, show a*(k*j) = k*(a*j) by ring] at hh
    exact hh
  exact hbad ((localIdeal_le_attract π dim g hc hg hr' (k*j)).trans
    (Ideal.pow_le_pow_right hle))

end DML.Ramification
