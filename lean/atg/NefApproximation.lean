module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open Set Function

private theorem small_positive_residue {s : ℝ} (hs : Irrational s)
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, M ≤ m ∧ ∃ k : ℤ, 0 < (m : ℝ)*s-k ∧ (m : ℝ)*s-k < ε := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hdZ : DenseRange (fun n : ℤ => n • (s : AddCircle (1 : ℝ))) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa using hs
  have hd : DenseRange (fun n : ℕ => n • (s : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp hdZ
  have hdM : DenseRange (fun n : ℕ => (n+M) • (s : AddCircle (1 : ℝ))) := by
    have hh := (Homeomorph.addRight (M • (s : AddCircle (1 : ℝ)))).surjective.denseRange.comp
      hd (Homeomorph.addRight _).continuous
    simpa only [Function.comp_def, Homeomorph.coe_addRight, add_nsmul] using hh
  have ho : IsOpen ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Ioo 0 ε) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Ioo 0 ε).Nonempty :=
    ⟨_, ε/2, ⟨by linarith,by linarith⟩,rfl⟩
  obtain ⟨n,δ,hδ,he⟩ := hdM.exists_mem_open ho hne
  have he' : (((((n+M : ℕ) : ℝ)*s - δ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub]
    have hm : ((((n+M : ℕ) : ℝ)*s : ℝ) : AddCircle (1 : ℝ)) =
        (n+M) • (s : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    rw [hm]
    exact sub_eq_zero.mpr he.symm
  obtain ⟨k,hk⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.mp he'
  refine ⟨n+M, by omega, k, ?_, ?_⟩
  · simp only [zsmul_eq_mul, mul_one] at hk
    have : ((↑(n+M) : ℝ)*s) - k = δ := by linarith
    rw [this]
    exact hδ.1
  · simp only [zsmul_eq_mul, mul_one] at hk
    have : ((↑(n+M) : ℝ)*s) - k = δ := by linarith
    rw [this]
    exact hδ.2

set_option backward.isDefEq.respectTransparency false in
theorem nef_approximation {s : ℝ} (hs : 0 < s) (hi : Irrational s) (N : ℕ) :
    ∃ m k : ℕ, N ≤ m ∧ (k : ℝ) < (m : ℝ)*s ∧
      (m : ℝ)*(1-2*s*((m : ℝ)*s-k))+((m : ℝ)*s-k)^2-3*((m : ℝ)*s-k) > N := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (2*(N : ℝ)+6) (1/s))
  have hM₁ : 2*(N : ℝ)+6 < M := (le_max_left ..).trans_lt hM
  have hM₂ : 1/s < (M : ℝ) := (le_max_right ..).trans_lt hM
  let ε := min (1/(4*s)) (1/2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨m,hm,k,hk0,hkε⟩ := small_positive_residue hi M hε
  have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hms : 1 < (m : ℝ)*s := by
    have h := (div_lt_iff₀ hs).mp hM₂
    nlinarith
  have hk : 0 ≤ k := by
    have he : (m : ℝ)*s-k < 1/2 := hkε.trans_le (min_le_right ..)
    exact_mod_cast (show (0 : ℝ) ≤ k by linarith)
  have hk' : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
  refine ⟨m,k.toNat,?_,?_,?_⟩
  · have : (N : ℝ) ≤ m := by linarith
    exact_mod_cast this
  · rw [hk']
    linarith
  · rw [hk']
    have hd₁ : (m : ℝ)*s-k < 1/2 := hkε.trans_le (min_le_right ..)
    have hd₂ : (m : ℝ)*s-k < 1/(4*s) := hkε.trans_le (min_le_left ..)
    have hd₃ : ((m : ℝ)*s-k)*(4*s) < 1 := (lt_div_iff₀ (by positivity : 0 < 4*s)).mp hd₂
    have hm₁ : 2*(N : ℝ)+6 < m := hM₁.trans_le hm'
    have hh : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((m : ℝ)*s-k), mul_nonneg hh (show 0 ≤ 1-4*s*((m : ℝ)*s-k) by linarith)]

theorem integer_of_square {s : ℝ} {β : ℕ} (hs : s^2 = β) (hi : ¬ Irrational s) :
    ∃ z : ℤ, s = (z : ℝ) := by
  obtain ⟨q,hq⟩ : ∃ q : ℚ, (q : ℝ) = s := by
    exact not_not.mp hi
  have hq2 : q^2 = (β : ℚ) := by
    have hh : (q : ℝ)^2 = (β : ℝ) := by rw [hq, hs]
    exact_mod_cast hh
  have hden : q.den = 1 := by
    have hh := congrArg Rat.den hq2
    rw [Rat.den_pow, Rat.den_natCast] at hh
    exact (Nat.pow_eq_one.mp hh).resolve_right (by decide)
  have hnum := (Rat.den_eq_one_iff q).mp hden
  refine ⟨q.num,?_⟩
  rw [← hq]
  exact_mod_cast hnum.symm

end DML.Eigen
