module
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace DML.Eigen
open Filter Set
open scoped Topology

theorem exists_coprime_weights {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hab : (a,b) ∈ U) :
    ∃ c : ℝ, 0 < c ∧ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧
      (c * m, c * n) ∈ U := by
  let V : Set ℝ := {x | (x*b,b) ∈ U ∧ 0 < x}
  have hV : IsOpen V :=
    (hU.preimage (continuous_id.mul continuous_const |>.prodMk continuous_const)).inter isOpen_Ioi
  have hab' : (a / b) ∈ V := ⟨by simpa [div_mul_cancel₀ a hb.ne'] using hab, div_pos ha hb⟩
  obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hV ⟨_, hab'⟩
  have hr' : 0 < r := Rat.cast_pos.mp hr.2
  have hn : 0 < r.den := r.den_pos
  have hm : 0 < r.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hr'))
  have hm' : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hr').le)
    simpa only [Int.cast_natCast] using hh
  refine ⟨b / r.den, div_pos hb (by exact_mod_cast hn), r.num.natAbs, r.den,
    hm, hn, r.reduced, ?_⟩
  have he : (b / (r.den : ℝ) * (r.num.natAbs : ℝ), b / (r.den : ℝ) * (r.den : ℝ)) =
      ((r : ℝ)*b,b) := by
    rw [hm', Rat.cast_def]
    have hn' : (r.den : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    ext <;> dsimp <;> field_simp
  rw [he]
  exact hr.1

theorem normalized_weights_tendsto {a b : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n) :
    Tendsto (fun i : ℕ =>
      ((a * ((m : ℝ) * (i+1)) + b) * (a * (i+1))⁻¹,
       (a * ((n : ℝ) * (i+1))) * (a * (i+1))⁻¹)) atTop (𝓝 ((m : ℝ), (n : ℝ))) := by
  have he (i : ℕ) :
      ((a * ((m : ℝ) * (i+1)) + b) * (a * (i+1))⁻¹,
       (a * ((n : ℝ) * (i+1))) * (a * (i+1))⁻¹) =
      ((m : ℝ) + (b/a) / ((i : ℝ)+1), (n : ℝ)) := by
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    ext <;> dsimp <;> field_simp
  have ht : Tendsto (fun i : ℕ => (b/a) / ((i : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (b/a)).comp (tendsto_add_atTop_nat 1)
  have ht' := (tendsto_const_nhds (x := (m : ℝ))).add ht
  rw [add_zero] at ht'
  exact (ht'.prodMk_nhds tendsto_const_nhds).congr' (Filter.Eventually.of_forall fun i => (he i).symm)

end DML.Eigen
