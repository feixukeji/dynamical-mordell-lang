module

public import AlgebraicMultiplicity
import all OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
public import OAI.NumberTheory.Vojta.Geometry.Scheme.IntegralSaturation

/-! Quadratic growth of sections on a proper integral surface. The fixed
OAI revision exposes the box estimate to proofs through import all. -/
public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X]

theorem quadratic_sections (π : X ⟶ Sp K) [IsProper π] (h : topologicalKrullDim X = 2)
    (L : X.Line) :
    ∃ C : ℕ, ∀ n : ℕ, hd π (L^n) ≤ ((C * (n+2)^2 : ℕ) : ℤ) := by
  let := π.spFn.toAlgebra
  obtain ⟨W,hW,hw⟩ := Volume.box π L 0
  have he : Volume.dim X = 2 := by exact_mod_cast (Volume.coe_dim π).trans h
  obtain ⟨C,hC⟩ := Volume.growth hW (Volume.trdeg π).le
  rw [he] at hC
  refine ⟨C,fun n => ?_⟩
  have := Module.Finite.iff_fg.mpr (hW.pow (n+1))
  have hle : Volume.sections π (L^n) ≤ W^(n+1) := fun a ha => by
    simpa using hw n a ha 0 (Nat.zero_le _)
  rw [hd_sections]
  exact Int.ofNat_le.mpr ((Submodule.finrank_mono hle).trans (hC (n+1)))

theorem top_rate (a : ℕ → ℤ) (r d m C : ℕ) (hd : 1 < d) (ha : 0 < a 0)
    (step : ∀ n, (r:ℤ) * a n ≤ a (m+d*n))
    (bound : ∀ n, a n ≤ ((C * (n+2)^2 : ℕ) : ℤ)) : r ≤ d^2 := by
  have aux (k : ℕ) : ∃ n : ℕ, n+m+2 ≤ d^k * (m+2) ∧ (r:ℤ)^k ≤ a n := by
    induction k with
    | zero => exact ⟨0, by simp, by rw [pow_zero]; omega⟩
    | succ k ih =>
      obtain ⟨n,hn,hk⟩ := ih
      refine ⟨m+d*n,?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact le_trans (by nlinarith [Nat.mul_le_mul_right m hd]) (Nat.mul_le_mul_left d hn)
      · rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg _)).trans (step _)
  by_contra! h
  have hd' : (0:ℝ) < (d:ℝ)^2 := by positivity
  have hr : (1:ℝ) < (r:ℝ) / (d:ℝ)^2 := (one_lt_div hd').mpr (by exact_mod_cast h)
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop ((C:ℝ) * ((m:ℝ)+2)^2))).exists
  obtain ⟨n,hn,he⟩ := aux k
  have he' : r^k ≤ C * (n+2)^2 := by exact_mod_cast he.trans (bound n)
  have hv : r^k ≤ C * (m+2)^2 * (d^2)^k := by
    have ht : n+2 ≤ d^k * (m+2) := by omega
    refine he'.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans ?_)
    rw [mul_pow,← pow_mul,← pow_mul (d) 2,Nat.mul_comm k 2]
    exact le_of_eq (by ring)
  rw [div_pow,lt_div_iff₀ (pow_pos hd' k)] at hk
  exact hk.not_ge (by exact_mod_cast hv)

end DML.Ramification
