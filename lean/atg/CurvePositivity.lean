module

public import OrderedCurveBound
public import Marked

/-! A positive degree on an integral projective curve gives an
effective multiple, without normalizing the curve. Pullback by a
dominant map therefore preserves the ordering of degrees. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (dx : topologicalKrullDim X = 1)
include π dx

theorem degree_div (A B : X.Line) : degree (A / B) = degree A - degree B := by
  have h := degree_mul π dx (A/B) B
  rw [div_mul_cancel] at h
  omega

theorem degree_prod {ι : Type} [Fintype ι] (L : ι → X.Line) :
    degree (∏ i, L i) = ∑ i, degree (L i) := by
  classical
  suffices ∀ s : Finset ι, degree (∏ i ∈ s, L i) = ∑ i ∈ s, degree (L i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h := degree_mul π dx 1 1
    simp only [one_mul] at h
    rw [Finset.prod_empty,Finset.sum_empty]
    omega
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,degree_mul π dx,ih]

theorem qeff_positive {L : X.Line} (hl : 0 < degree L) : QEff L := by
  obtain ⟨c,hc⟩ := Marked.large_effective π dx
  let n := c.natAbs + 1
  refine ⟨n,Nat.succ_pos _,hc _ ?_⟩
  rw [Numeric.power_degree π dx]
  exact (show c < (n:ℤ) from by unfold n; omega).trans_le
    (le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega))

theorem nonneg_qeff {L : X.Line} (he : QEff L) : 0 ≤ degree L := by
  obtain ⟨m,hm,s,hs,x,hx⟩ := he
  have h := degree_eq_zeros π dx hs (fun e => hx.ne_zero (congrFun e x))
  rw [Numeric.power_degree π dx] at h
  exact nonneg_of_mul_nonneg_right ((Int.natCast_nonneg _).trans h.ge)
    (by exact_mod_cast hm : (0:ℤ) < m)

theorem pull_nonneg (q : Y ⟶ Sp K) [IsProjective q] (dy : topologicalKrullDim Y = 1)
    (u : Y ⟶ X) [IsDominant u] {L : X.Line} (hl : 0 ≤ degree L) :
    0 ≤ degree (u.lineMap L) := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  let n := (degree (u.lineMap A)).natAbs + 1
  have he : QEff (L^n * A) := qeff_positive π dx (by
    rw [degree_mul π dx,Numeric.power_degree π dx]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Int.natCast_nonneg _) hl) (degree_pos π dx ha))
  have h := nonneg_qeff q dy (he.pull u)
  rw [map_mul,map_pow,degree_mul q dy,Numeric.power_degree q dy] at h
  by_contra! hn
  have : (n:ℤ) * degree (u.lineMap L) ≤ (n:ℤ) * (-1) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  unfold n at *
  omega

theorem pull_degree_le (q : Y ⟶ Sp K) [IsProjective q] (dy : topologicalKrullDim Y = 1)
    (u : Y ⟶ X) [IsDominant u] {L M : X.Line} (hl : degree L ≤ degree M) :
    degree (u.lineMap L) ≤ degree (u.lineMap M) := by
  have h := pull_nonneg π dx q dy u (L := M/L) (by rw [degree_div π dx]; omega)
  rwa [map_div,degree_div q dy,sub_nonneg] at h

end DML.Ramification
