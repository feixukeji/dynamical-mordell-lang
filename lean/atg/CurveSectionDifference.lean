module

public import ChainExclusion

/-! Uniform large-degree dimension formula on an integral projective
curve. The fixed constant will cancel when comparing a function
space with a space of differentials. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    (π : C ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim C = 1)
include π dim

theorem increase_effective {A : C.Line} (ha : Eff A) (L : C.Line) :
    hd π (A*L) ≤ hd π L + degree A := by
  obtain ⟨s,hs,x,hx⟩ := ha
  have hn : s ≠ 0 := fun e => hx.ne_zero (congrFun e x)
  obtain ⟨Z,j,_,cut⟩ := exists_cut_of_ne hs hn
  have h := (cut.restriction π (A*L)).2.1
  rw [cut.hd_eq_zeros π dim.le,mul_div_cancel_left,← degree_eq_zeros π dim hs hn] at h
  omega

theorem section_difference :
    ∃ b c : ℤ, ∀ L : C.Line, b < degree L → hd π L = degree L + c := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨c,hc⟩ := stable_difference (fun n => hd π (A^n) - n * degree A) (by
    filter_upwards [degree_step π dim ha 1] with n hn
    simp only [one_mul] at hn
    rw [Nat.cast_succ,add_mul,one_mul]
    omega)
  obtain ⟨m,hm⟩ := hc.exists
  obtain ⟨b,hb⟩ := Marked.large_effective π dim
  refine ⟨b + degree (A^m),c,fun L hL => le_antisymm ?_ ?_⟩
  · have h : Eff (L / A^m) := hb _ (by rw [degree_div π dim]; omega)
    have e := increase_effective π dim h (A^m)
    rw [div_mul_cancel,degree_div π dim,Numeric.power_degree π dim] at e
    omega
  · have ht : Tendsto (fun n : ℕ => (n : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨n,en,he⟩ := (hc.and (ht.eventually (eventually_degree π dim ha 1 L))).exists
    rw [zpow_natCast,mul_one] at he
    have e := increase_effective π dim (ha.globallyGenerated.eff.pow n) L
    rw [Numeric.power_degree π dim] at e
    omega

end DML.Ramification
