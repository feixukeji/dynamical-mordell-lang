module

public import ProperCut

/-! Exact first differences on the auxiliary hyperplane and on the
curve after a sufficiently large twist. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {k : Type} [Field k] {X C : Scheme.{0}}
    {π : X ⟶ Sp k} [IsProjective π] {j : C ⟶ X} [IsClosedImmersion j]
    {A B : X.Line} {s : X.Raw}

theorem cut_first (hc : Cut j B s) (ha : A.IsVeryAmple π) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, hd π (A^t * B^(n+1)) - hd π (A^t * B^n) =
      hd (j ≫ π) (j.lineMap A ^ t * j.lineMap B ^ (n+1)) := by
  have ht : Tendsto (fun t : ℕ => (t : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (hc.eventually ha (B^(n+1)))] with t h
  rwa [zpow_natCast,show A^t * B^(n+1) / B = A^t * B^n by
    rw [pow_succ,← mul_assoc,mul_div_cancel_right],map_mul,map_pow,map_pow] at h

theorem cut_bound (π : X ⟶ Sp k) [IsProjective π]
    (hc : Cut j B s) (A : X.Line) (t n : ℕ) :
    hd π (A^t * B^(n+1)) - hd π (A^t * B^n) ≤
      hd (j ≫ π) (j.lineMap A ^ t * j.lineMap B ^ (n+1)) := by
  have h := (hc.restriction π (A^t * B^(n+1))).2.1
  rwa [show A^t * B^(n+1) / B = A^t * B^n by
    rw [pow_succ,← mul_assoc,mul_div_cancel_right],map_mul,map_pow,map_pow] at h

theorem curve_curvature [IsAlgClosed k] [AlgebraicGeometry.IsIntegral C]
    (hc : Cut j B s) (ha : A.IsVeryAmple π) (dim : topologicalKrullDim C = 1)
    (hp : 0 < degree (j.lineMap B)) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, hd π (A^t * B^(n+1)) - hd π (A^t * B^n) + 1 ≤
      hd π (A^t * B^(n+2)) - hd π (A^t * B^(n+1)) := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have ht : Tendsto (fun t : ℕ => (t : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := eventually_degree (j ≫ π) dim (ha.pull_immersion j)
    (j.lineMap B ^ (n+1)) (j.lineMap B)
  filter_upwards [cut_first hc ha n,cut_first hc ha (n+1),ht.eventually h] with t h₁ h₂ he
  rw [zpow_natCast,mul_assoc,← pow_succ] at he
  rw [h₁,h₂]
  omega

end DML.Ramification
