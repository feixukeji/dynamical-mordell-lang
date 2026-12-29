module

public import DvrBound

/-! Lemma jac of §7. At a contracted prime, the order of a
pulled-back equation is bounded by its multiplicity at the image
times one plus the order of the Jacobian. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing IsDiscreteValuationRing
open OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {K : Type} [Field K] [CharZero K] {π : X ⟶ Sp K} {q : Y ⟶ Sp K}
    (h : SmoothN π 2) (w : SmoothN q 2) (u : Y ⟶ X) [IsDominant u]
    (hu : u ≫ π = q)

theorem jacobian_multiplicity (y : Y) (hy : Order.height y = 1) (hc : IsClosed {u y})
    (m : ℕ) (G : X.Os (u y)) (hm : G ∉ maximalIdeal (X.Os (u y)) ^ (m+1)) :
    letI := dvr_prime w y hy
    ∃ t : ℕ, addVal (Y.Os y) (h.jacobian w hu y) = t ∧ 1 ≤ t ∧
      addVal (Y.Os y) (u.mapOs y G) ≤ ↑(m * (t+1)) ∧ m * (t+1) ≤ 2*m*t ∧
      u.mapOs y G ∣ h.jacobian w hu y ^ (2*m) := by
  let := dvr_prime w y hy
  have hn : ¬ IsClosed {y} := fun he =>
    one_ne_zero (hy.symm.trans (height_zero_of_closed he))
  refine order_comparison _ (jacobian_ne_zero h w u hu y)
    (nonunit_of_contract h w u hu y hn hc) m _ ?_
  intro t ht hb
  obtain ⟨z,hz,gen⟩ := closed_chart h (u y) hc
  apply hm
  exact pullback_order z gen (nat_unit π (u y)) _ (diff_rule h _ z) _
    (h.volume_chart hz) (euler_volume h _ z) (u.mapOs y) _
    (jacobian_ne_zero h w u hu y) t ht _ (diff_rule w y (u.mapOs y ∘ z))
    (diff_chain h w u hu y z) m G hb

end DML.Ramification
