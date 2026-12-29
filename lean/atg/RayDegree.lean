import NonlinearLayer
import RayPairOrder
import BranchContacts

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem ray_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {x : space K} (hx : Order.height x = 1) (c : CurveModel (base K) x)
    (hdeg : 1 < degree (c.map.lineMap (hyperplane K))) (z : c.C)
    {p : space K} {t : (space K).Raw} (ht : RayAt p t) :
    c.map.rawMap t z ≠ 0 ∧ contactOrder c.map z t ≤
      (degree (c.map.lineMap (hyperplane K))).toNat := by
  classical
  have := (c.smooth).smooth
  have := IsProjective.isProper (c.map ≫ base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.map ≫ base K)
  have hdim := dim_curve c.smooth
  have hr := ht.1.pull c.map
  obtain ⟨l,hl,he⟩ := ht.2
  have hu : IsUnit (c.map.rawMap t (genericPoint c.C)) := by
    apply (c.map.isUnit_rawMap _ _).mpr
    rw [c.generic]
    exact Classical.byContradiction fun hn => not_ray_of_degree hx c hdeg l ((he _).mp hn)
  have hn : c.map.rawMap t ≠ 0 := fun hh => hu.ne_zero (congrFun hh _)
  have hnz := (reg_ne_zero_iff hr z).mp hn
  have hf := finiteZeros (c.map ≫ base K) hdim.le hr hn
  have heq := degree_eq_zeros (c.map ≫ base K) hdim hr hn
  have hle : contactOrder c.map z t ≤ zeros (c.map.rawMap t) := by
    change (vanishing (c.map.rawMap t) z).toNat ≤ ∑ᶠ w, (vanishing (c.map.rawMap t) w).toNat
    apply single_le_finsum z
    · apply hf.finite.subset
      intro w hw
      change (vanishing (c.map.rawMap t) w).toNat ≠ 0 at hw
      change vanishing (c.map.rawMap t) w ≠ 0
      intro hh
      apply hw
      rw [hh]
      rfl
    · intro w
      exact Nat.zero_le _
  have heq' : degree (c.map.lineMap (hyperplane K)) = (zeros (c.map.rawMap t) : ℤ) := heq
  rw [heq', Int.toNat_natCast]
  exact ⟨hnz,hle⟩

end DML.ProjectivePlane
