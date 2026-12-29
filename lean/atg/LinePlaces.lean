module
public import MarkedModel
public import LineIncidence

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification

theorem line_places_nonempty {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {x : space K} (hx : Order.height x = 1)
    (c : DML.Ramification.CurveModel (base K) x) (l : Line K) :
    ((⇑c.map) ⁻¹' l.carrier).Nonempty := by
  classical
  obtain ⟨s,hs,he⟩ := l.equation
  by_contra hn
  have hu (z : c.C) : IsUnit (c.map.rawMap s z) := by
    apply (c.map.isUnit_rawMap s z).mpr
    by_contra hz
    exact hn ⟨z,(he _).mp hz⟩
  have hnz : c.map.rawMap s ≠ 0 := fun h =>
    (hu (genericPoint c.C)).ne_zero (congrFun h _)
  have hz : zeros (c.map.rawMap s) = 0 := by
    change (∑ᶠ z : c.C, (vanishing (c.map.rawMap s) z).toNat) = 0
    apply finsum_eq_zero_of_forall_eq_zero
    intro z
    rw [(vanishing_eq_zero z).mpr (hu z)]
    rfl
  have hd := degree_eq_zeros (c.map ≫ base K) (dim_curve c.smooth)
    (hs.pull c.map) hnz
  rw [hz, Nat.cast_zero] at hd
  have hp := (weight_pos x (base K) hx (ample K)).trans_le (c.degree_ge hx (ample K))
  exact (ne_of_gt hp) hd

end DML.ProjectivePlane
