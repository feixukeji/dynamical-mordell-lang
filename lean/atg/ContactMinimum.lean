import MovingIndex
import ResidueCycle

/-! The multiplicity at a plane branch is the smaller of
the orders of two parameters. A unique boundary place accounts
for the whole degree of the image of the hyperplane bundle. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing IsDiscreteValuationRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Extension
open scoped ENat
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {x : X}

omit [IsAlgClosed K] [CharZero K] in
theorem CurveModel.contact_minimum (c : CurveModel π x) (z : c.C) (hz : IsClosed {z})
    {s t : X.Raw} (hs : c.map.rawMap s z ≠ 0) (ht : c.map.rawMap t z ≠ 0)
    (hm : maximalIdeal (X.Os (c.map z)) = Ideal.span {s (c.map z)} ⊔ Ideal.span {t (c.map z)}) :
    (localLength c.map z).toNat = min (contactOrder c.map z s) (contactOrder c.map z t) := by
  have := c.smooth.smooth
  have := (c.map ≫ π).isDomain_os z
  have := branch_dvr c.smooth z hz
  have hI : fibreIdeal c.map z =
      Ideal.span {c.map.rawMap s z} ⊔ Ideal.span {c.map.rawMap t z} := by
    rw [fibreIdeal,hm,Ideal.map_sup,Ideal.map_span,Ideal.map_span,image_singleton,image_singleton]
    rfl
  have heq (r : X.Raw) (hr : fibreIdeal c.map z = Ideal.span {c.map.rawMap r z}) :
      (localLength c.map z).toNat = contactOrder c.map z r :=
    congrArg (fun J : Ideal (c.C.Os z) =>
      (Module.length (c.C.Os z) ((c.C.Os z) ⧸ J)).toNat) hr
  rcases ValuationRing.dvd_total (c.map.rawMap s z) (c.map.rawMap t z) with h|h
  · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr h)] at hI
    have hv := addVal_le_iff_dvd.mpr h
    simp only [Scheme.Hom.rawMap_apply] at hv
    rw [order_value _ _ s hs,order_value _ _ t ht] at hv
    rw [heq s hI,min_eq_left (by exact_mod_cast hv)]
  rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr h)] at hI
  have hv := addVal_le_iff_dvd.mpr h
  simp only [Scheme.Hom.rawMap_apply] at hv
  rw [order_value _ _ t ht,order_value _ _ s hs] at hv
  rw [heq t hI,min_eq_right (by exact_mod_cast hv)]

omit [CharZero K] in
theorem CurveModel.contact_single (c : CurveModel π x) (z : c.C)
    {s : X.Raw} {H : X.Line} (hs : H.Reg s) (hn : c.map.rawMap s z ≠ 0)
    {D : Set X} (he : ∀ p, ¬ IsUnit (s p) ↔ p ∈ D) (h : (⇑c.map) ⁻¹' D = {z}) :
    contactOrder c.map z s = (degree (c.map.lineMap H)).toNat := by
  have hv := degree_eq_zeros (c.map ≫ π) (dim_curve c.smooth) (hs.pull c.map)
    (fun hh => hn (congrFun hh z))
  have hzero (w : c.C) (hw : w ≠ z) : (vanishing (c.map.rawMap s) w).toNat = 0 := by
    have hu : IsUnit (s (c.map w)) := not_not.mp fun hh => hw (h.le ((he _).mp hh))
    rw [(vanishing_eq_zero w).mpr ((c.map.isUnit_rawMap _ w).mpr hu)]
    rfl
  change degree (c.map.lineMap H) = ((∑ᶠ w, (vanishing (c.map.rawMap s) w).toNat) : ℕ) at hv
  rw [finsum_eq_single _ z hzero] at hv
  rw [hv,Int.toNat_natCast]
  rfl

end DML.Ramification
