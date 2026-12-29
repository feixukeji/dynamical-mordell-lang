module

public import BoundaryContact
public import CriticalProjection

/-! A lower bound for the order of the point ideal on a branch
from one linear section and the pullback of the point ideal. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat nonZeroDivisors

theorem dvr_cost_min {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I J : Ideal R) {a : R} (ha : a ≠ 0) (hai : a ∈ I) {d : ℕ}
    (h : I^d ≤ J ⊔ Ideal.span {a}) :
    min (Module.length R (R ⧸ J)) (Module.length R (R ⧸ Ideal.span {a})) ≤
      d * Module.length R (R ⧸ I) := by
  have hne : I ≠ ⊥ := fun hb => ha (show a ∈ (⊥ : Ideal R) from hb ▸ hai)
  obtain ⟨b,hb⟩ := Submodule.IsPrincipal.principal I
  have hbn : b ≠ 0 := fun e => hne (hb.trans (by rw [e]; simp))
  have he : Module.length R (R ⧸ I^d) = d * Module.length R (R ⧸ I) := by
    rw [hb]
    exact principal_power_length (mem_nonZeroDivisors_iff_ne_zero.mpr hbn) d
  rw [← he,Module.length_quotient,Module.length_quotient,Module.length_quotient]
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  rcases le_total (e J) (e (Ideal.span {a})) with he|he
  · rw [sup_eq_right.mpr (e.le_iff_le.mp he)] at h
    exact le_trans (min_le_right ..) (Order.coheight_anti h)
  · rw [sup_eq_left.mpr (e.le_iff_le.mp he)] at h
    exact le_trans (min_le_left ..) (Order.coheight_anti h)

open DML.Extension
variable {X Y Z : Scheme.{0}}

theorem fibre_length_comp (g : Y ⟶ Z) (u : X ⟶ Y) [Flat u] (z : X) :
    localLength (u ≫ g) z = localLength g (u z) * localLength u z := by
  change Module.length (X.Os z) (X.Os z ⧸ fibreIdeal (u ≫ g) z) = _
  rw [fibre_comp]
  exact (show (u.mapOs z).Flat from Flat.stalkMap u z).length_map _

theorem branch_order_min (ν : Y ⟶ X) (f : X ⟶ X) (z : Y)
    [IsDomain (Y.Os z)] [IsDiscreteValuationRing (Y.Os z)] {s : X.Raw}
    (hn : ν.rawMap s z ≠ 0) (hu : ¬ IsUnit (s (ν z))) {d : ℕ}
    (h : maximalIdeal (X.Os (ν z)) ^ d ≤ fibreIdeal f (ν z) ⊔ Ideal.span {s (ν z)}) :
    min (localLength (ν ≫ f) z) (vanishing (ν.rawMap s) z) ≤ d * localLength ν z := by
  apply dvr_cost_min (fibreIdeal ν z) (fibreIdeal (ν ≫ f) z) hn
  · exact Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr hu)
  rw [fibre_comp]
  have hh := Ideal.map_mono (f := ν.mapOs z) h
  rw [Ideal.map_pow,Ideal.map_sup,Ideal.map_span,Set.image_singleton] at hh
  exact hh

end DML.Ramification
