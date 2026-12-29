module

public import AttractionChange
public import IdealTransport

@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set IsLocalRing DML.Ramification
open OAI.NumberTheory.Vojta.Geometry

theorem localLength_change {K F : Type} [Field K] [Field F] [CharZero K]
    [IsAlgClosed K] [IsAlgClosed F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] (q : Y ⟶ Sp F) (j : Y ⟶ X)
    (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e) (f : X ⟶ X) [IsFinite f]
    (g : Y ⟶ Y) (he : g ≫ j = j ≫ f) {z : Y} (hz : IsClosed {j z}) :
    localLength g z = localLength f (j z) := by
  have hgz : IsClosed {j (g z)} := by
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
    simpa using f.isClosedMap _ hz
  have hm := prime_ideal_change π q j e sq z (closed_fibre_closure π q j e sq z hz)
  have := flat_projection_map π q j e sq
  let _ := (j.mapOs z).toAlgebra
  have hh := (show (j.mapOs z).Flat from Flat.stalkMap j z).length_map
    (fibreIdeal f (j z))
  have hm1 : Module.length (Y.Os z) ((Y.Os z) ⧸ maximalIdeal (Y.Os z)) = 1 := by
    rw [Module.length_eq_one_iff]
    exact isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out
  rw [hm, hm1, mul_one] at hh
  change Module.length (Y.Os z) ((Y.Os z) ⧸ fibreIdeal g z) =
    Module.length (X.Os (j z)) ((X.Os (j z)) ⧸ fibreIdeal f (j z))
  rw [fibreIdeal_transport π q j e sq f g he z hgz]
  exact hh

end DML.Extension
