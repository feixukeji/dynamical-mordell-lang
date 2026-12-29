module
public import SingleFibreLength
public import BoxLength

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat nonZeroDivisors

theorem pull_vanishing {X Y : Scheme.{0}} (u : X ⟶ Y) [Flat u] (s : Y.Raw) (z : X) :
    vanishing (u.rawMap s) z = vanishing s (u z) * localLength u z := by
  change Module.length (X.Os z) ((X.Os z) ⧸ Ideal.span {(u.rawMap s) z}) = _
  rw [Scheme.Hom.rawMap_apply]
  have he : Ideal.span {(u.mapOs z) (s (u z))} =
      (Ideal.span {s (u z)}).map (u.mapOs z) := by rw [Ideal.map_span]; simp
  rw [he]
  exact (show (u.mapOs z).Flat from Flat.stalkMap u z).length_map _

theorem power_vanishing {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (s : X.Raw) (z : X) (hs : s z ≠ 0) (d : ℕ) :
    vanishing (s^d) z = (d : ℕ∞) * vanishing s z := by
  change Module.length (X.Os z) ((X.Os z) ⧸ Ideal.span {(s z)^d}) = _
  rw [← Ideal.span_singleton_pow]
  exact principal_power_length (mem_nonZeroDivisors_iff_ne_zero.mpr hs) d

theorem unit_vanishing {X : Scheme.{0}} (s t : X.Raw) (z : X) (hu : IsUnit (t z)) :
    vanishing (t*s) z = vanishing s z := by
  change Module.length (X.Os z) ((X.Os z) ⧸ Ideal.span {t z * s z}) = _
  have he : Ideal.span {t z * s z} = Ideal.span {s z} := by
    rw [← Ideal.span_singleton_mul_span_singleton]
    simp [Ideal.span_singleton_eq_top.mpr hu]
  rw [he]
  rfl

end DML.Ramification
