module

public import PrimeFibre
public import ExceptionalChange

/-! Maximal-ideal power containment is reflected by geometric field extension. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open DML.Ramification OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K F : Type} [Field K] [Field F] [IsAlgClosed K]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] (q : Y ⟶ Sp F)
    (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)

include sq in
theorem closed_fibre_closure (z : Y) (hz : IsClosed {j z}) :
    closure {z} = (⇑j) ⁻¹' closure {j z} := by
  rw [hz.closure_eq]
  have hc := (fiber_finite_closed π q j e sq (j z) hz).2 z rfl
  rw [hc.closure_eq]
  apply Set.Subset.antisymm
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    rfl
  · intro y hy
    have hy' : y ∈ (⇑j) ⁻¹' {j z} := hy
    have hz' : z ∈ (⇑j) ⁻¹' {j z} := rfl
    rw [fiber_eq_singleton π q j e sq _ hz] at hy' hz'
    exact (Set.mem_singleton_iff.mp hy').trans (Set.mem_singleton_iff.mp hz').symm

variable [CharZero K] [IsAlgClosed F] (f : X ⟶ X) (g : Y ⟶ Y) (he : g ≫ j = j ≫ f)

include sq he in
theorem fibreIdeal_transport (z : Y) (hz : IsClosed {j (g z)}) :
    fibreIdeal g z = (fibreIdeal f (j z)).map (j.mapOs z) := by
  have hc := closed_fibre_closure π q j e sq (g z) hz
  have hm := prime_ideal_change π q j e sq (g z) hc
  change fibreIdeal j (g z) = maximalIdeal (Y.Os (g z)) at hm
  rw [← fibre_comp]
  rw [← he, fibre_comp, hm]
  rfl

include sq he in
theorem fibreIdeal_pow_iff_of_closed (z : Y) (hz : IsClosed {j z})
    (hgz : IsClosed {j (g z)}) (n : ℕ) :
    fibreIdeal g z ≤ maximalIdeal (Y.Os z)^n ↔
      fibreIdeal f (j z) ≤ maximalIdeal (X.Os (j z))^n := by
  have h := fibreIdeal_transport π q j e sq f g he z hgz
  have hm := prime_ideal_change π q j e sq z (closed_fibre_closure π q j e sq z hz)
  have := flat_projection_map π q j e sq
  let _ := (j.mapOs z).toAlgebra
  have : Module.Flat (X.Os (j z)) (Y.Os z) := Flat.stalkMap j z
  have : IsLocalHom (algebraMap (X.Os (j z)) (Y.Os z)) :=
    inferInstanceAs (IsLocalHom (j.mapOs z))
  have : Module.FaithfullyFlat (X.Os (j z)) (Y.Os z) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  constructor
  · intro hh
    have hh' : (fibreIdeal f (j z)).map (j.mapOs z) ≤
        (maximalIdeal (X.Os (j z))^n).map (j.mapOs z) := by
      rw [Ideal.map_pow, hm]
      exact h ▸ hh
    exact (Ideal.map_le_iff_le_comap.mp hh').trans
      (Ideal.comap_map_eq_self_of_faithfullyFlat (B := Y.Os z) _).le
  · intro hh
    rw [h]
    exact (Ideal.map_mono hh).trans (by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' (map_maximalIdeal_le (j.mapOs z)) _)

include sq he in
theorem fibreIdeal_pow_iff [IsFinite f] (z : Y) (hz : IsClosed {j z}) (n : ℕ) :
    fibreIdeal g z ≤ maximalIdeal (Y.Os z)^n ↔
      fibreIdeal f (j z) ≤ maximalIdeal (X.Os (j z))^n := by
  have hgz : IsClosed {j (g z)} := by
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
    simpa using f.isClosedMap _ hz
  exact fibreIdeal_pow_iff_of_closed π q j e sq f g he z hz hgz n

end DML.Extension
