module

public import FiniteExceptional
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Nilpotence on a two-dimensional cotangent space is detected at the second iterate. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing Function

variable {R : Type} [CommRing R] [IsLocalRing R]
variable (φ : R →+* R) (hres : ∀ x : R, φ x - x ∈ maximalIdeal R)
include hres

theorem maps_max (x : R) (hx : x ∈ maximalIdeal R) : φ x ∈ maximalIdeal R := by
  simpa only [sub_add_cancel] using (maximalIdeal R).add_mem (hres x) hx

def tangentZ : (CotangentSpace R) →ₗ[ℤ] (CotangentSpace R) :=
  Ideal.mapCotangent (maximalIdeal R) (maximalIdeal R) φ.toIntAlgHom
    (fun x hx => maps_max φ hres x hx)

theorem tangentZ_apply (x : maximalIdeal R) :
    tangentZ φ hres ((maximalIdeal R).toCotangent x) =
      (maximalIdeal R).toCotangent ⟨φ x, maps_max φ hres x x.2⟩ := rfl

theorem tangentZ_smul (r : R) (v : CotangentSpace R) :
    tangentZ φ hres (r • v) = r • tangentZ φ hres v := by
  obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  rw [← map_smul, tangentZ_apply, tangentZ_apply, ← map_smul]
  apply (maximalIdeal R).toCotangent_eq.mpr
  change φ (r * (x : R)) - r * φ x ∈ (maximalIdeal R)^2
  rw [map_mul, ← sub_mul, pow_two]
  exact Ideal.mul_mem_mul (hres r) (maps_max φ hres x x.2)

def tangent : Module.End (ResidueField R) (CotangentSpace R) where
  toFun := tangentZ φ hres
  map_add' := (tangentZ φ hres).map_add
  map_smul' a v := by
    obtain ⟨r, rfl⟩ := residue_surjective a
    exact tangentZ_smul φ hres r v

theorem tangent_apply (x : maximalIdeal R) :
    tangent φ hres ((maximalIdeal R).toCotangent x) =
      (maximalIdeal R).toCotangent ⟨φ x, maps_max φ hres x x.2⟩ :=
  tangentZ_apply φ hres x

theorem tangent_pow_zero_iff (k : ℕ) (x : maximalIdeal R) :
    ((tangent φ hres)^k) ((maximalIdeal R).toCotangent x) = 0 ↔
      (⇑φ)^[k] (x : R) ∈ (maximalIdeal R)^2 := by
  induction k generalizing x with
  | zero => simpa using (maximalIdeal R).toCotangent_eq_zero x
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, tangent_apply, ih,
      Function.iterate_succ_apply]

include hres in
theorem iterate_mem_square_two [IsNoetherianRing R]
    (h₂ : embeddingDim R = 2) {k : ℕ}
    (hk : ∀ x ∈ maximalIdeal R, (⇑φ)^[k] x ∈ (maximalIdeal R)^2) :
    ∀ x ∈ maximalIdeal R, (⇑φ)^[2] x ∈ (maximalIdeal R)^2 := by
  have hz : (tangent φ hres)^k = 0 := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    exact (tangent_pow_zero_iff φ hres k x).mpr (hk x x.2)
  have hle := Module.End.ker_pow_le_ker_pow_finrank (tangent φ hres) k
  change Module.finrank (ResidueField R) (CotangentSpace R) = 2 at h₂
  rw [h₂] at hle
  intro x hx
  apply (tangent_pow_zero_iff φ hres 2 ⟨x, hx⟩).mp
  have hh : (maximalIdeal R).toCotangent ⟨x, hx⟩ ∈
      LinearMap.ker ((tangent φ hres)^k) := by rw [hz]; simp
  exact hle hh

end DML.Ramification
