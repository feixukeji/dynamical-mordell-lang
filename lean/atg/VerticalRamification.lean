module

public import PencilBase
public import CriticalProjection
public import PrimeRamification
public import DvrBound

/-! At a ramified prime in the plane the transverse ideal is contained
in the square. An étale direction would impose that same containment
on the projection. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d) (c : NormalizedChain (base K) f)
open DML.Extension IsLocalRing
open scoped ENat

private theorem square_of_proper_subideal {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (h : I < maximalIdeal R) :
    I ≤ maximalIdeal R ^ 2 := by
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  rcases le_or_gt (e I) (e (maximalIdeal R ^ 2)) with he|he
  · exact e.le_iff_le.mp he
  have h' := Order.coheight_add_one_le (e.lt_iff_lt.mp he)
  have h₁ := Order.coheight_add_one_le h
  have hm := IsDiscreteValuationRing.coheight_pow_maximalIdeal R 1
  rw [pow_one,Nat.cast_one] at hm
  rw [hm] at h₁
  rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal] at h'
  exfalso
  exact (by decide : ¬ (1+1+1 : ℕ∞) ≤ (↑(2:ℕ) : ℕ∞))
    ((add_le_add_left h₁ 1).trans h')

theorem vertical_ramification [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {z : (punctured hc).toScheme}
    (hz : (punctured hc).ι z ∈ primes f) (het : B.b.EtaleAt (B.map z)) :
    fibreIdeal B.map z ≤ maximalIdeal ((punctured hc).toScheme.Os z)^2 := by
  have := integral K
  let j := (punctured hc).ι
  have := dvr_prime (rank_two (base K) (surface K)) (j z) hz.1
  have hs : fibreIdeal f (j z) ≤ maximalIdeal ((space K).Os (j z))^2 :=
    square_of_proper_subideal (lt_of_le_of_ne (map_maximalIdeal_le _)
      (map_maximalIdeal_ne_of_not_etale (base K) (surface K) f hf _ hz.2))
  have hv : fibreIdeal B.F z ≤ maximalIdeal ((punctured hc).toScheme.Os z)^2 := by
    have e : fibreIdeal j (B.F z) = maximalIdeal ((punctured hc).toScheme.Os (B.F z)) :=
      (j.etaleAt _).map_maximalIdeal
    have hm := Ideal.map_mono (f := j.mapOs z) hs
    rw [← fibre_comp, ← B.restrict,fibre_comp,e,Ideal.map_pow] at hm
    exact hm.trans (pow_le_pow_left' (map_maximalIdeal_le (j.mapOs z)) 2)
  have h : fibreIdeal B.b (B.map z) = maximalIdeal ((source K).Os (B.map z)) :=
    het.map_maximalIdeal
  calc
    fibreIdeal B.map z = fibreIdeal (B.map ≫ B.b) z := by rw [fibre_comp,h]; rfl
    _ = fibreIdeal (B.F ≫ B.map) z := by rw [B.commute]
    _ ≤ fibreIdeal B.F z := by rw [fibre_comp]; exact Ideal.map_mono (map_maximalIdeal_le _)
    _ ≤ _ := hv

end DML.ProjectivePlane
