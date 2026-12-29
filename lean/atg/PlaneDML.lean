import FactorialDML
import PlaneDescent

/-! Birational polynomial morphisms of the affine plane over an
arbitrary characteristic-zero field. The conclusion quantifies over
all scheme points and all Zariski closed targets. -/
noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory MvPolynomial Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]

theorem finite_type (σ : Poly K →ₐ[K] Poly K) :
    LocallyOfFiniteType (Sp.map σ.toRingHom) := by
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (Poly K))
  change (σ.toRingHom.comp (algebraMap K (Poly K))).FiniteType
  rw [show σ.toRingHom.comp (algebraMap K (Poly K)) = algebraMap K (Poly K)
    from RingHom.ext σ.commutes]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem finite_base : FiniteBase := by
  intro K _ _ fg P hp x H
  let σ := aeval (R := K) P
  let u := aeval (R := K) x
  let f := Sp.map σ.toRingHom
  have h : Visits (PrimeSpectrum.comap σ.toRingHom)
      (PrimeSpectrum.comap u.toRingHom ⊥) (PrimeSpectrum.zeroLocus H) := by
    by_cases hd : IsDominant f
    · have := finite_type σ
      have hb : Birat f := (birat_iff_coordinates σ).mpr hp
      exact birational_plane_dml fg σ hb u _ (PrimeSpectrum.isClosed_zeroLocus H)
    · have dim : topologicalKrullDim (Sp (Poly K)) ≤ 2 := by
        change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 2) K)) ≤ 2
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
        simp
      exact nondominant_surface f dim hd (PrimeSpectrum.comap u.toRingHom ⊥)
        _ (PrimeSpectrum.isClosed_zeroLocus H)
  have eq (n : ℕ) : (PrimeSpectrum.comap σ.toRingHom)^[n]
      (PrimeSpectrum.comap u.toRingHom ⊥) ∈ PrimeSpectrum.zeroLocus H ↔
      ∀ p ∈ H, eval x ((⇑σ)^[n] p) = 0 := by
    change (∀ p ∈ H, p ∈ ((PrimeSpectrum.comap σ.toRingHom)^[n]
      (PrimeSpectrum.comap u.toRingHom ⊥)).asIdeal) ↔ _
    refine forall_congr' fun a => forall_congr' fun _ => ?_
    rw [comap_mem]
    change u _ = 0 ↔ _
    rw [show u = aeval (R := K) x from rfl,aeval_eq_eval]
  unfold Visits at h
  simp only [eq] at h
  exact h

variable [CharZero K]

theorem of_coordinates (σ : Poly K →ₐ[K] Poly K) (hp : CoordinateInverse σ) :
    SchemeDML (Sp.map σ.toRingHom) := by
  rw [aeval_unique σ] at hp ⊢
  exact all_points finite_base _ hp

theorem birational (σ : Poly K →ₐ[K] Poly K) (hb : Birat (Sp.map σ.toRingHom)) :
    SchemeDML (Sp.map σ.toRingHom) := by
  have := hb.isDominant
  have := finite_type σ
  exact of_coordinates σ ((birat_iff_coordinates σ).mp hb)

/-- The intrinsic endomorphism statement with no coordinate witnesses. -/
theorem endomorphism (f : Sp (Poly K) ⟶ Sp (Poly K))
    (he : f ≫ Sp.map (algebraMap K (Poly K)) = Sp.map (algebraMap K (Poly K)))
    (hb : Birat f) : SchemeDML f := by
  have eq : (Sp.pre f).comp (algebraMap K (Poly K)) = algebraMap K (Poly K) := by
    have h : Sp.map ((Sp.pre f).comp (algebraMap K (Poly K))) =
        Sp.map (algebraMap K (Poly K)) := by rw [Sp.map_comp,Sp.map_pre,he]
    simpa only [Sp.pre_map] using congrArg Sp.pre h
  let σ : Poly K →ₐ[K] Poly K := ⟨Sp.pre f,DFunLike.congr_fun eq⟩
  rw [← Sp.map_pre f] at hb ⊢
  exact birational σ hb

/-- The target and the point may be chosen after extending scalars. -/
theorem over_extension {L : Type} [Field L] (φ : K →+* L) (P : Fin 2 → Poly K)
    (hb : Birat (Sp.map (aeval (R := K) P).toRingHom)) :
    SchemeDML (Sp.map (aeval (R := L) (fun i => MvPolynomial.map φ (P i))).toRingHom) := by
  have := hb.isDominant
  have := finite_type (aeval (R := K) P)
  have : CharZero L := charZero_of_injective_ringHom φ.injective
  exact of_coordinates _ (inverse_map φ P ((birat_iff_coordinates _).mp hb))

end DML.Plane
