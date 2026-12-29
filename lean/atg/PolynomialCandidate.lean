import PlaneDML

noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory MvPolynomial Set
open OAI.NumberTheory.Vojta.Geometry

theorem polynomial_candidate {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) (P : Fin 2 → Poly K)
    (v : Fin 2 → K) (H : Poly K) (hb : ¬ Zeros P v {H}) :
    ∃ (c : Candidate K), HasSectionAt c.π c.x ∧
      (∃ (j : c.X ⟶ Sp (Poly K)) (n : ℕ), IsIso j ∧ 0 < n ∧
        j ≫ Sp.map (algebraMap K (Poly K)) = c.π ∧
        c.f ≫ j = j ≫ morphismIterate (Sp.map (aeval P).toRingHom) n) ∧
      ¬ Birat c.f := by
  classical
  let σ : Poly K →ₐ[K] Poly K := aeval P
  let f := Sp.map σ.toRingHom
  let π := Sp.map (algebraMap K (Poly K))
  let u : Poly K →ₐ[K] K := aeval v
  let x : PrimeSpectrum (Poly K) := PrimeSpectrum.comap u.toRingHom ⊥
  let Y := PrimeSpectrum.zeroLocus ({H} : Set (Poly K))
  have dim : topologicalKrullDim (Sp (Poly K)) ≤ 2 := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 2) K)) ≤ 2
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    simp
  have hov : f ≫ π = π := by
    dsimp [f,π]
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext σ.commutes)
  have hx : HasSectionAt π x := by
    refine ⟨⟨Sp.map u.toRingHom,?_⟩,(⊥ : PrimeSpectrum K),?_⟩
    · dsimp [π]
      rw [← Sp.map_comp]
      change Sp.map (u.toRingHom.comp (algebraMap K (Poly K))) = _
      rw [show u.toRingHom.comp (algebraMap K (Poly K)) = RingHom.id K
        from RingHom.ext u.commutes,Sp.map_id]
    · rfl
  have hbad : ¬ Visits (⇑f) x Y := by
    intro hv
    apply hb
    have he (n : ℕ) : (⇑f)^[n] x ∈ Y ↔ eval v ((⇑(aeval P))^[n] H) = 0 := by
      change (∀ p ∈ ({H} : Set (Poly K)), p ∈ ((PrimeSpectrum.comap σ.toRingHom)^[n] x).asIdeal) ↔ _
      simp only [mem_singleton_iff, forall_eq]
      rw [comap_mem]
      rfl
    change PeriodicTail (fun n => (⇑f)^[n] x ∈ Y) at hv
    unfold Zeros
    simpa only [he, mem_singleton_iff, forall_eq] using hv
  have hdom : IsDominant f := by
    by_contra hn
    have : IsNoetherian (Sp (Poly K)) := inferInstance
    exact hbad (nondominant_surface f dim hn x Y (PrimeSpectrum.isClosed_zeroLocus _))
  have := hdom
  have chart : FactorialChart (Sp (Poly K)) π := by
    refine ⟨Poly K,inferInstance,inferInstance,inferInstance,𝟙 _,algebraMap K _,
      inferInstance,inferInstance,?_,Category.id_comp _⟩
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change ringKrullDim (MvPolynomial (Fin 2) K) ≤ 2
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    simp
  have : LocallyOfFiniteType π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsQuasiProjective π := IsQuasiProjective.of_affine π
  obtain ⟨c,hx',j,n,hj,hn,hjπ,hjf⟩ := candidate_of_normal_orbit_over π dim
    (normal_of_factorial π chart) f hov x Y (PrimeSpectrum.isClosed_zeroLocus _) hbad
    (fun Z ρ g => ∃ (j : Z ⟶ Sp (Poly K)) (n : ℕ), IsIso j ∧ 0 < n ∧
      j ≫ π = ρ ∧ g ≫ j = j ≫ morphismIterate f n)
    (fun n hn => ⟨𝟙 _,n,inferInstance,hn,by simp,by simp⟩)
  have := hj
  have hcchart : FactorialChart c.X c.π := by
    refine ⟨Poly K,inferInstance,inferInstance,inferInstance,j,algebraMap K _,
      inferInstance,inferInstance,?_,hjπ⟩
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change ringKrullDim (MvPolynomial (Fin 2) K) ≤ 2
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    simp
  obtain ⟨a,b,he⟩ := hx' hx
  let t : ArithmeticCandidate := ⟨K,fg,c,a,b,he⟩
  exact ⟨c,⟨a,b,he⟩,⟨j,n,hj,hn,hjπ,hjf⟩,fun hbir =>
    t.not_birat_of_factorial hcchart hbir⟩

end DML.Plane
