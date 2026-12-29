import AffineLayerPrime
import LocalObstruction

noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory MvPolynomial Set Function
open OAI.NumberTheory.Vojta.Geometry

theorem layer_visits {K : Type} [Field K] [CharZero K]
    (c : Candidate K) (hc : HasSectionAt c.π c.x)
    (j : c.X ⟶ Sp (Poly K)) [IsIso j]
    (hj : j ≫ Sp.map (algebraMap K (Poly K)) = c.π)
    (σ : Poly K →ₐ[K] Poly K) (n : ℕ)
    (he : c.f ≫ j = j ≫ morphismIterate (Sp.map σ.toRingHom) n)
    (A : ℕ → Poly K)
    (h : ∀ i, (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {A i} = (c.chain.layer i).carrier) :
    ∃ v : Fin 2 → K, ∀ i k : ℕ, (⇑c.f)^[k] c.x ∈ (c.chain.layer i).carrier ↔
      MvPolynomial.eval v ((⇑σ)^[n*k] (A i)) = 0 := by
  classical
  obtain ⟨u,z,hz⟩ := hc
  let w := u.val ≫ j
  have hw : w ≫ Sp.map (algebraMap K (Poly K)) = 𝟙 _ := by
    change (u.val ≫ j) ≫ _ = _
    rw [Category.assoc]
    erw [hj]
    exact u.property
  let v : Fin 2 → K := fun i => Sp.pre w (X i)
  have hv : Sp.pre w = (aeval v : Poly K →ₐ[K] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hh : (Sp.pre w).comp (algebraMap K (Poly K)) = RingHom.id K := by
        have hh : Sp.map ((Sp.pre w).comp (algebraMap K (Poly K))) = Sp.map (RingHom.id K) := by
          rw [Sp.map_comp, Sp.map_pre, hw, Sp.map_id]
        simpa only [Sp.pre_map] using congrArg Sp.pre hh
      simpa using DFunLike.congr_fun hh r
    · intro i
      simp [v]
  have hx' : j c.x = PrimeSpectrum.comap (aeval v : Poly K →ₐ[K] K).toRingHom ⊥ := by
    have hz' : z = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
    rw [← hz, ← Scheme.Hom.comp_apply]
    change w z = _
    rw [hz', ← Sp.map_pre w, hv]
    rfl
  have step (t : c.X) : j (c.f t) = (PrimeSpectrum.comap σ.toRingHom)^[n] (j t) := by
    have hh := congrArg (fun g : c.X ⟶ Sp (Poly K) => g t) he
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, iterate_apply] at hh
    exact hh
  have it (k : ℕ) : j ((⇑c.f)^[k] c.x) =
      (PrimeSpectrum.comap σ.toRingHom)^[n*k] (j c.x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', step, ih, Nat.mul_succ, Nat.add_comm (n*k) n]
      exact (iterate_add_apply (PrimeSpectrum.comap σ.toRingHom) n (n*k) _).symm
  refine ⟨v, ?_⟩
  intro i k
  erw [← h i, mem_preimage, it, hx']
  erw [PrimeSpectrum.mem_zeroLocus, singleton_subset_iff, comap_mem]
  rfl

end DML.Plane
