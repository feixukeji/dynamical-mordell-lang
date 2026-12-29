import AffineLayerPrime

/-! The ideal of each layer is exactly the contraction of the
ideal of the next one. This holds for every test polynomial. -/
noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] [CharZero K] (c : Candidate K)
    (j : c.X ⟶ Sp (Poly K)) [IsIso j]
    (σ : Poly K →ₐ[K] Poly K) (n : ℕ)
    (he : c.f ≫ j = j ≫ morphismIterate (Sp.map σ.toRingHom) n)
    (A : ℕ → Poly K) (ha : ∀ i, Prime (A i))
    (h : ∀ i, (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {A i} = (c.chain.layer i).carrier)

include ha h

theorem layer_divides (i : ℕ) (Q : Poly K) :
    A i ∣ Q ↔ (c.chain.layer i).carrier ⊆ (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {Q} := by
  rw [← h]
  constructor
  · intro hd z hz
    erw [mem_preimage,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff] at hz ⊢
    exact Ideal.mem_of_dvd _ hd hz
  intro hsub
  let y : PrimeSpectrum (Poly K) :=
    ⟨Ideal.span {A i},(Ideal.span_singleton_prime (ha _).ne_zero).mpr (ha _)⟩
  obtain ⟨z,hz⟩ := j.surjective y
  have he' : z ∈ (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {A i} := by
    erw [mem_preimage,hz,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff]
    exact Ideal.subset_span rfl
  have he'' := hsub he'
  erw [mem_preimage,hz,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff] at he''
  exact Ideal.mem_span_singleton.mp he''

include he

theorem layer_contraction (i : ℕ) (Q : Poly K) :
    A (i+1) ∣ (⇑σ)^[n] Q ↔ A i ∣ Q := by
  let Z : Set c.X := (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {Q}
  have hz : IsClosed Z := (PrimeSpectrum.isClosed_zeroLocus _).preimage j.continuous
  have eq : (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {(⇑σ)^[n] Q} = (⇑c.f) ⁻¹' Z := by
    ext z
    change j z ∈ PrimeSpectrum.zeroLocus {(⇑σ)^[n] Q} ↔
      j (c.f z) ∈ PrimeSpectrum.zeroLocus {Q}
    erw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,iterate_apply,
      PrimeSpectrum.mem_zeroLocus,singleton_subset_iff,PrimeSpectrum.mem_zeroLocus,
      singleton_subset_iff,comap_mem]
    rfl
  rw [layer_divides c j A ha h,eq,layer_divides c j A ha h,← c.chain.link i]
  exact ⟨fun hs => closure_minimal (image_subset_iff.mpr hs) hz,
    fun hs => image_subset_iff.mp (subset_closure.trans hs)⟩

theorem layer_contraction_iterate (i k : ℕ) (Q : Poly K) :
    A (i+k) ∣ (⇑σ)^[n*k] Q ↔ A i ∣ Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.mul_succ,Nat.add_comm (n*k) n,iterate_add_apply,
      layer_contraction c j σ n he A ha h,ih]

end DML.Plane
