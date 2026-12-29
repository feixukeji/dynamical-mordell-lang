import PolynomialCandidate
import LayerCurve

/-! Every visited layer in the affine chart has a single prime
equation, including over the finitely generated ground field. -/
noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory MvPolynomial Set Filter
open OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] [CharZero K] (c : Candidate K)
    (j : c.X ⟶ Sp (Poly K)) [IsIso j]

theorem layer_equation (i : ℕ) :
    ∃ A : Poly K, Prime A ∧
      j ⁻¹' PrimeSpectrum.zeroLocus {A} = (c.chain.layer i).carrier := by
  classical
  let L := c.chain.layer i
  let x := L.minimal.irreducible.genericPoint
  have hx : closure {x} = L.carrier :=
    L.minimal.irreducible.genericPoint_closure_eq.trans L.minimal.closed.closure_eq
  let y : PrimeSpectrum (Poly K) := j x
  have hy : (⇑j) ⁻¹' (closure {y} : Set (PrimeSpectrum (Poly K))) = L.carrier := by
    have eq := j.isEmbedding.isInducing.closure_eq_preimage_closure_image (s := {x})
    rw [image_singleton] at eq
    exact eq.symm.trans hx
  have hne : y ≠ ⊥ := by
    intro hh
    erw [hh,PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,
      PrimeSpectrum.zeroLocus_bot,preimage_univ] at hy
    exact L.proper.2 (hy ▸ subset_univ _)
  have hnc : ¬ IsClosed {y} := by
    intro hh
    rw [hh.closure_eq] at hy
    obtain ⟨n,hn⟩ := L.minimal.hits.exists
    obtain ⟨m,hm,h'⟩ := frequently_atTop.mp L.minimal.hits (n+1)
    have e₁ : j ((⇑c.f)^[n] c.x) = y := hy.ge hn
    have e₂ : j ((⇑c.f)^[m] c.x) = y := hy.ge h'
    exact (show n ≠ m by omega) (c.distinct (j.isEmbedding.injective (e₁.trans e₂.symm)))
  have dim : topologicalKrullDim (PrimeSpectrum (Poly K)) ≤ 2 := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change ringKrullDim (MvPolynomial (Fin 2) K) ≤ 2
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    simp
  have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (affine_curve_height dim hne hnc)
  let A := Submodule.IsPrincipal.generator y.asIdeal
  have he : Ideal.span {A} = y.asIdeal := Submodule.IsPrincipal.span_singleton_generator _
  have hn : A ≠ 0 := by
    intro h
    exact hne (PrimeSpectrum.ext (by rw [← he,h,Ideal.span_singleton_eq_bot.mpr rfl,
      PrimeSpectrum.asIdeal_bot]))
  refine ⟨A,(Ideal.span_singleton_prime hn).mp (he.symm ▸ y.isPrime),?_⟩
  erw [PrimeSpectrum.closure_singleton,← he,PrimeSpectrum.zeroLocus_span] at hy
  exact hy

theorem layer_divisibility (σ : Poly K →ₐ[K] Poly K) (n : ℕ)
    (he : c.f ≫ j = j ≫ morphismIterate (Sp.map σ.toRingHom) n)
    (A : ℕ → Poly K) (ha : ∀ i, Prime (A i))
    (h : ∀ i, (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {A i} = (c.chain.layer i).carrier)
    (i : ℕ) : A (i+1) ∣ (⇑σ)^[n] (A i) := by
  let y : PrimeSpectrum (Poly K) :=
    ⟨Ideal.span {A (i+1)},(Ideal.span_singleton_prime (ha _).ne_zero).mpr (ha _)⟩
  obtain ⟨x,hx⟩ := j.surjective y
  have hmem : x ∈ (c.chain.layer (i+1)).carrier := by
    erw [← h,mem_preimage,hx,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff]
    exact Ideal.subset_span rfl
  have him : c.f x ∈ (c.chain.layer i).carrier := by
    rw [← c.chain.link i]
    exact subset_closure (mem_image_of_mem _ hmem)
  erw [← h,mem_preimage,← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,hx,
    iterate_apply,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff] at him
  exact Ideal.mem_span_singleton.mp ((comap_mem σ y n _).mp him)

end DML.Plane
