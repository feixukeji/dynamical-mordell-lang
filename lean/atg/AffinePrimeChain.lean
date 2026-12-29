import LayerIdealPull
import AffineTwoPlaces
import AffineLayerVisits

/-! Necessary conditions for a bad polynomial orbit. The same time
step and the same rational orbit visit every layer. The prime
equations are coprime and each has at most two geometric places at
infinity on a resolved compactification. -/
noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory Set Filter Function MvPolynomial
open OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] [CharZero K]

def PrimeChain (P : Fin 2 → Poly K) : Prop :=
  ∃ (n : ℕ) (v : Fin 2 → K) (A : ℕ → Poly K), 0 < n ∧
    (∀ i, Prime (A i)) ∧ (∀ i j, i ≠ j → IsRelPrime (A i) (A j)) ∧
    (∀ i, A (i+1) ∣ (⇑(aeval P))^[n] (A i)) ∧
    (∀ i k Q, A (i+k) ∣ (⇑(aeval P))^[n*k] Q ↔ A i ∣ Q) ∧
    (∀ i t, 0 < t → ¬ A i ∣ (⇑(aeval P))^[n*t] (A i)) ∧
    ∀ i, FewPlaces (A i) ∧
      let hit := fun k => eval v ((⇑(aeval P))^[n*k] (A i)) = 0
      (∃ᶠ k in atTop, hit k) ∧ Sparse hit ∧
        ∀ a b : ℕ, 0 < a → (∃ᶠ k in atTop, hit (a*k+b)) →
          ¬ PeriodicTail (fun k => hit (a*k+b))

theorem layer_no_return (c : Candidate K) (j : c.X ⟶ Sp (Poly K))
    (σ : Poly K →ₐ[K] Poly K) (n : ℕ)
    (he : c.f ≫ j = j ≫ morphismIterate (Sp.map σ.toRingHom) n)
    (A : ℕ → Poly K)
    (h : ∀ i, (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {A i} = (c.chain.layer i).carrier)
    (i t : ℕ) (ht : 0 < t) : ¬ A i ∣ (⇑σ)^[n*t] (A i) := by
  intro hd
  have comm : Semiconj j c.f ((PrimeSpectrum.comap σ.toRingHom)^[n]) := by
    intro z
    have hh := congrArg (fun g : c.X ⟶ Sp (Poly K) => g z) he
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,iterate_apply] at hh
    exact hh
  apply (c.chain.layer i).not_periodic c.dense ht
  intro z hz
  erw [← h,mem_preimage,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff] at hz
  have hh := comm.iterate_right t z
  erw [← iterate_mul] at hh
  erw [← h,mem_preimage,hh,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff,comap_mem]
  exact Ideal.mem_of_dvd _ hd hz

theorem prime_chain_of_bad (fg : (⊤ : IntermediateField ℚ K).FG)
    (P : Fin 2 → Poly K) (v : Fin 2 → K) (H : Poly K) (hb : ¬ Zeros P v {H}) :
    PrimeChain P := by
  classical
  obtain ⟨c,hc,⟨j,n,hiso,hn,hj,he⟩,_⟩ := polynomial_candidate fg P v H hb
  choose A hA h using layer_equation c j
  obtain ⟨w,hw⟩ := layer_visits c hc j hj (aeval P) n he A h
  refine ⟨n,w,A,hn,hA,?_,layer_divisibility c j _ n he A hA h,
    layer_contraction_iterate c j _ n he A hA h,layer_no_return c j _ n he A h,?_⟩
  · intro i l hil
    rw [(hA i).irreducible.isRelPrime_iff_not_dvd]
    intro hd
    have heq := Ideal.span_singleton_eq_span_singleton.mpr
      ((hA i).irreducible.associated_of_dvd (hA l).irreducible hd)
    have hz : PrimeSpectrum.zeroLocus {A i} = PrimeSpectrum.zeroLocus {A l} := by
      rw [← PrimeSpectrum.zeroLocus_span,heq,PrimeSpectrum.zeroLocus_span]
    apply hil
    apply c.different
    dsimp only
    rw [← h,← h,hz]
  intro i
  refine ⟨(layer_boundary fg c hc j hj i _ (h i)).few,?_⟩
  have hproper : (c.chain.layer i).carrier ≠ univ := fun e =>
    (c.chain.layer i).proper.2 ((subset_univ _).trans e.ge)
  simp only [← hw]
  exact ⟨(c.chain.layer i).minimal.hits,c.sparse _ (c.chain.layer i).minimal.closed hproper,
    fun _ b ha => c.aperiodic ha b i⟩

end DML.Plane
