module

public import PrimeBoundary

/-! Three contracted curves on an open of a factorial affine surface.
A height-one prime of the ambient ring cuts out the closure on the
given open, without any condition on the missing locus. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

variable {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]

theorem ArithmeticCandidate.finite_on_factorial (t : ArithmeticCandidate)
    (g : t.r.c.X ⟶ Sp A) [IsOpenImmersion g] [IsDominant g]
    (dim : topologicalKrullDim (PrimeSpectrum A) ≤ 2)
    (ρ : t.K →+* A) (hover : g ≫ Sp.map ρ = t.r.c.π)
    (S : Set t.r.c.X) (nc : ∀ z ∈ S, ¬ IsClosed {z})
    (thin : ∀ T ⊆ S, T.Finite → ThinBoundary t.r.c.f (⋃ z ∈ T, closure {z})) :
    S.Finite := by
  classical
  by_contra hinf
  let p : t.r.c.X → PrimeSpectrum A := g
  have inj : Function.Injective p := g.isEmbedding.injective
  let T := S \ p ⁻¹' {⊥}
  have ht : T.Infinite := Set.Infinite.sdiff hinf ((finite_singleton _).preimage inj.injOn)
  let z (i : Fin 3) := (ht.natEmbedding T i.val).val
  have hz : Function.Injective z :=
    Subtype.val_injective.comp ((ht.natEmbedding T).injective.comp Fin.val_injective)
  have hs (i) : z i ∈ S := (ht.natEmbedding T i.val).property.1
  have hbot (i) : p (z i) ≠ ⊥ := (ht.natEmbedding T i.val).property.2
  have hn (i) : ¬ IsClosed {p (z i)} := by
    intro hc
    apply nc _ (hs i)
    have eq : p ⁻¹' {p (z i)} = {z i} := by ext x; exact inj.eq_iff
    rw [← eq]
    exact hc.preimage (show Continuous p from g.continuous)
  have hp (i) : (p (z i)).asIdeal.IsPrincipal :=
    UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
      (affine_curve_height dim (hbot i) (hn i))
  let b (i) := Submodule.IsPrincipal.generator (p (z i)).asIdeal
  have he (i) : Ideal.span {b i} = (p (z i)).asIdeal :=
    Submodule.IsPrincipal.span_singleton_generator _
  have prime (i) : Prime (b i) := by
    have h : b i ≠ 0 := by
      intro h
      apply hbot i
      rw [PrimeSpectrum.ext_iff,← he,h,Ideal.span_singleton_eq_bot.mpr rfl,PrimeSpectrum.asIdeal_bot]
    exact (Ideal.span_singleton_prime h).mp ((he i).symm ▸ (p (z i)).isPrime)
  refine t.no_prime_boundary g ρ hover b prime ?_ ?_
  · intro i j hij h
    have eq := (prime i).irreducible.associated_of_dvd (prime j).irreducible h
    exact hij (hz (inj (PrimeSpectrum.ext (by rw [← he,← he]; exact
      Ideal.span_singleton_eq_span_singleton.mpr eq))))
  · have eq : g ⁻¹' PrimeSpectrum.zeroLocus {∏ i, b i} = ⋃ x ∈ range z, closure {x} := by
      ext x
      change p x ∈ PrimeSpectrum.zeroLocus _ ↔ _
      rw [PrimeSpectrum.mem_zeroLocus,singleton_subset_iff]
      change (∏ i, b i) ∈ (p x).asIdeal ↔ _
      rw [Ideal.IsPrime.prod_mem_iff]
      simp only [Finset.mem_univ,true_and,mem_iUnion,mem_range,exists_prop,exists_exists_eq_and]
      apply exists_congr
      intro i
      rw [← specializes_iff_mem_closure,← g.isEmbedding.isInducing.specializes_iff,
        specializes_iff_mem_closure]
      change b i ∈ (p x).asIdeal ↔ p x ∈ closure {p (z i)}
      rw [PrimeSpectrum.closure_singleton,← he,PrimeSpectrum.zeroLocus_span,
        PrimeSpectrum.mem_zeroLocus,singleton_subset_iff]
      rfl
    rw [eq]
    exact thin _ (range_subset_iff.mpr hs) (finite_range _)

end DML
