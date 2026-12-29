module

public import LayerCompactification
public import PlaneUniformChain

/-! Keep the orbit on the open surface, but take the generic
points of its layers in the projective compactification. These
are genuine vertices of the rational backward graph. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Graph Ramification

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) (c : Candidate K)
    (j : c.X ⟶ X) [IsOpenImmersion j] (hj : j ≫ π = c.π)

namespace Candidate

omit [AlgebraicGeometry.IsIntegral X] [IsOpenImmersion j] in
def compactPoint (i : ℕ) : X := j (c.chain.layer i).minimal.irreducible.genericPoint

omit [AlgebraicGeometry.IsIntegral X] [IsOpenImmersion j] in
theorem compactPoint_closure (i : ℕ) :
    closure {c.compactPoint j i} = closure (j '' (c.chain.layer i).carrier) :=
  ((c.chain.layer i).minimal.irreducible.isGenericPoint_genericPoint
    (c.chain.layer i).minimal.closed).image j.continuous

omit [AlgebraicGeometry.IsIntegral X] in
theorem compactPoint_pull (i : ℕ) :
    (⇑j) ⁻¹' closure {c.compactPoint j i} = (c.chain.layer i).carrier := by
  rw [compactPoint_closure,← j.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    (c.chain.layer i).minimal.closed.closure_eq]

omit [AlgebraicGeometry.IsIntegral X] in
theorem compactPoint_injective : Function.Injective (c.compactPoint j) := by
  intro i k e
  apply c.different
  dsimp only
  rw [← c.compactPoint_pull j i,← c.compactPoint_pull j k,e]

omit [AlgebraicGeometry.IsIntegral X] [IsOpenImmersion j] in
theorem compactPoint_step (f : X ⟶ X) (he : c.f ≫ j = j ≫ f) (i : ℕ) :
    f (c.compactPoint j (i+1)) = c.compactPoint j i := by
  let L := c.chain.layer
  have h : IsGenericPoint (L (i+1)).minimal.irreducible.genericPoint (L (i+1)).carrier :=
    (L (i+1)).minimal.irreducible.isGenericPoint_genericPoint (L (i+1)).minimal.closed
  have hh := h.image c.f.continuous
  rw [show closure (c.f '' (L (i+1)).carrier) = (L i).carrier from c.chain.link i] at hh
  have eq := hh.eq ((L i).minimal.irreducible.isGenericPoint_genericPoint (L i).minimal.closed)
  unfold compactPoint
  rw [← Scheme.Hom.comp_apply,← he,Scheme.Hom.comp_apply]
  exact congrArg j eq

include hj in
theorem compactPoint_vertex (hsec : HasSectionAt c.π c.x) (i : ℕ) :
    c.compactPoint j i ∈ vertices (rational π) := by
  constructor
  · intro he
    have hh := c.compactPoint_pull j i
    rw [he,genericPoint_closure,preimage_univ] at hh
    exact (c.chain.layer i).proper.2 ((subset_univ _).trans hh.le)
  obtain ⟨s,z,hs⟩ := hsec
  have hr (n : ℕ) : j ((⇑c.f)^[n] c.x) ∈ rational π := by
    let a : X.pt K := ⟨s.val ≫ morphismIterate c.f n ≫ j⟩
    refine ⟨a,?_,?_⟩
    · change (s.val ≫ morphismIterate c.f n ≫ j) ≫ π = 𝟙 _
      rw [Category.assoc,Category.assoc,hj,iterate_over _ _ c.over,s.property]
    · change (s.val ≫ morphismIterate c.f n ≫ j) (show Sp K from IsLocalRing.closedPoint K) = _
      rw [Subsingleton.elim (show Sp K from IsLocalRing.closedPoint K) z,Scheme.Hom.comp_apply,hs,
        Scheme.Hom.comp_apply,iterate_apply]
  intro hfin
  have inj : Function.Injective (fun n : ℕ => j ((⇑c.f)^[n] c.x)) :=
    j.isEmbedding.injective.comp c.distinct
  have hl := (hfin.preimage inj.injOn).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at hl
  obtain ⟨n,hn,hn'⟩ := ((c.chain.layer i).minimal.hits.and_eventually hl).exists
  exact hn' ⟨hr n,(c.compactPoint_pull j i).ge hn⟩

end Candidate
end DML
