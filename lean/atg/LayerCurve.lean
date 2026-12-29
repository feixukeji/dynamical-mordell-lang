module

public import LayerIntegral
public import OpenCurveUnits

/-! §12.3 for the actual quasi-projective layer: the boundary is the
entire complement in its projective closure. Density of the original
visits and failure of log general type are both conclusions. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.MixedTate

theorem layer_curve (t : ArithmeticCandidate) (i : ℕ) :
    ∃ (C : Scheme.{0}) (k : C ⟶ t.r.c.X), IsClosedImmersion k ∧
      range k = (t.r.c.chain.layer i).carrier ∧ AlgebraicGeometry.IsIntegral C ∧
      LogCurve.DenseSections (k ≫ t.r.c.π) ∧
      (∀ n, t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier →
        ∃ s : sectionsOf (k ≫ t.r.c.π), k (s.val t.r.z) = t.r.c.orb n) ∧
      ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp t.K) (j : C ⟶ Y),
        IsProjective ρ ∧ GeometricallyIntegral ρ ∧ IsOpenImmersion j ∧
        IsDominant j ∧ j ≫ ρ = k ≫ t.r.c.π ∧ topologicalKrullDim Y = 1 ∧
        ¬ GeomLogGeneral ρ (range j)ᶜ := by
  obtain ⟨C,k,hk,hr,hi,hqp,hg,hd,fam⟩ := t.layer_family i
  obtain ⟨Y,ρ,j,hp,hgeo,hj,hdom,he,hdim⟩ := projective_closure (k ≫ t.r.c.π)
  let D := (range j)ᶜ
  let L := t.r.c.chain.layer i
  have hD : IsClosed D := j.isOpenMap.isOpen_range.isClosed_compl
  have hne : D ≠ univ := fun e => e.ge (mem_univ (j (genericPoint C))) (mem_range_self _)
  obtain ⟨P,hP,hit⟩ := fam ρ j he (D := D) (fun _ hx => hx (mem_range_self _))
  refine ⟨C,k,hk,hr,hi,?_,?_,Y,ρ,j,hp,hgeo,hj,hdom,he,hdim.trans hd,?_⟩
  · let B := {y : C | ∃ s : Sp t.K ⟶ C, s ≫ k ≫ t.r.c.π = 𝟙 _ ∧ y ∈ range s}
    have sub : L.carrier ⊆ k '' closure B := by
      apply L.minimal.small _ (k.isClosedMap _ isClosed_closure)
        ((image_subset_range _ _).trans hr.le)
      apply L.minimal.hits.mono
      intro n hn
      obtain ⟨s,hs,_⟩ := hit n hn
      exact ⟨_,subset_closure ⟨s.val,s.property,t.r.z,rfl⟩,hs⟩
    intro y
    obtain ⟨w,hw,hew⟩ := sub (hr.le (mem_range_self y))
    exact k.injective hew ▸ hw
  · intro n hn
    obtain ⟨s,hs,_⟩ := hit n hn
    exact ⟨s,hs⟩
  · intro big
    have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
    have := IsProjective.isProper ρ
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
    have := LocallyOfFiniteType.jacobsonSpace ρ
    have prop := (exceptional_valid ρ hD hne).props big
    have hf := (finite_closed_curve (hdim.trans hd) prop.closed prop.ne_univ).1
    have hv := finite_admissible_values t.fg ρ hD hne big hP t.r.z
    let T := (exceptional ρ D) ∪ {y | y ∉ exceptional ρ D ∧ ∃ x ∈ P, x t.r.z = y}
    have fin : T.Finite := hf.union hv
    have hsmall := (((fin.preimage j.isEmbedding.injective.injOn).image k).preimage
      t.r.c.distinct.injOn).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at hsmall
    obtain ⟨n,hn,hn'⟩ := (L.minimal.hits.and_eventually hsmall).exists
    obtain ⟨s,hs,mem⟩ := hit n hn
    apply hn'
    refine ⟨s.val t.r.z,?_,hs⟩
    by_cases hy : j (s.val t.r.z) ∈ exceptional ρ D
    · exact Or.inl hy
    · exact Or.inr ⟨hy,_,mem,rfl⟩

end DML.ArithmeticCandidate
