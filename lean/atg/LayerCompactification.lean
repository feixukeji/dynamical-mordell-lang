module
public import LayerCurve
public import OAI.NumberTheory.Vojta.Geometry.Scheme.Image

@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MixedTate

theorem layer_compactification (t : ArithmeticCandidate) (i : ℕ) {X : Scheme.{0}}
    (π : X ⟶ Sp t.K) [IsProjective π] (j : t.r.c.X ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ π = t.r.c.π) :
    ∃ (Y : Scheme.{0}) (a : Y ⟶ X), IsClosedImmersion a ∧
      Set.range a = closure (j '' (t.r.c.chain.layer i).carrier) ∧
      GeometricallyIntegral (a ≫ π) ∧ topologicalKrullDim Y = 1 ∧
      ¬ GeomLogGeneral (a ≫ π) ((⇑a) ⁻¹' (Set.range j)ᶜ) := by
  classical
  obtain ⟨C,k,hk,hr,hint,hqp,hgeo,hd,fam⟩ := t.layer_family i
  have := hk
  have := hint
  have := hqp
  have := hgeo
  have := qp_noetherian (k ≫ t.r.c.π)
  let f := k ≫ j
  have : IsImmersion f := inferInstanceAs (IsImmersion (k ≫ j))
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : QuasiCompact f := inferInstance
  let Y := f.image
  let a := f.imageι
  let b := f.toImage
  have : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion f.imageι)
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion f.toImage)
  have : IsDominant b := inferInstanceAs (IsDominant f.toImage)
  have : AlgebraicGeometry.IsIntegral Y := by
    exact isIntegral_image f
  have he : b ≫ a = k ≫ j := f.toImage_imageι
  have hρ : b ≫ (a ≫ π) = k ≫ t.r.c.π := by rw [← Category.assoc,he,Category.assoc,hj]
  have hg : GeometricallyIntegral (a ≫ π) := by
    apply geom_integral_of_dominant _ b
    rw [hρ]
    infer_instance
  have hdim : topologicalKrullDim Y = 1 := (DML.dim_open (a ≫ π) b).symm.trans hd
  refine ⟨Y,a,inferInstance,?_,hg,hdim,?_⟩
  · change range f.imageι = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
    congr 1
    rw [← hr]
    exact Set.range_comp' j k
  · intro big
    let D : Set Y := (⇑a) ⁻¹' (range j)ᶜ
    have hD : IsClosed D := j.isOpenMap.isOpen_range.isClosed_compl.preimage a.continuous
    have avoid (x : C) : b x ∉ D := by
      change ¬ (a (b x) ∉ range j)
      intro hn
      apply hn
      exact ⟨k x,by
        change (k ≫ j) x = (b ≫ a) x
        rw [he]⟩
    have hne : D ≠ univ := fun e => avoid (genericPoint C) (e.ge (mem_univ _))
    obtain ⟨P,hP,hit⟩ := fam (a ≫ π) b hρ avoid
    have := IsProjective.of_isClosedImmersion a
    have : IsProjective (a ≫ π) := inferInstance
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (a ≫ π)
    have := LocallyOfFiniteType.jacobsonSpace (a ≫ π)
    have prop := (exceptional_valid (a ≫ π) hD hne).props big
    have hf := (finite_closed_curve hdim prop.closed prop.ne_univ).1
    have hv := finite_admissible_values t.fg (a ≫ π) hD hne big hP t.r.z
    let T := (exceptional (a ≫ π) D) ∪
      {y | y ∉ exceptional (a ≫ π) D ∧ ∃ x ∈ P, x t.r.z = y}
    have fin : T.Finite := hf.union hv
    have hsmall := (((fin.preimage b.isEmbedding.injective.injOn).image k).preimage
      t.r.c.distinct.injOn).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at hsmall
    obtain ⟨n,hn,hn'⟩ := ((t.r.c.chain.layer i).minimal.hits.and_eventually hsmall).exists
    obtain ⟨s,hs,mem⟩ := hit n hn
    apply hn'
    refine ⟨s.val t.r.z,?_,hs⟩
    by_cases hy : b (s.val t.r.z) ∈ exceptional (a ≫ π) D
    · exact Or.inl hy
    · exact Or.inr ⟨hy,_,mem,rfl⟩
