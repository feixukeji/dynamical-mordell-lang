import ThreeSectionsProductIso

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem p1_map_constant_of_line_trivial {K : Type} [Field K] [IsAlgClosed K]
    {B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (db : topologicalKrullDim B = 1)
    (f : B ⟶ source K) (hf : f ≫ lineBase K = ρ)
    (hL : (f.lineMap (lineBundle K)).Isomorphic 1) :
    ∃ i : Sp K ⟶ source K, i ≫ lineBase K = 𝟙 _ ∧ f = ρ ≫ i := by
  classical
  have : IsProjective (lineBase K) := inferInstance
  have : IsProper ρ := IsProjective.isProper ρ
  have : IsProper (f ≫ lineBase K) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f (lineBase K)
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton
    (univ_nonempty : (univ : Set B).Nonempty)
  have hfy : IsClosed {f y} := by
    have hh := f.isClosedMap _ hy
    simpa only [Set.image_singleton] using hh
  have hdeg : degree (f.lineMap (lineBundle K)) = 0 := by
    have h1 : degree (1 : B.Line) = 0 := by
      have hh := degree_mul ρ db (1 : B.Line) 1
      rw [one_mul] at hh
      omega
    exact (degree_congr ρ db hL).trans h1
  have ha : (lineBundle K).IsAmple := by
    have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
    exact (PSpace.isVeryAmple_relO1 (Fin 2) (Sp K)).isAmple
  have he : f (genericPoint B) = f y := by
    by_contra hn
    have hs : ¬ f y ⤳ f (genericPoint B) := by
      intro h
      exact hn (mem_singleton_iff.mp (h.mem_closed hfy (mem_singleton _)))
    exact (DML.Numeric.degree_ne_of_separated ρ db f ha _ _ hs) hdeg
  have he' (z : B) : f z = f y := by
    have hh := (genericPoint_specializes z).map f.continuous
    rw [he] at hh
    exact mem_singleton_iff.mp (hh.mem_closed hfy (mem_singleton _))
  let i := pointOfClosedPoint (lineBase K) (f y) hfy
  have hi : i ≫ lineBase K = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ i hi
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced f i (by
    rintro _ ⟨z,rfl⟩
    exact ⟨IsLocalRing.closedPoint K, (pointOfClosedPoint_apply ..).trans (he' z).symm⟩)
  have hg' : g = ρ := by
    calc
      g = g ≫ i ≫ lineBase K := by rw [hi, Category.comp_id]
      _ = _ := by rw [← Category.assoc, hg, hf]
  exact ⟨i,hi,by rw [← hg', hg]⟩

end DML.ProjectivePlane
