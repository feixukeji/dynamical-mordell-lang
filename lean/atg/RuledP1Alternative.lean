import RuledP1InfiniteZero
import RuledPCFFiniteZero
import RuledP1NonPCF

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane DML.Picard

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
theorem ruled_p1_nonegative_alternative {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (hF : ∀ (i : Sp K ⟶ source K), i ≫ lineBase K = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g)
    {d : ℕ} (hd : 1 < d) (hgd : coverDegree g = d) (hfd : coverDegree f = d^2)
    {H : X.Line} (hH : H.IsAmple) :
    DML.FieldDML π f hf ∨ ¬ GrowingPrimeChain π f H := by
  classical
  by_cases hpcf : LinePCF g
  · left
    by_cases hinf : (ZeroPrime (canonical p)).Infinite
    · exact ruled_p1_infinite_zero_field_dml π dim p hp s hs e he hF hinf f hf g hg hc
    · have hfin : (ZeroPrime (canonical p)).Finite := Set.not_infinite.mp hinf
      have hρ := Line.source_smooth K
      obtain ⟨hx,hr⟩ := section_prime_data (lineBase K) hρ s
      have : IsProjective (lineBase K) := inferInstance
      have := IsProjective.isProper (lineBase K)
      have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
      obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton
        (Set.univ_nonempty : (Set.univ : Set (source K)).Nonempty)
      let i := pointOfClosedPoint (lineBase K) y hy
      have hi : i ≫ lineBase K = 𝟙 _ := pointOfClosedPoint_comp ..
      have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
      obtain ⟨ei,hei⟩ := hF i hi
      have : IsDominant p := ⟨(show Function.Surjective (⇑p) from fun y =>
        ⟨s y,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩).denseRange⟩
      have : AlgebraicGeometry.IsIntegral
          (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) := inferInstance
      have hrel (L : X.Line) : ∃ (m : ℤ) (N : (source K).Line),
          ((primeLine (s (genericPoint (source K))))^m * p.lineMap N).Isomorphic L := by
        obtain ⟨N,m,hN⟩ := relative_picard_of_p1 π dim (lineBase K) hρ p hp s hs hx hr e he L
        exact ⟨m,N,hN⟩
      exact ruled_pcf_finite_zero_field_dml π dim (lineBase K) hρ p hp s hs hx hr hy i ei hei
        hrel hself hfin f hf g hg hc hpcf
  · right
    exact ruled_p1_nonpcf_no_chain π dim p hp s hs e he f hf g hg hc hd hgd hfd hpcf hH

end DML.Ramification
