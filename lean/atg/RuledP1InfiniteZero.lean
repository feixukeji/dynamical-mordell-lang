import RuledProductFieldDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
theorem ruled_p1_infinite_zero_field_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (eη : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (heη : eη.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (hF : ∀ (i : Sp K ⟶ source K), i ≫ lineBase K = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (hinf : (ZeroPrime (canonical p)).Infinite)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g) :
    DML.FieldDML π f hf := by
  classical
  have : IsProjective (lineBase K) := inferInstance
  obtain ⟨_,D,hD,a,ha,hdom,het,hproj,wa,E,hE⟩ :=
    zero_canonical_etale_trivialization π dim (lineBase K) (Line.source_smooth K)
      p hp s hs eη heη hF hinf
  let _ := hD
  have : IsFinite a := ha
  have : IsDominant a := hdom
  have : Etale a := het
  have : IsProjective (a ≫ lineBase K) := hproj
  have : IsIso a := etale_p1_cover_iso a wa
  obtain ⟨e,he⟩ := product_of_iso_cover (lineBase K) p a E hE
  exact product_ruled_field_dml π p hp e he f hf g hg hc

end DML.Ramification
