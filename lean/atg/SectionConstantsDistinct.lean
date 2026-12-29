import ThreeSectionsTrivialization

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set DML.ProjectivePlane

theorem section_constants_distinct {K : Type} [Field K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) (p : X ⟶ B)
    (s₁ s₂ : B ⟶ X) (h₁ : s₁ ≫ p = 𝟙 _) (h₂ : s₂ ≫ p = 𝟙 _)
    (h12 : Disjoint (range (⇑s₁)) (range (⇑s₂)))
    (b : X ⟶ source K) (e : X ≅ (pullback ρ (lineBase K) : Scheme))
    (he₁ : e.hom ≫ pullback.fst ρ (lineBase K) = p)
    (he₂ : e.hom ≫ pullback.snd ρ (lineBase K) = b)
    (k₁ k₂ : Sp K ⟶ source K)
    (hk₁ : s₁ ≫ b = ρ ≫ k₁) (hk₂ : s₂ ≫ b = ρ ≫ k₂) :
    k₁ ≠ k₂ := by
  intro he
  have hs : s₁ = s₂ := by
    apply (cancel_mono e.hom).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, he₁, h₁, h₂]
    · simp only [Category.assoc, he₂, hk₁, hk₂, he]
  have hh := congrArg (fun f : B ⟶ X => f (genericPoint B)) hs
  exact Set.disjoint_left.mp h12 (mem_range_self (genericPoint B))
    (hh ▸ mem_range_self (genericPoint B))

end DML.Ramification
