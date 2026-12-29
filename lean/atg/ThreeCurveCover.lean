import CurveTuple

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K]
    {B C₀ C₁ C₂ : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (db : topologicalKrullDim B = 1)
    (p₀ : C₀ ⟶ B) (p₁ : C₁ ⟶ B) (p₂ : C₂ ⟶ B)
    [IsFinite p₀] [IsFinite p₁] [IsFinite p₂]
    [IsDominant p₀] [IsDominant p₁] [IsDominant p₂]

include db

set_option backward.isDefEq.respectTransparency false in
theorem three_curve_cover :
    ∃ (D : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D) (a : D ⟶ B),
      IsFinite a ∧ IsDominant a ∧ IsProjective (a ≫ ρ) ∧ SmoothN (a ≫ ρ) 1 ∧
      ∃ (v₀ : D ⟶ C₀) (v₁ : D ⟶ C₁) (v₂ : D ⟶ C₂),
        v₀ ≫ p₀ = a ∧ v₁ ≫ p₁ = a ∧ v₂ ≫ p₂ = a ∧
        (Smooth ρ → Etale p₀ → Etale p₁ → Etale p₂ → Etale a) := by
  classical
  have := IsProjective.isProper ρ
  have : AlgebraicGeometry.Surjective p₀ :=
    surjective_of_isDominant_of_isClosed_range p₀ p₀.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective p₁ :=
    surjective_of_isDominant_of_isClosed_range p₁ p₁.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective p₂ :=
    surjective_of_isDominant_of_isClosed_range p₂ p₂.isClosedMap.isClosed_range
  let T₁ := pullback p₀ p₁
  let b₀ := pullback.fst p₀ p₁
  let b₁ := pullback.snd p₀ p₁
  have sq₁ : IsPullback b₀ b₁ p₀ p₁ := .of_hasPullback ..
  have : IsFinite b₀ := MorphismProperty.of_isPullback sq₁.flip inferInstance
  have : AlgebraicGeometry.Surjective b₀ := MorphismProperty.of_isPullback sq₁.flip inferInstance
  let h := b₀ ≫ p₀
  have : IsFinite h := inferInstanceAs (IsFinite (b₀ ≫ p₀))
  have : AlgebraicGeometry.Surjective h := inferInstanceAs (AlgebraicGeometry.Surjective (b₀ ≫ p₀))
  let T := pullback h p₂
  let j := pullback.fst h p₂
  let k := pullback.snd h p₂
  have sq₂ : IsPullback j k h p₂ := .of_hasPullback ..
  have : IsFinite j := MorphismProperty.of_isPullback sq₂.flip inferInstance
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq₂.flip inferInstance
  let g := j ≫ h
  have : IsFinite g := inferInstanceAs (IsFinite (j ≫ h))
  have : AlgebraicGeometry.Surjective g := inferInstanceAs (AlgebraicGeometry.Surjective (j ≫ h))
  obtain ⟨t,ht⟩ := g.surjective (genericPoint B)
  obtain ⟨htmax,hop,hsur⟩ := over_generic g t ht
  let b := incl t ≫ g
  have : IsFinite b := inferInstanceAs (IsFinite (incl t ≫ g))
  have : IsProjective (b ≫ ρ) := finite_projective_over b
  have hd : topologicalKrullDim (locus t) = 1 :=
    (DML.Extension.dim_of_finite_surjective ρ b hsur.1).trans db
  obtain ⟨D,_,v,hv,hbir,hproj,hsmooth⟩ := normalize_curve (b ≫ ρ) hd
  have : IsFinite v := hv
  have : IsDominant v := hbir.isDominant
  let a := v ≫ b
  have : IsFinite a := inferInstanceAs (IsFinite (v ≫ b))
  have : IsDominant a := inferInstanceAs (IsDominant (v ≫ b))
  have hproj' : IsProjective (a ≫ ρ) := by rw [Category.assoc]; exact hproj
  have hsmooth' : SmoothN (a ≫ ρ) 1 := by rw [Category.assoc]; exact hsmooth
  refine ⟨D,inferInstance,a,inferInstance,inferInstance,hproj',hsmooth',
    v ≫ incl t ≫ j ≫ b₀,v ≫ incl t ≫ j ≫ b₁,v ≫ incl t ≫ k,?_,?_,?_,?_⟩
  · simp only [a,b,g,h,Category.assoc]
  · simp only [a,b,g,h,Category.assoc,← sq₁.w]
  · simp only [a,b,g,Category.assoc,← sq₂.w]
  · intro hρ hp₀ hp₁ hp₂
    have : Etale b₀ := MorphismProperty.of_isPullback sq₁.flip hp₁
    have : Etale h := inferInstanceAs (Etale (b₀ ≫ p₀))
    have : Etale j := MorphismProperty.of_isPullback sq₂.flip hp₂
    have : Etale g := inferInstanceAs (Etale (j ≫ h))
    have : IsProjective (g ≫ ρ) := finite_projective_over g
    have := IsProjective.isProper (g ≫ ρ)
    have : AlgebraicGeometry.IsNoetherian T := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (g ≫ ρ)
    apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
    intro d
    change (v ≫ incl t ≫ g).EtaleAt d
    exact etale_normalized ρ g htmax v hbir d (g.etaleAt _)

end DML.Ramification
