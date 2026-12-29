import RelativeProductChange
import GenericDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane

variable {K : Type} [Field K] {X B D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral D]
    (p : X ⟶ B) (a : D ⟶ B) [IsDominant a]

set_option backward.isDefEq.respectTransparency false in
theorem ruled_generic_change
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B))) :
    ∃ e' : (pullback (pullback.snd p a) (D.fromSpecStalk (genericPoint D)) : Scheme) ≅
      ProjectiveLine (Sp D.Fn),
      e'.hom ≫ ProjectiveLine.π _ = pullback.snd (pullback.snd p a) (D.fromSpecStalk (genericPoint D)) := by
  let b : Sp D.Fn ⟶ D := D.fromSpecStalk (genericPoint D)
  let i : Sp B.Fn ⟶ B := B.fromSpecStalk (genericPoint B)
  let c := Sp.map a.mapFn
  have hc : b ≫ a = c ≫ i := a.ptFn_comp
  obtain ⟨e₁,he₁⟩ := nested_fibre_product p a b
  obtain ⟨e₂,he₂⟩ := product_fibre_change p i c e he
  have h : (pullback p (b ≫ a) : Scheme) = pullback p (c ≫ i) := congrArg (fun h => pullback p h) hc
  have hh : (eqToIso h).hom ≫ pullback.snd p (c ≫ i) = pullback.snd p (b ≫ a) := by
    generalize b ≫ a = j at hc h ⊢
    subst j
    rfl
  refine ⟨e₁ ≪≫ eqToIso h ≪≫ e₂,?_⟩
  change (e₁.hom ≫ (eqToIso h).hom ≫ e₂.hom) ≫ prod.fst = pullback.snd (pullback.snd p a) b
  rw [Category.assoc,Category.assoc,he₂,hh,he₁]

omit [IsDominant a] [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral D] in
theorem ruled_rational_change
    (ρ : B ⟶ Sp K) (j : Sp K ⟶ D)
    (hF : ∀ (i : Sp K ⟶ B), i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (hj : j ≫ a ≫ ρ = 𝟙 _) :
    ∃ e' : (pullback (pullback.snd p a) j : Scheme) ≅ source K,
      e'.hom ≫ lineBase K = pullback.snd (pullback.snd p a) j := by
  obtain ⟨e₁,he₁⟩ := nested_fibre_product p a j
  obtain ⟨e₂,he₂⟩ := hF (j ≫ a) (by rwa [Category.assoc])
  refine ⟨e₁ ≪≫ e₂,?_⟩
  change (e₁.hom ≫ e₂.hom) ≫ _ = _
  rw [Category.assoc,he₂,he₁]

end DML.Ramification
