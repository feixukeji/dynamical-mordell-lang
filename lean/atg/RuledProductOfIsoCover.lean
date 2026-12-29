import EtaleP1CoverIso
import ZeroCanonicalTrivialization
import ProductMapSplit
import P1PairFieldAll

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane DML.Product

set_option backward.isDefEq.respectTransparency false in
theorem product_of_iso_cover {K : Type} [Field K] {X B D : Scheme.{0}}
    (ρ : B ⟶ Sp K) (p : X ⟶ B) (a : D ⟶ B) [IsIso a]
    (E : (pullback p a : Scheme) ≅ (pullback (a ≫ ρ) (lineBase K) : Scheme))
    (hE : E.hom ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.snd p a) :
    ∃ e : X ≅ (pullback ρ (lineBase K) : Scheme),
      e.hom ≫ pullback.fst ρ (lineBase K) = p := by
  let j := pullback.fst p a
  have : IsIso j := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p a).flip inferInstance
  let t : (pullback (a ≫ ρ) (lineBase K) : Scheme) ⟶ (pullback ρ (lineBase K) : Scheme) :=
    pullback.lift (pullback.fst (a ≫ ρ) (lineBase K) ≫ a)
      (pullback.snd (a ≫ ρ) (lineBase K)) (by rw [Category.assoc]; exact pullback.condition)
  have ht₁ : t ≫ pullback.fst ρ (lineBase K) = pullback.fst (a ≫ ρ) (lineBase K) ≫ a :=
    pullback.lift_fst ..
  have ht₂ : t ≫ pullback.snd ρ (lineBase K) = pullback.snd (a ≫ ρ) (lineBase K) :=
    pullback.lift_snd ..
  let t' : (pullback ρ (lineBase K) : Scheme) ⟶ (pullback (a ≫ ρ) (lineBase K) : Scheme) :=
    pullback.lift (pullback.fst ρ (lineBase K) ≫ inv a)
      (pullback.snd ρ (lineBase K)) (by
        rw [Category.assoc,IsIso.inv_hom_id_assoc]
        exact pullback.condition)
  have ht'₁ : t' ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.fst ρ (lineBase K) ≫ inv a :=
    pullback.lift_fst ..
  have ht'₂ : t' ≫ pullback.snd (a ≫ ρ) (lineBase K) = pullback.snd ρ (lineBase K) :=
    pullback.lift_snd ..
  have : IsIso t := ⟨⟨t', by
    apply pullback.hom_ext
    · rw [Category.assoc,ht'₁,← Category.assoc,ht₁,Category.assoc,IsIso.hom_inv_id,Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc,ht'₂,ht₂,Category.id_comp], by
    apply pullback.hom_ext
    · rw [Category.assoc,ht₁,← Category.assoc,ht'₁,Category.assoc,IsIso.inv_hom_id,Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc,ht₂,ht'₂,Category.id_comp]⟩⟩
  let e : X ≅ (pullback ρ (lineBase K) : Scheme) := (asIso j).symm ≪≫ E ≪≫ asIso t
  refine ⟨e,?_⟩
  apply (cancel_epi j).mp
  dsimp only [e]
  rw [← Category.assoc]
  change (j ≫ inv j ≫ E.hom ≫ t) ≫ _ = _
  rw [IsIso.hom_inv_id_assoc,Category.assoc,ht₁,← Category.assoc,hE,pullback.condition]

end DML.Ramification
