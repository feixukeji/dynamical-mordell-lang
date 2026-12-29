import WanderingDML
import DirectionCritical

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {B C S : Scheme.{0}} (ρ : B ⟶ S) (σ : C ⟶ S)
    (u : B ⟶ B) (v : C ⟶ C) (hu : u ≫ ρ = ρ) (hv : v ≫ σ = σ)

def leftMap : (pullback ρ σ : Scheme) ⟶ (pullback ρ σ : Scheme) :=
  pullback.lift (pullback.fst ρ σ ≫ u) (pullback.snd ρ σ)
    (by rw [Category.assoc, hu]; exact pullback.condition)

def rightMap : (pullback ρ σ : Scheme) ⟶ (pullback ρ σ : Scheme) :=
  pullback.lift (pullback.fst ρ σ) (pullback.snd ρ σ ≫ v)
    (by rw [Category.assoc, hv]; exact pullback.condition)

def productMap : (pullback ρ σ : Scheme) ⟶ (pullback ρ σ : Scheme) :=
  leftMap ρ σ u hu ≫ rightMap ρ σ v hv

@[simp] theorem left_fst : leftMap ρ σ u hu ≫ pullback.fst ρ σ = pullback.fst ρ σ ≫ u :=
  pullback.lift_fst ..
@[simp] theorem left_snd : leftMap ρ σ u hu ≫ pullback.snd ρ σ = pullback.snd ρ σ :=
  pullback.lift_snd ..
@[simp] theorem right_fst : rightMap ρ σ v hv ≫ pullback.fst ρ σ = pullback.fst ρ σ :=
  pullback.lift_fst ..
@[simp] theorem right_snd : rightMap ρ σ v hv ≫ pullback.snd ρ σ = pullback.snd ρ σ ≫ v :=
  pullback.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
theorem left_square : IsPullback (leftMap ρ σ u hu) (pullback.fst ρ σ)
    (pullback.fst ρ σ) u := by
  refine .mk' (left_fst ..) ?_ ?_
  · intro T a b h _
    apply pullback.hom_ext
    · assumption
    · have he := congrArg (fun f => f ≫ pullback.snd ρ σ) h
      simpa only [Category.assoc, left_snd] using he
  · intro T a b hab
    have he : b ≫ ρ = (a ≫ pullback.snd ρ σ) ≫ σ := by
      calc
        _ = (b ≫ u) ≫ ρ := by rw [Category.assoc, hu]
        _ = _ := by rw [← hab, Category.assoc, pullback.condition, ← Category.assoc]
    let c := pullback.lift b (a ≫ pullback.snd ρ σ) he
    have hc : c ≫ leftMap ρ σ u hu = a := by
      apply pullback.hom_ext
      · rw [Category.assoc, left_fst, ← Category.assoc,
          show c ≫ pullback.fst ρ σ = b from pullback.lift_fst ..]
        exact hab.symm
      · simp only [Category.assoc, left_snd, c, pullback.lift_snd]
    exact ⟨c,hc,pullback.lift_fst ..⟩

set_option backward.isDefEq.respectTransparency false in
theorem right_square : IsPullback (rightMap ρ σ v hv) (pullback.snd ρ σ)
    (pullback.snd ρ σ) v := by
  refine .mk' (right_snd ..) ?_ ?_
  · intro T a b h _
    apply pullback.hom_ext
    · have he := congrArg (fun f => f ≫ pullback.fst ρ σ) h
      simpa only [Category.assoc, right_fst] using he
    · assumption
  · intro T a b hab
    have he : (a ≫ pullback.fst ρ σ) ≫ ρ = b ≫ σ := by
      calc
        _ = (a ≫ pullback.snd ρ σ) ≫ σ := by rw [Category.assoc, pullback.condition, ← Category.assoc]
        _ = _ := by rw [hab, Category.assoc, hv]
    let c := pullback.lift (a ≫ pullback.fst ρ σ) b he
    have hc : c ≫ rightMap ρ σ v hv = a := by
      apply pullback.hom_ext
      · simp only [Category.assoc, right_fst, c, pullback.lift_fst]
      · rw [Category.assoc, right_snd, ← Category.assoc,
          show c ≫ pullback.snd ρ σ = b from pullback.lift_snd ..]
        exact hab.symm
    exact ⟨c,hc,pullback.lift_snd ..⟩

theorem product_etaleAt (z : (pullback ρ σ : Scheme))
    (h₁ : u.EtaleAt (pullback.fst ρ σ z))
    (h₂ : v.EtaleAt (pullback.snd ρ σ z)) :
    (productMap ρ σ u v hu hv).EtaleAt z := by
  have h₁' := Scheme.Hom.EtaleAt.baseChange (left_square ρ σ u hu).flip h₁
  have h₂' : v.EtaleAt (pullback.snd ρ σ (leftMap ρ σ u hu z)) := by
    rw [← Scheme.Hom.comp_apply, left_snd]
    exact h₂
  exact h₁'.comp (Scheme.Hom.EtaleAt.baseChange (right_square ρ σ v hv).flip h₂')

end DML.Product
