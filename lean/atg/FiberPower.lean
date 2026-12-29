module

public import OrderedComponents

/-! A finite fibre power over the common image, with its universal
property. Projection to the common image stays finite flat. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X T : Scheme.{0}} {r : ℕ}

structure FiberPower (p : X ⟶ X) (g : T ⟶ X) (v : Fin r → (T ⟶ X)) : Prop where
  commute : ∀ i, v i ≫ p = g
  universal : ∀ {W : Scheme.{0}} (b : W ⟶ X) (a : Fin r → (W ⟶ X)),
    (∀ i, a i ≫ p = b) → ∃! j : W ⟶ T, j ≫ g = b ∧ ∀ i, j ≫ v i = a i

theorem fiber_power (p : X ⟶ X) [IsFinite p] [Flat p] (r : ℕ) :
    ∃ (T : Scheme.{0}) (g : T ⟶ X) (v : Fin r → (T ⟶ X)),
      IsFinite g ∧ Flat g ∧ FiberPower p g v := by
  induction r with
  | zero =>
    refine ⟨X,𝟙 _,Fin.elim0,inferInstance,inferInstance,fun i => Fin.elim0 i,?_⟩
    intro W b a _
    exact ⟨b,⟨Category.comp_id _,fun i => Fin.elim0 i⟩,fun j hj => (Category.comp_id j).symm.trans hj.1⟩
  | succ r ih =>
    obtain ⟨T,g,v,_,_,h⟩ := ih
    let i := pullback.fst p g
    let j := pullback.snd p g
    let u : Fin (r+1) → (pullback p g ⟶ X) := Fin.cons i (fun k => j ≫ v k)
    have e : i ≫ p = j ≫ g := pullback.condition
    refine ⟨_,j ≫ g,u,inferInstance,inferInstance,?_,?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => exact e
      | succ k => change (j ≫ v k) ≫ p = _; rw [Category.assoc,h.commute]
    intro W b a ha
    obtain ⟨t,⟨ht,ht'⟩,uniq⟩ := h.universal b (fun k => a k.succ) (fun k => ha k.succ)
    let m := pullback.lift (a 0) t ((ha 0).trans ht.symm)
    have hmi : m ≫ i = a 0 := pullback.lift_fst ..
    have hmj : m ≫ j = t := pullback.lift_snd ..
    refine ⟨m,⟨by rw [← Category.assoc,hmj,ht],?_⟩,?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => exact hmi
      | succ k => change m ≫ j ≫ v k = _; rw [← Category.assoc,hmj,ht']
    · intro l hl
      apply pullback.hom_ext
      · exact (hl.2 0).trans hmi.symm
      · refine Eq.trans (uniq (l ≫ j) ⟨?_,?_⟩) hmj.symm
        · rw [Category.assoc]; exact hl.1
        · intro k
          rw [Category.assoc]
          exact hl.2 k.succ

theorem finite_flat_iterate (f : X ⟶ X) [IsFinite f] [Flat f] (m : ℕ) :
    IsFinite (morphismIterate f m) ∧ Flat (morphismIterate f m) := by
  induction m with
  | zero => rw [morphismIterate]; exact ⟨inferInstance,inferInstance⟩
  | succ m ih =>
    obtain ⟨_,_⟩ := ih
    rw [morphismIterate]
    exact ⟨inferInstance,inferInstance⟩

end DML.Ramification
