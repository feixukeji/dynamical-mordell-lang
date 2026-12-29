module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section
namespace DML.Ramification

theorem orbit_two {X : Type} (f : X → X) (E : Set X) {p q : X}
    (hpq : p ≠ q) (hmap : f '' E ⊆ E) (hinj : Set.InjOn f E)
    (hp : p ∈ E) (hq : q ∈ E) (hsub : E ⊆ {p,q}) (hn : f p ≠ p) :
    f p = q ∧ f q = p := by
  have hm {x : X} (hx : x ∈ E) : f x ∈ E := hmap ⟨x,hx,rfl⟩
  have h₁ := hsub (hm hp)
  have h₂ := hsub (hm hq)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  have hi : f p ≠ f q := fun e => hpq (hinj hp hq e)
  clear hm hmap hinj hp hq hsub
  grind

theorem orbit_three {X : Type} (f : X → X) (E : Set X) {p q w : X}
    (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w)
    (hmap : f '' E ⊆ E) (hinj : Set.InjOn f E)
    (hp : p ∈ E) (hq : q ∈ E) (hsub : E ⊆ {p,q,w}) (hn : f p ≠ p) :
    (f p = q ∧ f q = p) ∨ w ∈ E ∧
      ((f p = w ∧ f w = p) ∨ (f p = q ∧ f q = w ∧ f w = p) ∨
        (f p = w ∧ f w = q ∧ f q = p)) := by
  have hm {x : X} (hx : x ∈ E) : f x ∈ E := hmap ⟨x,hx,rfl⟩
  have h₁ := hsub (hm hp)
  have h₂ := hsub (hm hq)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  have hi : f p ≠ f q := fun e => hpq (hinj hp hq e)
  by_cases hw : w ∈ E
  · have h₃ := hsub (hm hw)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₃
    have hi' : f p ≠ f w := fun e => hpw (hinj hp hw e)
    have hi'' : f q ≠ f w := fun e => hqw (hinj hq hw e)
    clear hm hmap hinj hp hq hsub
    grind
  · have hf : f p ≠ w := fun e => hw (e ▸ hm hp)
    have hf' : f q ≠ w := fun e => hw (e ▸ hm hq)
    clear hm hmap hinj hp hq hsub
    grind

end DML.Ramification
