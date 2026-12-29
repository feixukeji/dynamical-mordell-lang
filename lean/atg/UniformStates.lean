module

public import FiniteAncestors
public import DML.Returns
public import Mathlib.Data.Fintype.Powerset

/-! Uniform return times follow from a finite collection of tests
whose joint truth values determine the truth values at the next step. -/
@[expose] public section
namespace DML.Graph
open Function Set

variable {X : Type*} (f : X → X) (R Y : Set X)

def Uniform : Prop :=
  ∃ a p : ℕ, 0 < p ∧ ∀ x ∈ R, ∀ n ≥ a, f^[n+p] x ∈ Y ↔ f^[n] x ∈ Y

theorem uniform_of_states (hr : MapsTo f R R)
    {A : Type*} [Finite A] (s : X → A)
    (test : ∀ x ∈ R, ∀ y ∈ R, s x = s y → (x ∈ Y ↔ y ∈ Y))
    (step : ∀ x ∈ R, ∀ y ∈ R, s x = s y → s (f x) = s (f y)) :
    Uniform f R Y := by
  let U (n : ℕ) := s '' (R ∩ (f^[n] ⁻¹' Y))
  have compat (x y : X) (hx : x ∈ R) (hy : y ∈ R) (he : s x = s y) (n : ℕ) :
      s (f^[n] x) = s (f^[n] y) := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact step _ (hr.iterate n hx) _ (hr.iterate n hy) ih
  have spec (x : X) (hx : x ∈ R) (n : ℕ) : s x ∈ U n ↔ f^[n] x ∈ Y := by
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,he⟩
      exact (test _ (hr.iterate n hy) _ (hr.iterate n hx) (compat y x hy hx he n)).mp hy'
    · exact fun h => ⟨x,⟨hx,h⟩,rfl⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite U
  obtain ⟨a,b,hlt,e⟩ : ∃ a b, a < b ∧ U b = U a := by
    rcases hij.lt_or_gt with h|h
    · exact ⟨i,j,h,he.symm⟩
    · exact ⟨j,i,h,he⟩
  refine ⟨a,b-a,by omega,?_⟩
  intro x hx n hn
  have h := spec _ (hr.iterate (n-a) hx) b
  rw [e,spec _ (hr.iterate (n-a) hx),← iterate_add_apply,← iterate_add_apply,
    show b+(n-a) = n+(b-a) by omega,show a+(n-a) = n by omega] at h
  exact h.symm

end DML.Graph
