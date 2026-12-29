module

public import WanderingPrime

/-! The orbit part of Lemma late in §7. Beyond a fixed index,
all other predecessors have an entirely étale history, uniformly
in the length of the history. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order TopologicalSpace Filter

theorem avoids_finite {A : Type*} {b : ℕ → A} (hi : Function.Injective b)
    {S : Set A} (hs : S.Finite) : ∀ᶠ n in atTop, b n ∉ S := by
  obtain ⟨m,hm⟩ := (hs.preimage hi.injOn).bddAbove
  exact (eventually_gt_atTop m).mono fun _ h he => h.not_ge (hm he)

theorem last_step {A : Type*} (g : A → A) (x : A)
    (hi : Function.Injective (fun n : ℕ => g^[n] x)) {S : Set A} (hs : S.Finite) :
    ∀ᶠ n in atTop, ∀ z ∈ S, ∀ j : ℕ,
      g^[j+1] z = g^[n+1] x → g^[j] z = g^[n] x := by
  apply hs.eventually_all.mpr
  intro z _
  by_cases h : ∃ a b : ℕ, g^[a] z = g^[b] x
  · obtain ⟨a,b,h⟩ := h
    have hinj : Function.Injective (fun n : ℕ => g^[n+1] x) :=
      fun _ _ he => Nat.succ.inj (hi he)
    filter_upwards [avoids_finite hinj ((finite_Iio a).image (fun j => g^[j+1] z))] with n hn
    intro j he
    have hj : a ≤ j := le_of_not_gt fun hlt => hn ⟨j,hlt,he⟩
    have e : g^[j] z = g^[j-a+b] x := by
      rw [iterate_add_apply,← h,← iterate_add_apply,Nat.sub_add_cancel hj]
    rw [iterate_succ_apply',e,← iterate_succ_apply' g] at he
    rw [e,Nat.succ.inj (hi he)]
  · exact Eventually.of_forall fun _ j e => (h ⟨_,_,e⟩).elim

theorem often_rises (d : ℕ → ℕ) : ∃ᶠ n in atTop, d n ≤ d (n+1) := by
  classical
  apply frequently_atTop.mpr
  intro m
  have h : ∃ k, ∃ n ≥ m, d n = k := ⟨d m,m,le_rfl,rfl⟩
  obtain ⟨n,hn,e⟩ := Nat.find_spec h
  exact ⟨n,hn,e.le.trans (Nat.find_min' h ⟨n+1,by omega,rfl⟩)⟩

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (π : X ⟶ Sp K) [Smooth π] (hd : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

def Late (f : X ⟶ X) (x : X) (n : ℕ) : Prop :=
  (∀ y, f y = (⇑f)^[n+1] x → f.EtaleAt y) ∧
  (∀ z ∈ primes f, ∀ j : ℕ, (⇑f)^[j+1] z = (⇑f)^[n+1] x →
    (⇑f)^[j] z = (⇑f)^[n] x)

include π hd hf in
theorem eventually_late (x : X) (hx : height x = 1)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x)) :
    ∀ᶠ n in atTop, Late f x n := by
  have hs := primes_finite π hd f hf
  have hinj : Function.Injective (fun n : ℕ => (⇑f)^[n+1] x) :=
    fun _ _ he => Nat.succ.inj (hi he)
  filter_upwards [avoids_finite hinj (hs.image f),last_step f x hi hs] with n hn hl
  refine ⟨fun y hy => ?_,hl⟩
  by_contra h
  have he : height y = 1 := by rw [← height_image π f,hy,height_iterate π,hx]
  exact hn ⟨y,⟨he,h⟩,hy⟩

omit [CharZero K] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [IsDominant f] in
include π in
theorem etale_history {x : X} (hx : height x = 1) {n : ℕ} (hn : Late f x n)
    (y : X) (l : ℕ) (he : (⇑f)^[l+1] y = (⇑f)^[n+1] x)
    (hne : (⇑f)^[l] y ≠ (⇑f)^[n] x) :
    (morphismIterate f (l+1)).EtaleAt y := by
  have hy : height y = 1 := by
    rw [← height_iterate π f y (l+1),he,height_iterate π,hx]
  have all (a : ℕ) (ha : a ≤ l) : (morphismIterate f a).EtaleAt y := by
    induction a with
    | zero => rw [morphismIterate]; exact Scheme.Hom.etaleAt _ _
    | succ a ih =>
      rw [morphismIterate]
      apply (ih (by omega)).comp
      rw [iterate_apply]
      by_contra h
      have hm : (⇑f)^[a] y ∈ primes f := ⟨(height_iterate π f y a).trans hy,h⟩
      apply hne
      have h' := hn.2 _ hm (l-a) (by
        rw [← iterate_add_apply,show l-a+1+a = l+1 by omega,he])
      rwa [← iterate_add_apply,Nat.sub_add_cancel (by omega : a ≤ l)] at h'
  rw [morphismIterate]
  apply (all _ le_rfl).comp
  rw [iterate_apply]
  exact hn.1 _ (by rwa [← iterate_succ_apply' (⇑f)])

end DML.Ramification
