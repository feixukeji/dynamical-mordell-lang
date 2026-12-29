module
public import FixedExceptions

@[expose] public section
namespace DML.ProjectivePlane
open Function Set

private theorem fixed_of_single {A : Type} (f : A → A) {x : A} {n : ℕ}
    (hs : f^[n] ⁻¹' {x} = {x}) : f^[n] x = x := by
  have hx : x ∈ f^[n] ⁻¹' {x} := by rw [hs]; rfl
  exact hx

private theorem unique_single {A : Type} (f : A → A) {x z : A} {n : ℕ}
    (hs : f^[n] ⁻¹' {x} = {x}) (hz : f^[n] z = x) : z = x := by
  have : z ∈ f^[n] ⁻¹' {x} := hz
  rwa [hs] at this

private theorem prev_single {A : Type} (f : A → A) (hf : Surjective f)
    {x z : A} {n : ℕ} (hn : 0 < n) (hs : f^[n] ⁻¹' {x} = {x})
    (hz : f z = x) : z = f^[n-1] x := by
  obtain ⟨w, hw⟩ := (hf.iterate (n-1)) z
  have hw' : f^[n] w = x := by
    rw [← Nat.sub_add_cancel (show 1 ≤ n from hn), iterate_succ_apply', hw, hz]
  have : w = x := unique_single f hs hw'
  exact hw.symm.trans (congrArg (fun u => f^[n-1] u) this)

theorem singleton_next {A : Type} (f : A → A) (hf : Surjective f)
    {x : A} {n : ℕ} (hn : 0 < n) (hs : f^[n] ⁻¹' {x} = {x}) :
    f^[n] ⁻¹' {f x} = {f x} := by
  have hx := fixed_of_single f hs
  have hpred : f^[n-1] (f x) = x := by
    rw [← iterate_succ_apply, show (n-1).succ = n from Nat.sub_add_cancel hn]
    exact hx
  have hfx : f^[n] (f x) = f x := by
    rw [← iterate_succ_apply, iterate_succ_apply', hx]
  ext z
  constructor
  · intro hz
    have hz' : f^[n] z = f x := hz
    have hz'' : f^[n] (f^[n-1] z) = x := by
      rw [← iterate_add_apply, Nat.add_comm n (n-1), iterate_add_apply, hz', hpred]
    have he : f^[n-1] z = x := unique_single f hs hz''
    obtain ⟨w, hw⟩ := hf z
    have hw' : f^[n] w = x := by
      rw [← Nat.sub_add_cancel (show 1 ≤ n from hn), iterate_succ_apply, hw, he]
    have : w = x := unique_single f hs hw'
    exact (show z = f x from hw.symm.trans (congrArg f this))
  · intro hz
    have : z = f x := hz
    change f^[n] z = f x
    rw [this, hfx]

theorem short_cycle {A : Type} (f : A → A) (hf : Surjective f)
    {x : A} {n : ℕ} (hn : 0 < n) (hs : f^[n] ⁻¹' {x} = {x})
    (h : x = f x ∨ x = f (f x) ∨ f x = f (f x)) : f^[2] ⁻¹' {x} = {x} := by
  have hx := fixed_of_single f hs
  have h2 : f (f x) = x := by
    rcases h with h | h | h
    · rw [← h, ← h]
    · exact h.symm
    · have hh := congrArg (fun u => f^[n-1] u) h
      have hp : f^[n-1] (f x) = x := by
        rw [← iterate_succ_apply, show (n-1).succ = n from Nat.sub_add_cancel hn]
        exact hx
      have hp' : f^[n-1] (f (f x)) = f x := by
        rw [← iterate_succ_apply, show (n-1).succ = n from Nat.sub_add_cancel hn]
        rw [← iterate_succ_apply, iterate_succ_apply', hx]
      rw [hp, hp'] at hh
      rw [← hh, ← hh]
  have hp : f^[n-1] x = f x := by
    have hh : f (f x) = x := h2
    have he : f^[n-1] (f (f x)) = f x := by
      rw [← iterate_succ_apply, show (n-1).succ = n from Nat.sub_add_cancel hn]
      rw [← iterate_succ_apply, iterate_succ_apply', hx]
    rwa [hh] at he
  have hs' := singleton_next f hf hn hs
  ext z
  constructor
  · intro hz
    have hz' : f (f z) = x := hz
    have hz'' : f z = f x := (prev_single f hf hn hs hz').trans hp
    obtain ⟨w, hw⟩ := (hf.iterate (n-1)) z
    have hw' : f^[n] w = f x := by
      rw [← Nat.sub_add_cancel (show 1 ≤ n from hn), iterate_succ_apply', hw, hz'']
    have he : w = f x := unique_single f hs' hw'
    have hp' : f^[n-1] (f x) = x := by
      rw [← iterate_succ_apply, show (n-1).succ = n from Nat.sub_add_cancel hn]
      exact hx
    exact (hw.symm.trans ((congrArg (fun u => f^[n-1] u) he).trans hp'))
  · intro hz
    have : z = x := hz
    change f^[2] z = x
    rw [this]
    exact h2

end DML.ProjectivePlane
