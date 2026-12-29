module

public import BoundaryPeriodWord
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DML.Ramification
open Function Set Filter

set_option backward.isDefEq.respectTransparency false in
theorem negative_orbit {A : Type} (f : A → A) (N : Set A)
    (hmap : MapsTo f N N) (hinj : InjOn f N)
    (h : A → ℤ) (t : A → ℕ) (δ : ℕ) (hδ : 1 < δ)
    (hh : ∀ x ∈ N, 0 < h x) (ht : ∀ x ∈ N, 1 ≤ t x)
    (hrel : ∀ x ∈ N, h (f x) * (δ : ℤ) = (t x : ℤ)^2 * h x)
    (hfin : {x ∈ N | 1 < t x}.Finite) :
    ∀ x ∈ N, ∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧ ∃ k : ℕ, k < n ∧ 1 < t (f^[k] x) := by
  classical
  have hm (n : ℕ) : MapsTo f^[n] N N := hmap.iterate n
  have hi (n : ℕ) : InjOn f^[n] N := by
    induction n with
    | zero => exact fun _ _ _ _ h => h
    | succ n ih =>
      intro x hx y hy he
      rw [iterate_succ_apply', iterate_succ_apply'] at he
      exact ih hx hy (hinj (hm n hx) (hm n hy) he)
  have dec (x : A) (hx : x ∈ N) (htx : t x = 1) : h (f x) < h x := by
    have hr := hrel x hx
    rw [htx] at hr
    have hp := hh (f x) (hmap hx)
    have hd : (1 : ℤ) < δ := by exact_mod_cast hδ
    norm_num at hr
    nlinarith
  intro x hx
  have hnot : ¬ Injective (fun n : ℕ => f^[n] x) := by
    intro hin
    have hsmall : ∀ᶠ n in atTop, f^[n] x ∉ {y ∈ N | 1 < t y} := by
      have hf := hfin.preimage hin.injOn
      have he := hf.eventually_cofinite_notMem
      rwa [Nat.cofinite_eq_atTop] at he
    obtain ⟨M,hM⟩ := eventually_atTop.mp hsmall
    have ht1 (n : ℕ) : t (f^[M+n] x) = 1 := by
      have hn := hM (M+n) (by omega)
      have hn' := ht _ (hm (M+n) hx)
      by_contra! he
      exact hn ⟨hm _ hx,by omega⟩
    have bound (n : ℕ) : h (f^[M+n] x) + (n : ℤ) ≤ h (f^[M] x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt := dec _ (hm (M+n) hx) (ht1 n)
        rw [show M+n.succ = (M+n).succ by omega, iterate_succ_apply']
        push_cast
        omega
    have hpos := hh _ (hm M hx)
    have hh' := bound (h (f^[M] x)).toNat
    have hp' := hh _ (hm (M + (h (f^[M] x)).toNat) hx)
    omega
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hnot
  have hne' : i < j ∨ j < i := lt_or_gt_of_ne hne
  have periodic (i j : ℕ) (hij : i < j) (he : f^[i] x = f^[j] x) :
      ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
    refine ⟨j-i,by omega,?_⟩
    apply hi i (hm _ hx) hx
    rw [← iterate_add_apply, show i+(j-i)=j by omega]
    exact he.symm
  obtain ⟨n,hn,hxn⟩ := hne'.elim (fun h => periodic i j h hij)
    (fun h => periodic j i h hij.symm)
  refine ⟨n,hn,hxn,?_⟩
  by_contra! hnone
  have bound (k : ℕ) (hk : k ≤ n) : h (f^[k] x) + (k : ℤ) ≤ h x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht' : t (f^[k] x) = 1 := by
        have h1 := ht _ (hm k hx)
        have h2 := hnone k (by omega)
        omega
      have hh' := dec _ (hm k hx) ht'
      rw [iterate_succ_apply']
      push_cast
      have := ih (by omega)
      omega
  have := bound n le_rfl
  rw [hxn] at this
  omega

end DML.Ramification
