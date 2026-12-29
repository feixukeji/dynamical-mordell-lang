module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! Sections 3.1 and 12.1. Return times, positive iterates and time classes. -/
@[expose] public section
namespace DML
open Filter Function

def PeriodicTail (A : ℕ → Prop) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop, (A (n+p) ↔ A n)

namespace PeriodicTail
variable {A B : ℕ → Prop}

theorem of_shift (m : ℕ) (h : PeriodicTail (fun n => A (n+m))) : PeriodicTail A := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨p,hp,eventually_atTop.mpr ⟨N+m, fun n hn => ?_⟩⟩
  simpa only [show n-m+p+m = n+p by omega, show n-m+m = n by omega] using hN (n-m) (by omega)

theorem constant (c : Prop) : PeriodicTail (fun _ => c) :=
  ⟨1,Nat.zero_lt_one,Eventually.of_forall fun _ => Iff.rfl⟩

theorem of_eventually_not (h : ∀ᶠ n in atTop, ¬ A n) : PeriodicTail A := by
  refine ⟨1,Nat.zero_lt_one,?_⟩
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n hn hn'
  exact iff_of_false hn' hn

theorem multiple {p : ℕ} (h : ∀ᶠ n in atTop, A (n+p) ↔ A n) (k : ℕ) :
    ∀ᶠ n in atTop, A (n+p*k) ↔ A n := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih,(tendsto_add_atTop_nat (p*k)).eventually h] with n hn hn'
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact hn'.trans hn

theorem union (h : PeriodicTail A) (k : PeriodicTail B) :
    PeriodicTail (fun n => A n ∨ B n) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,k⟩ := k
  refine ⟨p*q,Nat.mul_pos hp hq,?_⟩
  filter_upwards [multiple h q, multiple k p] with n hn kn
  rw [Nat.mul_comm q p] at kn
  exact or_congr hn kn

/-- Common period from finitely many residue classes. No uniform starting
index or uniform period is required as input. -/
theorem of_classes {k : ℕ} (hk : 0 < k)
    (h : ∀ i : Fin k, PeriodicTail (fun n => A (k*n+i.val))) : PeriodicTail A := by
  choose p hp he using h
  let P := ∏ i, p i
  have hP : 0 < P := Finset.prod_pos fun i _ => hp i
  have hu : ∀ᶠ n in atTop, ∀ i : Fin k, A (k*(n+P)+i.val) ↔ A (k*n+i.val) := by
    apply eventually_all.mpr
    intro i
    have hd : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    obtain ⟨j,hj⟩ := hd
    rw [hj]
    exact multiple (A := fun n => A (k*n+i.val)) (p := p i) (he i) j
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  refine ⟨k*P,Nat.mul_pos hk hP,eventually_atTop.mpr ⟨N*k, fun n hn => ?_⟩⟩
  have heq := hN (n/k) ((Nat.le_div_iff_mul_le hk).mpr hn) ⟨n%k,Nat.mod_lt n hk⟩
  have hn' : k*(n/k)+n%k = n := by rw [Nat.add_comm, Nat.mod_add_div]
  rw [Nat.mul_add, Nat.add_right_comm, hn'] at heq
  exact heq

end PeriodicTail

variable {X : Type*}
def Visits (f : X → X) (x : X) (Y : Set X) : Prop :=
  PeriodicTail fun n => f^[n] x ∈ Y

theorem repeat_pair {u : ℕ → X} (h : ¬Injective u) :
    ∃ i p : ℕ, 0 < p ∧ u (p+i) = u i := by
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,hij,hn⟩ := h
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨i,j-i,by omega, by rw [Nat.sub_add_cancel h.le, hij]⟩
  · exact ⟨j,i-j,by omega, by rw [Nat.sub_add_cancel h.le, hij]⟩

theorem Visits.injective_of_not {f : X → X} {x : X} {Y : Set X} (h : ¬Visits f x Y) :
    Injective (fun n : ℕ => f^[n] x) := by
  by_contra hc
  obtain ⟨i,p,hp,he⟩ := repeat_pair hc
  apply h
  refine PeriodicTail.of_shift i ⟨p,hp,Eventually.of_forall fun n => ?_⟩
  change f^[p+i] x = f^[i] x at he
  change f^[n+p+i] x ∈ Y ↔ f^[n+i] x ∈ Y
  rw [Nat.add_assoc, iterate_add_apply, he, iterate_add_apply]

theorem Visits.of_classes {f : X → X} {x : X} {Y : Set X} {k : ℕ} (hk : 0 < k)
    (h : ∀ i : Fin k, Visits (f^[k]) (f^[i.val] x) Y) : Visits f x Y := by
  apply PeriodicTail.of_classes hk
  intro i
  simp only [iterate_add_apply,iterate_mul]
  exact h i

theorem Visits.of_shift {f : X → X} {x : X} {Y : Set X} (m : ℕ)
    (h : Visits f (f^[m] x) Y) : Visits f x Y := by
  apply PeriodicTail.of_shift m
  simp only [iterate_add_apply]
  exact h

end DML
