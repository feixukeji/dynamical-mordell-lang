module

public import DvrBound
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.Ring

/-! Approximation by a subalgebra to finite order. The lifting
arguments below need neither completeness nor a choice of a
coefficient field beyond the given scalars. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]

def Near (B : Subalgebra K R) (n : ℕ) (x : R) : Prop :=
  ∃ b ∈ B, x-b ∈ maximalIdeal R ^ n

namespace Near
variable {B : Subalgebra K R} {n : ℕ} {x y : R}

theorem exact_mem (h : x ∈ B) : Near B n x := ⟨x,h,by simp⟩
theorem initial (B : Subalgebra K R) (x : R) : Near B 0 x := ⟨0,B.zero_mem,by simp⟩
theorem scalar (B : Subalgebra K R) (n : ℕ) (c : K) : Near B n (algebraMap K R c) :=
  exact_mem (B.algebraMap_mem c)

theorem weaken (hx : Near B n x) {m : ℕ} (hm : m ≤ n) : Near B m x := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨a,ha,Ideal.pow_le_pow_right hm he⟩

theorem add (hx : Near B n x) (hy : Near B n y) : Near B n (x+y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  exact ⟨a+b,B.add_mem ha hb,by rw [add_sub_add_comm]; exact Ideal.add_mem _ he hf⟩

theorem mul (hx : Near B n x) (hy : Near B n y) : Near B n (x*y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  refine ⟨a*b,B.mul_mem ha hb,?_⟩
  rw [show x*y-a*b = x*(y-b) + (x-a)*b by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_right _ _ he)

theorem pow (hx : Near B n x) (k : ℕ) : Near B n (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact exact_mem B.one_mem
  | succ k ih => rw [pow_succ]; exact ih.mul hx

theorem improve (hx : Near B (n+1) x) (hx0 : x ∈ maximalIdeal R)
    (hy : Near B n y) : Near B (n+1) (x*y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  refine ⟨a*b,B.mul_mem ha hb,?_⟩
  rw [show x*y-a*b = x*(y-b) + (x-a)*b by ring]
  exact Ideal.add_mem _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hx0 hf)
    (Ideal.mul_mem_right _ _ he)

end Near

variable [CommRing S] [IsLocalRing S]

theorem near_target (B : Subalgebra K R) (σ : K →+* S) (G : S →+* R) [IsLocalHom G]
    (hG : ∀ k : K, G (σ k) = algebraMap K R k)
    (hr : ∀ a : S, ∃ k : K, a - σ k ∈ maximalIdeal S)
    {p : S} (hp : maximalIdeal S = Ideal.span {p})
    {n : ℕ} (hn : Near B n (G p)) (a : S) : Near B n (G a) := by
  induction n generalizing a with
  | zero => exact Near.initial _ _
  | succ n ih =>
    obtain ⟨k,hk⟩ := hr a
    rw [hp,Ideal.mem_span_singleton] at hk
    obtain ⟨b,hb⟩ := hk
    have hm : G p ∈ maximalIdeal R := by
      change p ∈ Ideal.comap G (maximalIdeal R)
      rw [maximalIdeal_comap,hp]; exact Ideal.subset_span rfl
    rw [sub_eq_iff_eq_add.mp hb,map_add,map_mul,hG]
    exact (hn.improve hm (ih (hn.weaken (Nat.le_succ _)) b)).add (Near.scalar B _ k)

end DML.Ramification
