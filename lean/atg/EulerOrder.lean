module

public import JacobianChain

/-! The Euler operator on the associated graded ring. A common
unit multiplying all coordinate derivatives is harmless. -/
@[expose] public noncomputable section
namespace DML.Ramification

variable {R : Type} [CommRing R]

structure Leibniz (D : R → R) : Prop where
  add : ∀ x y, D (x + y) = D x + D y
  mul : ∀ x y, D (x * y) = x * D y + y * D x

theorem Leibniz.powers {D : R → R} (h : Leibniz D) (I : Ideal R)
    (n : ℕ) {x : R} (hx : x ∈ I^(n+1)) : D x ∈ I^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [h.mul]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb (ih ha)
    · intro a b ha hb
      rw [h.add]
      exact add_mem ha hb

variable {r : ℕ} (z : Fin r → R) (D : Fin r → R → R)

def euler (x : R) : R := ∑ i, z i * D i x

theorem euler_rule (hD : ∀ i, Leibniz (D i)) : Leibniz (euler z D) := by
  constructor
  · intro a b
    simp only [euler,fun i => (hD i).add a b,mul_add,Finset.sum_add_distrib]
  · intro a b
    unfold euler
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(hD i).mul]; ring

theorem euler_mem {I J : Ideal R} (hz : ∀ i, z i ∈ I)
    {x : R} (h : ∀ i, D i x ∈ J) : euler z D x ∈ I * J :=
  Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul (hz i) (h i)

theorem euler_first {E : R → R} (h : Leibniz E)
    (I : Ideal R) (gen : I = Ideal.span (Set.range z))
    (hm : ∀ x, E x ∈ I) (c : R) (hc : ∀ i, E (z i) = c * z i)
    {x : R} (hx : x ∈ I) : E x - c * x ∈ I ^ 2 := by
  rw [gen] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [hc,sub_self]
    exact zero_mem _
  | zero =>
    have he := h.add 0 0
    rw [zero_add] at he
    have hz := (add_eq_left.mp he.symm)
    simp [hz]
  | add a b _ _ ha hb =>
    rw [h.add,mul_add,add_sub_add_comm]
    exact add_mem ha hb
  | smul a b hb ih =>
    change E (a * b) - c * (a * b) ∈ _
    rw [h.mul,show a * E b + b * E a - c * (a*b) =
      a * (E b - c*b) + b * E a by ring]
    apply add_mem (Ideal.mul_mem_left _ _ ih)
    rw [pow_two]
    exact Ideal.mul_mem_mul (gen.symm ▸ hb) (hm a)

theorem euler_order {E : R → R} (h : Leibniz E)
    (I : Ideal R) (c : R) (h₁ : ∀ x ∈ I, E x - c * x ∈ I^2)
    (hm : ∀ x, E x ∈ I) (m : ℕ) {x : R} (hx : x ∈ I^m) :
    E x - m * c * x ∈ I^(m+1) := by
  induction m generalizing x with
  | zero => simpa using hm x
  | succ m ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [h.mul,Nat.cast_succ,show a * E b + b * E a - ((m:R)+1)*c*(a*b) =
        a * (E b - c*b) + (E a - m*c*a) * b by ring]
      apply add_mem
      · rw [Nat.add_assoc,pow_add]
        exact Ideal.mul_mem_mul ha (h₁ b hb)
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
    · intro a b ha hb
      rw [h.add,mul_add,add_sub_add_comm]
      exact add_mem ha hb

end DML.Ramification
