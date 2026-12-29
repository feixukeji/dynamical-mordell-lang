module

public import ExactOrders

/-! Once the two orders separate, the cubic terms have distinct
orders below every quartic term. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hd : embeddingDim R = 2)
    {x y a b T H : R} {n m : ℕ}

include hd

theorem unit_quadratic_order (hx : ExactOrder x n) (hy : y ∈ maximalIdeal R ^ n)
    (hn : 0 < n) (ha : IsUnit a) (T H : R) :
    ExactOrder (x^2*a + x*y^2*T + y^4*H) (n*2) := by
  apply ExactOrder.add
  · apply ((hx.pow hd 2).mul_unit ha).add
    exact Ideal.pow_le_pow_right (by omega : n*2+1 ≤ n+n*2)
      (Ideal.mul_mem_right T _ (powers_product hx.1 (powers_raise hy 2)))
  exact Ideal.pow_le_pow_right (by omega : n*2+1 ≤ n*4)
    (Ideal.mul_mem_right H _ (powers_raise hy 4))

theorem cubic_order_range (hx : ExactOrder x n) (hy : ExactOrder y m)
    (hn : 0 < n) (hm : n < m) (hbnd : 3*m ≤ 4*n)
    (ha : IsUnit a ∨ a ∈ maximalIdeal R ^ n) (hb : IsUnit b ∨ b ∈ maximalIdeal R ^ n)
    (ht : IsUnit T) (H : R) :
    ∃ k, 3*n ≤ k ∧ 3*k ≤ 11*n ∧
      ExactOrder (x^2*(x*a+y*b) + x*y^2*T + y^4*H) k := by
  have xx := hx.pow hd 2
  have xxy := xx.mul hd hy
  have xyy := hx.mul hd (hy.pow hd 2)
  have xxx := hx.pow hd 3
  have last := Ideal.mul_mem_right H _ (powers_raise hy.1 4)
  rw [show x^2*(x*a+y*b) = x^3*a + x^2*y*b by ring]
  rcases ha with ha|ha
  · refine ⟨n*3,by omega,by omega,?_⟩
    have hu := xxx.mul_unit ha
    have h1 := Ideal.mul_mem_right b _ xxy.1
    have h2 := Ideal.mul_mem_right T _ xyy.1
    exact ((hu.add (Ideal.pow_le_pow_right (by omega : n*3+1 ≤ n*2+m) h1)).add
      (Ideal.pow_le_pow_right (by omega : n*3+1 ≤ n+m*2) h2)).add
      (Ideal.pow_le_pow_right (by omega : n*3+1 ≤ m*4) last)
  have h1 := powers_product xxx.1 ha
  rcases hb with hb|hb
  · refine ⟨n*2+m,by omega,by omega,?_⟩
    rw [add_comm (x^3*a)]
    have h2 := Ideal.mul_mem_right T _ xyy.1
    exact (((xxy.mul_unit hb).add (Ideal.pow_le_pow_right (by omega : n*2+m+1 ≤ n*3+n) h1)).add
      (Ideal.pow_le_pow_right (by omega : n*2+m+1 ≤ n+m*2) h2)).add
      (Ideal.pow_le_pow_right (by omega : n*2+m+1 ≤ m*4) last)
  refine ⟨n+m*2,by omega,by omega,?_⟩
  rw [add_comm _ (x*y^2*T)]
  have h2 := powers_product xxy.1 hb
  exact ((xyy.mul_unit ht).add (add_mem
    (Ideal.pow_le_pow_right (by omega : n+m*2+1 ≤ n*3+n) h1)
    (Ideal.pow_le_pow_right (by omega : n+m*2+1 ≤ n*2+m+n) h2))).add
    (Ideal.pow_le_pow_right (by omega : n+m*2+1 ≤ m*4) last)

end DML.Ramification
