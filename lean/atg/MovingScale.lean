import MovingCoefficients

/-! Changing the equations at the two endpoints of a moving
centre gives an ordinary scalar conjugacy on each fibre. -/
namespace DML.ProjectivePlane
variable {K : Type} [Field K]

theorem moving_scale {d : ℕ} {a b u a' b' u' L A L' A' : K}
    (hL : L ≠ 0) (hL' : L' ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h1 : u'*L^d = L'*u) (h2 : a'*A^d = A'*a) (h3 : L*b' = A'*b) (x : K) :
    (a'*(A^d/L*x)+b')^d/u' = A'^d/L' * ((a*x+b)^d/u) := by
  have he : a'*(A^d/L*x)+b' = A'*(a*x+b)/L := by
    field_simp
    linear_combination x*h2+h3
  rw [he,div_pow,mul_pow]
  field_simp
  linear_combination -(A'^d*(a*x+b)^d)*h1

end DML.ProjectivePlane
