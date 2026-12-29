module

public import ProjectiveEquations

/-! Effective degree loss in two Bézout identities on the projective line.
The exponent can depend on the pencil. Only the loss needs to be uniform. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Polynomial

variable {K : Type} [Field K] {P Q : K[X]}

private theorem bezout_high (hc : IsCoprime P Q) (hd : P.natDegree ≠ 0) :
    ∃ (n : ℕ) (a b c d : K[X]), a * P + b * Q = 1 ∧ c * P + d * Q = X^(n+P.natDegree) ∧
      a.natDegree ≤ n ∧ b.natDegree ≤ n ∧ c.natDegree ≤ n ∧ d.natDegree ≤ n := by
  obtain ⟨a,b,e⟩ := hc
  let n := P.natDegree + a.natDegree + b.natDegree
  let T : K[X] := X^(n+P.natDegree)
  let r := T % P
  let u := T / P
  have hr : r.natDegree < P.natDegree := natDegree_mod_lt T hd
  have ht : r + P * u = T := EuclideanDomain.mod_add_div _ _
  have hu : u.natDegree ≤ n := by
    by_cases h : u = 0
    · simp [h]
    have hP : P ≠ 0 := fun he => hd (by simp [he])
    have hs := natDegree_sub_le T r
    rw [show T - r = P * u by rw [← ht]; ring, natDegree_mul hP h,
      show T.natDegree = n + P.natDegree from natDegree_X_pow _] at hs
    omega
  refine ⟨n,a,b,r*a+u,r*b,e,?_,by unfold n; omega,by unfold n; omega,?_,?_⟩
  · calc
      _ = r * (a * P + b * Q) + P * u := by ring
      _ = T := by rw [e,mul_one,ht]
  · exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (by unfold n; omega)) hu)
  · exact natDegree_mul_le.trans (by unfold n; omega)

theorem pencil_bezout (hc : IsCoprime P Q) (hd : max P.natDegree Q.natDegree ≠ 0) :
    ∃ (n : ℕ) (a b c d : K[X]), a * P + b * Q = 1 ∧
      c * P + d * Q = X^(n+max P.natDegree Q.natDegree) ∧
      a.natDegree ≤ n ∧ b.natDegree ≤ n ∧ c.natDegree ≤ n ∧ d.natDegree ≤ n := by
  rcases le_total P.natDegree Q.natDegree with h|h
  · rw [max_eq_right h] at hd ⊢
    obtain ⟨n,a,b,c,d,e,f,ha,hb,hc,hd⟩ := bezout_high hc.symm hd
    exact ⟨n,b,a,d,c,(add_comm ..).trans e,(add_comm ..).trans f,hb,ha,hd,hc⟩
  · rw [max_eq_left h] at hd ⊢
    exact bezout_high hc hd

end DML.Specialization
