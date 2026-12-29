module

public import FiniteExceptional

/-! A lowest term at a smooth surface point. We only record a leading
term modulo the next maximal-ideal power and the first parameter, so
no choice of completion or coefficient field is needed. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

variable {R : Type} [CommRing R] [IsLocalRing R]

def Initial (x y a : R) (n : ℕ) : Prop :=
  ∃ (p q : ℕ) (u b : R), p+q = n ∧ IsUnit u ∧ b ∈ maximalIdeal R ^ q ∧
    a - x^p * b ∈ maximalIdeal R ^ (n+1) ∧ x ∣ b - u * y^q

theorem Initial.one {a : R} (x y : R) (h : IsUnit a) : Initial x y a 0 :=
  ⟨0,0,a,a,rfl,h,by simp,by simp,by simp⟩

theorem Initial.raise {a b x y : R} {n : ℕ} (hx : x ∈ maximalIdeal R)
    (h : Initial x y b n) (he : a - x*b ∈ maximalIdeal R ^ (n+1+1)) :
    Initial x y a (n+1) := by
  obtain ⟨p,q,u,c,hpq,hu,hc,hb,hd⟩ := h
  refine ⟨p+1,q,u,c,by omega,hu,hc,?_,hd⟩
  have H := Ideal.mul_mem_mul hx hb
  rw [← pow_succ'] at H
  rw [show a - x^(p+1)*c = a - x*b + x*(b - x^p*c) by ring]
  exact add_mem he H

theorem Initial.mem {a x y : R} {n : ℕ} (h : Initial x y a n)
    (hx : x ∈ maximalIdeal R) : a ∈ maximalIdeal R ^ n := by
  obtain ⟨p,q,_,b,rfl,_,hb,he,_⟩ := h
  have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx p) hb
  rw [← pow_add] at hh
  exact (sub_add_cancel a (x^p*b)) ▸
    add_mem (Ideal.pow_le_pow_right (Nat.le_succ _) he) hh

theorem Initial.mul {a b x y : R} {n m : ℕ} (h : Initial x y a n)
    (k : Initial x y b m) (hx : x ∈ maximalIdeal R) : Initial x y (a*b) (n+m) := by
  have hm := k.mem hx
  obtain ⟨p,q,u,c,rfl,hu,hc,ha,hd⟩ := h
  obtain ⟨i,j,v,e,rfl,hv,he,hb,hf⟩ := k
  refine ⟨p+i,q+j,u*v,c*e,by omega,hu.mul hv,?_,?_,?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_mul hc he
  · have h₁ := Ideal.mul_mem_mul ha hm
    have h₂ := Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hx p) hc) hb
    rw [← pow_add,show p+q+1+(i+j) = p+q+(i+j)+1 by omega] at h₁
    rw [← pow_add,← pow_add,← Nat.add_assoc] at h₂
    rw [show a*b - x^(p+i)*(c*e) =
      (a - x^p*c)*b + (x^p*c)*(b - x^i*e) by ring]
    exact add_mem h₁ h₂
  · rw [show c*e - u*v*y^(q+j) = (c-u*y^q)*e + (u*y^q)*(e-v*y^j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hf _)

theorem Initial.pow {a x y : R} {n : ℕ} (h : Initial x y a n)
    (hx : x ∈ maximalIdeal R) (m : ℕ) : Initial x y (a^m) (n*m) := by
  induction m with
  | zero => rw [pow_zero,mul_zero]; exact one x y isUnit_one
  | succ m ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h hx

end DML.Ramification
