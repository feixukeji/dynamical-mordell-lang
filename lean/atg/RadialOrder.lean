module

public import KernelHyperplane
public import ParameterOrder
public import TameDerivative

/-! The Euler operator in a pair of local parameters. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]

structure Radial (ι : K →+* R) (x y : R) (D : R → R) : Prop where
  gen : maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y}
  coeff : ∀ z : R, ∃ c : K, z - ι c ∈ maximalIdeal R
  rule : Leibniz D
  const : ∀ c : K, D (ι c) = 0
  dx : D x = x
  dy : D y = y

namespace Radial

variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)
include r

theorem xm : x ∈ maximalIdeal R :=
  r.gen.ge (Ideal.mem_sup_left (Ideal.subset_span rfl))

theorem ym : y ∈ maximalIdeal R :=
  r.gen.ge (Ideal.mem_sup_right (Ideal.subset_span rfl))

theorem expand (z : R) : ∃ (c : K) (a b : R), z = ι c + (x*a + y*b) := by
  obtain ⟨c,hc⟩ := r.coeff z
  rw [r.gen] at hc
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hc
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hv
  exact ⟨c,a,b,by rw [e]; ring⟩

theorem maps (z : R) : D z ∈ maximalIdeal R := by
  obtain ⟨c,a,b,e⟩ := r.expand z
  rw [e,r.rule.add,r.const,zero_add,r.rule.add,r.rule.mul,r.rule.mul,r.dx,r.dy]
  exact add_mem (add_mem (Ideal.mul_mem_right _ _ r.xm) (Ideal.mul_mem_left _ _ r.xm))
    (add_mem (Ideal.mul_mem_right _ _ r.ym) (Ideal.mul_mem_left _ _ r.ym))

theorem order (n : ℕ) {z : R} (hz : z ∈ maximalIdeal R ^ n) :
    D z - (n:R) * z ∈ maximalIdeal R ^ (n+1) := by
  have he : maximalIdeal R = Ideal.span (Set.range ![x,y]) := by
    have ee : Set.range ![x,y] = {x,y} := by
      ext t
      simp [eq_comm,or_comm]
    rw [ee,r.gen,Ideal.span_insert]
  have h₁ (a : R) (ha : a ∈ maximalIdeal R) := euler_first ![x,y] r.rule _ he r.maps 1
    (by intro i; fin_cases i <;> simp [r.dx,r.dy]) ha
  simpa only [mul_one] using euler_order r.rule _ 1 h₁ r.maps n hz

theorem linear (a b : K) : D (ι a * x + ι b * y) = ι a * x + ι b * y := by
  rw [r.rule.add,r.rule.mul,r.rule.mul,r.const,r.const,r.dx,r.dy]
  ring

end Radial

end DML.ProjectivePlane
