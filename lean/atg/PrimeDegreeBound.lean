module

public import PrimeGradient
public import ConeJacobian
public import SubstInjective
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The homogeneous Jacobian contains the (d-1)-st power of each
totally invariant prime equation. In particular the prime has degree at
most three, with no prior smoothness assumption on the curve. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

open Matrix
open scoped Matrix
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    {d : ℕ} (g : PlaneForms f d) (hf : f ≫ base K = base K)
    {P : Form K} {m : ℕ} (hp : P.IsHomogeneous m)
    (hm : 0 < m) (h : Prime P) {c : K} (he : g.subst P = C c * P^d)

omit [IsAlgClosed K] [CharZero K] [IsFinite f] [IsDominant f] in
theorem jacobian_chain_divides (he : g.subst P = C c * P^d) (j : Fin 3) :
    P^(d-1) ∣ ((fun i => g.subst (gradient P i)) ᵥ* coneJac g.F) j := by
  let D : Fin 3 → Form K := Pi.single j 1
  have eq (Q : Form K) : dir D Q = pderiv j Q := by
    simp [D,dir,Pi.single_apply,ite_mul]
  have hdir := dir_aeval D g.F P
  change dir D (g.subst P) = ∑ i, dir D (g.F i) * g.subst (gradient P i) at hdir
  simp only [he,eq,pderiv_C_mul,pderiv_pow] at hdir
  have hh : ((fun i => g.subst (gradient P i)) ᵥ* coneJac g.F) j =
      ∑ i, pderiv j (g.F i) * g.subst (gradient P i) := by
    simp [Matrix.vecMul,dotProduct,coneJac,mul_comm]
  rw [hh,← hdir]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

include hf hp hm h he

theorem invariant_divides_det : P^(d-1) ∣ (coneJac g.F).det := by
  classical
  let D := fun i => g.subst (gradient P i)
  let J := coneJac g.F
  have hgrad := prime_gradient hp hm h
  have hn : gradient P ≠ 0 := by
    intro hz
    exact not_isUnit_zero (hgrad 0 (fun i => by rw [hz]; exact dvd_zero _))
  have hprim : PrimitiveTriple D := primitive_subst g hf _ (fun _ => hp.pderiv) hn hgrad
  obtain ⟨j,hj⟩ : ∃ j, ¬ P ∣ D j := by
    by_contra! hall
    exact h.not_isUnit (hprim P hall)
  have hcop : IsRelPrime (P^(d-1)) (D j) :=
    (h.irreducible.isRelPrime_iff_not_dvd.mpr hj).pow_left
  have hdvd : P^(d-1) ∣ (D ᵥ* J ᵥ* J.adjugate) j := by
    rw [vecMul_apply,dotProduct]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (jacobian_chain_divides g he i) _
  rw [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one,Pi.smul_apply,smul_eq_mul] at hdvd
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem invariant_degree_le_three (hd : 1 < d) : m ≤ 3 := by
  have hn := cone_det_ne g.F (subst_injective f hf g (by omega))
  have hle := (totalDegree_le_of_dvd_of_isDomain (invariant_divides_det g hf hp hm h he) hn).trans
    (cone_det_degree g.F g.homogeneous)
  rw [(hp.pow _).totalDegree (pow_ne_zero _ h.ne_zero)] at hle
  exact Nat.le_of_mul_le_mul_right hle (by omega)

end DML.ProjectivePlane
