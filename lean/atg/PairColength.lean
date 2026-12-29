module
public import PlaneHilbert
public import WeightChart
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

private def mulDegree {K : Type} [Field K] (P : Poly K) {e : ℕ}
    (hP : P.totalDegree ≤ e) (n : ℕ) :
    ↥(planeDegreeLE K n) →ₗ[K] ↥(planeDegreeLE K (n+e)) where
  toFun A := ⟨P * A.val, (totalDegree_mul _ _).trans (by
    change P.totalDegree + A.val.totalDegree ≤ n+e
    have ha : A.val.totalDegree ≤ n := A.property
    omega)⟩
  map_add' A B := Subtype.ext (mul_add ..)
  map_smul' c A := Subtype.ext (by simp [smul_eq_C_mul, mul_left_comm])

private def qDegree {K : Type} [Field K] (I : Ideal (Poly K)) (n : ℕ) :
    ↥(planeDegreeLE K n) →ₗ[K] (Poly K ⧸ I) :=
  (I.mkQ.restrictScalars K).comp (planeDegreeLE K n).subtype

set_option backward.isDefEq.respectTransparency false in
private theorem quotient_piece_bound {K : Type} [Field K]
    (P Q : Poly K) (e : ℕ) (hP : P ≠ 0) (_hQ : Q ≠ 0)
    (hdP : P.totalDegree = e) (hdQ : Q.totalDegree = e) (h : IsRelPrime P Q) (n : ℕ) :
    Module.finrank K ↥(qDegree (Ideal.span {P,Q}) (n+e+e)).range ≤ e^2 := by
  classical
  let I : Ideal (Poly K) := Ideal.span {P,Q}
  let p := mulDegree P hdP.le (n+e)
  let q := mulDegree Q hdQ.le (n+e)
  let f : (↥(planeDegreeLE K (n+e)) × ↥(planeDegreeLE K (n+e))) →ₗ[K]
      ↥(planeDegreeLE K (n+e+e)) := p.comp (LinearMap.fst ..) + q.comp (LinearMap.snd ..)
  let g : ↥(planeDegreeLE K n) →ₗ[K]
      (↥(planeDegreeLE K (n+e)) × ↥(planeDegreeLE K (n+e))) :=
    (-(mulDegree Q hdQ.le n)).prod (mulDegree P hdP.le n)
  have hker : f.ker ≤ g.range := by
    rintro ⟨A,B⟩ hab
    have hab' : P * A.val + Q * B.val = 0 := congrArg Subtype.val hab
    have hd : P ∣ Q * B.val := by
      refine ⟨-A.val, ?_⟩
      rw [mul_neg]
      linear_combination hab'
    obtain ⟨C,hC⟩ := h.dvd_of_dvd_mul_left hd
    have hCn : C.totalDegree ≤ n := by
      by_cases hc : C = 0
      · simp [hc]
      have hb : B.val.totalDegree ≤ n+e := B.property
      rw [hC, totalDegree_mul_of_isDomain hP hc, hdP] at hb
      omega
    have hA : A.val = -(Q*C) := by
      apply (mul_left_cancel₀ hP)
      rw [mul_neg]
      rw [hC] at hab'
      linear_combination hab'
    refine ⟨⟨C,hCn⟩, ?_⟩
    apply Prod.ext
    · exact Subtype.ext (by change -(Q*C) = A.val; exact hA.symm)
    · exact Subtype.ext (by change P*C = B.val; exact hC.symm)
  have hfr : f.range ≤ (qDegree I (n+e+e)).ker := by
    rintro _ ⟨⟨A,B⟩,rfl⟩
    change (Ideal.Quotient.mk I) (P*A.val + Q*B.val) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (by simp)))
      (I.mul_mem_right _ (Ideal.subset_span (by simp)))
  have hk := (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le g)
  have hr := Submodule.finrank_mono hfr
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker (qDegree I (n+e+e))
  rw [Module.finrank_prod] at h1
  have h3 := plane_totalDegree_finrank_mul_two K n
  have h4 := plane_totalDegree_finrank_mul_two K (n+e)
  have h5 := plane_totalDegree_finrank_mul_two K (n+e+e)
  change Module.finrank K ↥(qDegree I (n+e+e)).range ≤ _
  nlinarith

set_option backward.isDefEq.respectTransparency false in
theorem pair_colength {K : Type} [Field K] (P Q : Poly K) (e : ℕ)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdP : P.totalDegree = e) (hdQ : Q.totalDegree = e)
    (h : IsRelPrime P Q) :
    let I := Ideal.span {P,Q}
    Module.Finite K (Poly K ⧸ I) ∧ Module.finrank K (Poly K ⧸ I) ≤ e^2 := by
  classical
  let I : Ideal (Poly K) := Ideal.span {P,Q}
  let S (n : ℕ) := (qDegree I (n+e+e)).range
  have hb (n : ℕ) : Module.finrank K ↥(S n) ≤ e^2 :=
    quotient_piece_bound P Q e hP hQ hdP hdQ h n
  have hmono : Monotone S := by
    intro n m hnm _ hx
    obtain ⟨p,rfl⟩ := hx
    exact ⟨⟨p.val, (show p.val.totalDegree ≤ n+e+e from p.property).trans (by omega)⟩, rfl⟩
  let dims := Set.range (fun n => Module.finrank K ↥(S n))
  have hdims : BddAbove dims := ⟨e^2, by rintro _ ⟨n,rfl⟩; exact hb n⟩
  obtain ⟨N,hN⟩ : ∃ N, Module.finrank K ↥(S N) = sSup dims :=
    Nat.sSup_mem (show dims.Nonempty from ⟨_,0,rfl⟩) hdims
  have hfin (n : ℕ) : Module.Finite K ↥(S n) := inferInstance
  have hS (n : ℕ) (hn : N ≤ n) : S N = S n := by
    let _ := hfin n
    apply Submodule.eq_of_le_of_finrank_le (hmono hn)
    rw [hN]
    exact le_csSup hdims ⟨n,rfl⟩
  have hsur : Function.Surjective (S N).subtype := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    let n := max N p.totalDegree
    have hm : (Ideal.Quotient.mk I) p ∈ S n :=
      ⟨⟨p, (show p.totalDegree ≤ n+e+e by dsimp [n]; omega)⟩, rfl⟩
    rw [← hS n (le_max_left ..)] at hm
    exact ⟨⟨_,hm⟩,rfl⟩
  let _ := hfin N
  let _ : Module.Finite K (Poly K ⧸ I) := Module.Finite.of_surjective (S N).subtype hsur
  refine ⟨inferInstance, ?_⟩
  exact (LinearMap.finrank_le_finrank_of_surjective hsur).trans (hb N)

end DML.Eigen
