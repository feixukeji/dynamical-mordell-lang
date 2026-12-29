module

public import SpectrumTransport

/-! Once the multiplier equals the degree, subtracting any scalar
matrix preserves the transport law by Euler's identity. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open scoped Matrix

def shift (M : Mat K) (a : K) : Mat K := M - a • (1 : Mat K)

theorem row_shift (M : Mat K) (a : K) (i : Fin 3) :
    rowField (shift M a) i = rowField M i - C a * X i := by
  classical
  simp only [shift,rowField,linForm,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  simp [Ne.symm hj]

theorem dir_shift (M : Mat K) (a : K) {P : Form K} {m : ℕ} (hp : P.IsHomogeneous m) :
    dir (rowField (shift M a)) P = dir (rowField M) P - C a * (m:Form K) * P := by
  simp only [dir,row_shift,sub_mul,Finset.sum_sub_distrib]
  have h := hp.sum_X_mul_pderiv
  rw [nsmul_eq_mul] at h
  simp_rw [mul_assoc,← Finset.mul_sum,h]

theorem Acts.shifted (M : Mat K) (a : K) {d : ℕ} {F : Fin 3 → Form K}
    (hF : ∀ i, (F i).IsHomogeneous d) (h : Acts M (d:K) F) :
    Acts (shift M a) (d:K) F := by
  intro i
  have e (L : Mat K) : aeval F (rowField L i) = ∑ j, C (L i j) * F j := by
    simp [rowField,linForm]
  rw [dir_shift M a (hF i),h,← e,← e,row_shift,map_sub,map_mul,aeval_C,algebraMap_eq,aeval_X,
    map_natCast]
  ring

theorem nonscalar_shift [CharZero K] {M : Mat K} (hn : M ≠ 0)
    {P : Form K} {m : ℕ} (hp : P.IsHomogeneous m) (hP : P ≠ 0) (hm : 0 < m)
    (h : dir (rowField M) P = 0) (a : K) : shift M a ≠ 0 := by
  intro he
  have ha : a ≠ 0 := by
    intro e
    simp [shift,e,hn] at he
  have hz := dir_shift M a hp
  rw [he,h] at hz
  have h₀ : dir (rowField (0 : Mat K)) P = 0 := by simp [dir,rowField,linForm]
  rw [h₀,zero_sub,eq_comm,neg_eq_zero] at hz
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha)
    (Nat.cast_ne_zero.mpr hm.ne')) hP hz

end DML.ProjectivePlane
