module

public import VectorCenter
public import DirectionTransport

/-! Stalk coordinates at the projective point determined by a
nonzero constant direction. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open IsLocalRing

theorem vector_germ {v : Fin 3 → K} (hv : v ≠ 0) {p : space K}
    (h : ∀ a : Fin 3 → K, ¬ IsUnit (linearSection a p) ↔ ∑ i, a i * v i = 0) :
    ∃ s : (space K).Os p, ∀ j,
      coord K j p - s * (base K).spOs p (v j) ∈ maximalIdeal ((space K).Os p) := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  refine ⟨coord K i p * (base K).spOs p ((v i)⁻¹),fun j => ?_⟩
  let a : Fin 3 → K := Pi.single j 1 - (v j / v i) • Pi.single i 1
  have ha : ∑ k, a k * v k = 0 := by
    simp [a,Pi.single_apply,ite_mul,sub_mul,Finset.sum_sub_distrib,div_mul_cancel₀ _ hi]
  have he := (h a).mpr ha
  have eq : linearSection a p = coord K j p -
      coord K i p * (base K).spOs p ((v i)⁻¹) * (base K).spOs p (v j) := by
    rw [linearSection,combination_stalk]
    have hs (t : Fin 3) :
        ∑ k, (base K).spOs p ((Pi.single t (1:K) : Fin 3 → K) k) * PSpace.relX (Sp K) k p =
          coord K t p := by
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
      · simp [coord]
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk,map_zero,zero_mul]
    simp only [a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,sub_mul,
      Finset.sum_sub_distrib, mul_assoc,← Finset.mul_sum,hs,div_eq_mul_inv]
    ring
  rw [eq] at he
  exact mem_nonunits_iff.mpr he

theorem stalk_polynomial (p : space K) (P : Form K) :
    letI := ((base K).spOs p).toAlgebra
    PSpace.poly P p = aeval (fun j => coord K j p) P := by
  let := ((base K).spOs p).toAlgebra
  induction P using MvPolynomial.induction_on with
  | C c => rw [PSpace.poly_C,aeval_C]; rfl
  | add a b ha hb => rw [map_add,Pi.add_apply,ha,hb,map_add]
  | mul_X a j h => rw [map_mul,Pi.mul_apply,h,map_mul,aeval_X,PSpace.poly_X]

variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}
theorem dir_sum {ι : Type} (D : Fin 3 → Form K) (s : Finset ι) (q : ι → Form K) :
    dir D (∑ j ∈ s, q j) = ∑ j ∈ s, dir D (q j) := by
  simp only [dir,map_sum,Finset.mul_sum]
  exact Finset.sum_comm

omit [IsDominant f] in
theorem constant_pull_dir (D : Fin 3 → Form K) {v : Fin 3 → K} {L : Form K}
    (hl : ∀ i, dir D (g.F i) = L * C (v i))
    (a : Fin 3 → K) (hv : ∑ i, a i * v i = 0) :
    dir D (g.subst (linForm a)) = 0 := by
  rw [linForm,map_sum,dir_sum]
  have he (i) : dir D (g.subst (C (a i) * X i)) = L * C (a i * v i) := by
    rw [map_mul,PlaneForms.subst,aeval_C,algebraMap_eq,aeval_X,dir_mul,dir_C,hl,map_mul]
    ring
  simp only [he]
  rw [← Finset.mul_sum,← map_sum,hv,map_zero,mul_zero]

end DML.ProjectivePlane
