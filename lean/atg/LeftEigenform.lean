module

public import LinearTransport
public import SubstInjective

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial Matrix
open scoped Matrix

variable {K : Type} [Field K]
open AlgebraicGeometry CategoryTheory

theorem linForm_ne_zero {a : Triple K} (ha : a ≠ 0) : linForm a ≠ 0 := by
  intro h
  apply ha
  funext i
  have he := eval_linForm a (Pi.single i 1)
  simpa [h,Pi.single_apply] using he.symm

variable {f : space K ⟶ space K} {d : ℕ} (g : PlaneForms f d)
    {M : Mat K} {c μ : K}

theorem Acts.pull_dir (h : Acts M c g.F) (P : Form K) :
    dir (rowField M) (g.subst P) = C c * g.subst (dir (rowField M) P) := by
  have hsub (k) : g.subst (rowField M k) = ∑ j, C (M k j) * g.F j := by
    simp only [rowField,linForm,PlaneForms.subst,map_sum,map_mul,aeval_C,algebraMap_eq,aeval_X]
  have hdir (k) : dir (rowField M) (g.F k) = C c * g.subst (rowField M k) :=
    (h k).trans (by rw [hsub])
  rw [PlaneForms.subst,dir_aeval]
  simp only [hdir]
  simp only [dir,PlaneForms.subst,map_sum,map_mul,Finset.mul_sum,mul_assoc]

theorem Acts.left_form [CharZero K] (h : Acts M c g.F) {a : Triple K}
    (hl : ∀ x : Triple K, (∑ i, a i * (M *ᵥ x) i) = μ * (∑ i, a i * x i)) :
    dir (rowField M) (g.subst (linForm a)) = C (c*μ) * g.subst (linForm a) := by
  have he : dir (rowField M) (linForm a) = C μ * linForm a := by
    apply MvPolynomial.funext
    intro x
    simp only [dir_linForm,map_sum,map_mul,eval_C,row_eval,eval_linForm,hl]
  rw [Acts.pull_dir g h,he]
  simp only [PlaneForms.subst,map_mul,aeval_C,algebraMap_eq,mul_assoc]

end DML.ProjectivePlane
