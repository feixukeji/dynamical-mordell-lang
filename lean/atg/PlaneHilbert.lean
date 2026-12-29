module
public import BlowupJet
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

def planeDegreeLE (K : Type) [Field K] (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) where
  carrier := {p | p.totalDegree ≤ n}
  zero_mem' := by simp
  add_mem' := fun hp hq => (totalDegree_add _ _).trans (max_le hp hq)
  smul_mem' := fun c _ hp => (totalDegree_smul_le c _).trans hp

private theorem sum_two (d : Fin 2 →₀ ℕ) :
    d.sum (fun _ n => n) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def degreeJet (K : Type) [Field K] (n : ℕ) :
    ↥(planeDegreeLE K n) →ₗ[K] (Triangle (n+1) → K) :=
  (jet K (n+1)).comp (planeDegreeLE K n).subtype

private theorem degreeJet_injective (K : Type) [Field K] (n : ℕ) :
    Function.Injective (degreeJet K n) := by
  classical
  intro P Q h
  apply Subtype.ext
  ext d
  by_cases hd : d 0 + d 1 ≤ n
  · have h0 : d 0 < n+1 := by omega
    have h1 : d 1 < (n+1) - d 0 := by omega
    let t : Triangle (n+1) := ⟨⟨d 0,h0⟩,⟨d 1,h1⟩⟩
    have he : triangleExponent t = d := by
      ext i
      fin_cases i <;> simp [triangleExponent, t, Finsupp.add_apply]
    have hh := congrFun h t
    change P.val.coeff (triangleExponent t) = Q.val.coeff (triangleExponent t) at hh
    rwa [he] at hh
  · have hdeg : n < d.sum (fun _ e => e) := by rw [sum_two]; omega
    have hp : P.val.totalDegree ≤ n := P.property
    have hq : Q.val.totalDegree ≤ n := Q.property
    have hp' : P.val.coeff d = 0 := coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hdeg)
    have hq' : Q.val.coeff d = 0 := coeff_eq_zero_of_totalDegree_lt (hq.trans_lt hdeg)
    rw [hp', hq']

instance planeDegreeLE_finite (K : Type) [Field K] (n : ℕ) :
    Module.Finite K ↥(planeDegreeLE K n) :=
  Module.Finite.of_injective (degreeJet K n) (degreeJet_injective K n)

theorem plane_totalDegree_finrank_mul_two (K : Type) [Field K] (n : ℕ) :
    2 * Module.finrank K ↥(planeDegreeLE K n) = (n+1)*(n+2) := by
  classical
  let f : (Triangle (n+1) → K) →ₗ[K] ↥(planeDegreeLE K n) :=
    (assemble K (n+1)).codRestrict (planeDegreeLE K n) (fun p => by
      change (assemble K (n+1) p).totalDegree ≤ n
      simpa using assemble_totalDegree K (n+1) p)
  have hf : Function.Injective f := fun p q h =>
    assemble_injective K (n+1) (congrArg Subtype.val h)
  have hlo := LinearMap.finrank_le_finrank_of_injective hf
  have hhi := LinearMap.finrank_le_finrank_of_injective (degreeJet_injective K n)
  rw [Module.finrank_pi] at hlo hhi
  have he : Module.finrank K ↥(planeDegreeLE K n) = Fintype.card (Triangle (n+1)) :=
    hhi.antisymm hlo
  rw [he, triangle_card]

theorem exists_totalDegree_bound {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (L : W →ₗ[K] MvPolynomial (Fin 2) K) :
    ∃ n : ℕ, ∀ x : W, (L x).totalDegree ≤ n := by
  classical
  let b := Module.finBasis K W
  let n := Finset.univ.sup (fun i => (L (b i)).totalDegree)
  have h : (⊤ : Submodule K W) ≤ (planeDegreeLE K n).comap L := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Finset.le_sup (f := fun i => (L (b i)).totalDegree) (Finset.mem_univ i)
  exact ⟨n, fun x => h (Submodule.mem_top : x ∈ (⊤ : Submodule K W))⟩

end DML.Eigen
