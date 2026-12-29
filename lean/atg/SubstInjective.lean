module
public import ParameterForms
public import FormReduction

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
theorem subst_injective {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (g : PlaneForms f d) (hd : 0 < d) : Function.Injective g.subst := by
  classical
  apply (injective_iff_map_eq_zero g.subst).mpr
  intro p hp
  have hsum : (∑ j ∈ Finset.range (p.totalDegree+1),
      g.subst (homogeneousComponent j p)) = 0 := by
    simp only [← map_sum, sum_homogeneousComponent, hp]
  have hcomp (j : ℕ) : g.subst (homogeneousComponent j p) = 0 := by
    by_cases hj : j ≤ p.totalDegree
    · have hh := congrArg (homogeneousComponent (d*j)) hsum
      simp only [map_sum, map_zero] at hh
      have he (k : ℕ) :
          homogeneousComponent (d*j) (g.subst (homogeneousComponent k p)) =
            if j = k then g.subst (homogeneousComponent k p) else 0 := by
        rw [homogeneousComponent_of_mem
          (g.subst_degree (homogeneousComponent_isHomogeneous k p))]
        have : d*j = d*k ↔ j=k := ⟨fun h => Nat.eq_of_mul_eq_mul_left hd h, congrArg (d * ·)⟩
        simp only [this]
      simp only [he] at hh
      rw [Finset.sum_ite_eq] at hh
      simpa [hj] using hh
    · rw [homogeneousComponent_eq_zero j p (by omega), map_zero]
  have hz (j : ℕ) : homogeneousComponent j p = 0 := by
    by_contra hn
    exact FormPair.transformed_ne g hf (homogeneousComponent_isHomogeneous j p) hn (hcomp j)
  rw [← sum_homogeneousComponent p]
  simp only [hz, Finset.sum_const_zero]

end DML.ProjectivePlane
