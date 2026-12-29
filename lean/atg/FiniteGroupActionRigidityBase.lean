import FiniteGroupActionRigidity

/-!
# Compatibility Re-export: `FiniteGroupActionRigidityBase`

The algebraic helper lemmas originally prototyped here (`extend_planePoly_eq_zero`,
`finite_index_preserves_zariski_dense`, `planeFunc_pderiv1_zero_of_add_inv`,
`planeFunc_lin_of_add_inv`, `planeFunc_pderiv0_zero_of_add_inv`,
`planeFunc_pderiv0_zero_of_mul_inv`, `univar_mul_hom_eq_zpow_direct`,
`rat_mul_hom_eq_monom`, `univar_add_mul_eq_monom`, etc.) are proved and exported by
`FiniteGroupActionHelpers`, `FiniteGroupActionUnivar`, `FiniteGroupActionUnivarAdd`,
`FiniteGroupActionPderivAdd`, and `FiniteGroupActionRigidity`.
-/

namespace DML.PlaneModelsCover.FiniteGroupAction

theorem rigidityBase_ext_planePoly {k : Type*} [Field k] [CharZero k]
    {H : Set (Fin 2 → k)}
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    {Q : PlanePoly k} (hvan : ∀ t ∈ H, MvPolynomial.eval t Q = 0) : Q = 0 :=
  poly_eq_zero_of_zariski_dense hH hvan

theorem rigidityBase_finite_index_dense {k : Type*} [Field k] [CharZero k]
    (ty : Group2Type) (H H₀ : Set (Fin 2 → k))
    (hH_dense : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (m : ℕ) (c : Fin m → (Fin 2 → k))
    (hc_in : ∀ i, c i ∈ H ∧ InGroup2 (k := k) ty (c i))
    (hcov : ∀ t ∈ H, ∃ i : Fin m, ∃ h ∈ H₀, t = group2Mul ty h (c i)) :
    ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H₀, MvPolynomial.eval t F ≠ 0 :=
  finite_index_preserves_zariski_dense ty H H₀ hH_dense m c hc_in hcov

theorem rigidityBase_extend_planePoly {k : Type*} [Field k] [CharZero k]
    {H H' : Set (Fin 2 → k)}
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ x ∈ H, MvPolynomial.eval x F ≠ 0)
    (hH' : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H', MvPolynomial.eval t F ≠ 0)
    (A : PlanePoly (PlanePoly k)) (B_x : ℕ)
    (hdeg : ∀ t : Fin 2 → k, (MvPolynomial.map (MvPolynomial.eval t) A).totalDegree ≤ B_x)
    (hvan : ∀ t ∈ H', ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval t) A) = 0) :
    ∀ t : Fin 2 → k, MvPolynomial.map (MvPolynomial.eval t) A = 0 :=
  extend_planePoly_eq_zero hH hH' A B_x hdeg hvan

end DML.PlaneModelsCover.FiniteGroupAction
