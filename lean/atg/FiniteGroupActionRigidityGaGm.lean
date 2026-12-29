import FiniteGroupActionRigidity

/-!
# Compatibility Re-export: `FiniteGroupActionRigidityGaGm`

The full open-orbit rigidity theorems on `𝔾_a²`, `𝔾_m²`, and `𝔾_a × 𝔾_m`
(`open_orbit_rigidity_ga2`, `open_orbit_rigidity_gm2`, `open_orbit_rigidity_gagm`,
`open_orbit_rigidity`, `open_orbit_rigidity_of_birat`) are proved and exported in
`FiniteGroupActionRigidity.lean`.
-/

namespace DML.PlaneModelsCover.FiniteGroupAction

theorem rigidityGaGm_open_orbit {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (ty : Group2Type) {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    (H : Set (Fin 2 → k))
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (hH_in : ∀ t ∈ H, InGroup2 (k := k) ty t)
    (hH_mul : ∀ s ∈ H, ∀ t ∈ H, group2Mul ty s t ∈ H)
    (χ : (Fin 2 → k) → (Fin 2 → k))
    (hχ_in : ∀ t ∈ H, InGroup2 (k := k) ty (χ t))
    (hequiv : ∀ (t : Fin 2 → k) (ht : t ∈ H),
      ratComp h (group2Trans ty t) (by exact isGroupTranslate_dom (group2Trans_isGroupTranslate ty (hH_in t ht))) =
      ratComp (group2Trans ty (χ t)) h hh) :
    IsGroupTranslateEndo h :=
  open_orbit_rigidity ty hh H hH hH_in hH_mul χ hχ_in hequiv

end DML.PlaneModelsCover.FiniteGroupAction
