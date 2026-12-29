module

public import TerminalJacobian
public import ChartInjection
public import DerivationSeparation

/-! Dominance gives a nonzero determinant in the exceptional chart
in characteristic zero, independently of the ramification estimate. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
variable {x y : F} {D : Fin 2 → Derivation K F F}
    (E : DivisorChart K V x y) (hD : Partials D (x/y) y)
    {φ : F →ₐ[K] F} {d : ℕ} (hd : 0 < d) (he : ∀ a, V (φ a) = d • V a)

include E in
theorem DivisorChart.partials : ∃ D : Fin 2 → Derivation K F F, Partials D (x/y) y := by
  obtain ⟨D,h⟩ := field_partials ![x/y,y] (chart_injective V _ _ E.hy E.direction) E.generates
  refine ⟨D,?_⟩
  constructor
  · simpa using h 0 0
  · simpa using h 0 1
  · simpa using h 1 0
  · simpa using h 1 1

theorem jac_ne_zero [CharZero K] (φ : F →ₐ[K] F) {u t : F} (hD : Partials D u t)
    (a b : F) (hg : IntermediateField.adjoin K ({a,b} : Set F) = ⊤) :
    jac D (φ a) (φ b) ≠ 0 := by
  intro h
  let L := D 0 (φ a) • D 1 - D 1 (φ a) • D 0
  have hL : L = 0 := by
    apply derivation_separation φ ![a,b] hg
    · change L (φ a) = 0
      simp only [L,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
      ring
    · change L (φ b) = 0
      exact h
  have h₀ := DFunLike.congr_fun hL t
  have h₁ := DFunLike.congr_fun hL u
  simp [L,hD.dt,hD.et] at h₀
  simp [L,hD.du,hD.eu] at h₁
  let M := D 0 (φ b) • D 1 - D 1 (φ b) • D 0
  have hM : M = 0 := by
    apply derivation_separation φ ![a,b] hg
    · change M (φ a) = 0
      simp [M,h₀,h₁]
    · change M (φ b) = 0
      simp only [M,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
      ring
  have h₂ := DFunLike.congr_fun hM t
  simp [M,hD.dt,hD.et] at h₂
  have he := derivation_separation φ ![a,b] hg (D 0) h₀ h₂
  exact one_ne_zero (hD.du.symm.trans (DFunLike.congr_fun he u))

end DML.Eigen
