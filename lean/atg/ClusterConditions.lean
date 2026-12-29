module

public import PlaneCluster
public import JetDivision
public import BlowupJet
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-! At a point of weight b impose vanishing of jets below mb. Linear
division extends the transform to the entire vector space, so later
conditions can be imposed without any independence assumption. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {V : AddValuation F (WithTop ℤ)}
open Module

variable {z : Fin 2 → F} {β A : ℕ} (T : Cluster K V z β A)
    (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)

include T hv

theorem Cluster.conditions (m : ℕ) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module K U) (_ : FiniteDimensional K U)
      (L : Poly K →ₗ[K] U), 2 * finrank K U = m^2 * β + m * A ∧
      ∀ P, L P = 0 → ↑((m*β : ℕ) : ℤ) ≤ V (aeval z P) := by
  classical
  induction T with
  | stop z h =>
    refine ⟨Fin 0 → K,inferInstance,inferInstance,inferInstance,0,?_,?_⟩
    · simp
    · intro P _
      simpa using chart_nonnegative hv h P
  | @step z w β A b g e he hd hz hb tail ih =>
    obtain ⟨U,_,_,_,L,hr,hL⟩ := ih
    obtain ⟨D,hD⟩ := linear_division (aeval g : Poly K →ₐ[K] Poly K).toLinearMap
      (pow_ne_zero (m*b) he)
    refine ⟨(Triangle (m*b) → K) × U,inferInstance,inferInstance,inferInstance,
      (jet K (m*b)).prod (L.comp D),?_,?_⟩
    · rw [finrank_prod,finrank_pi,mul_add,triangle_card,hr]
      ring
    intro P h
    have h₀ : jet K (m*b) P = 0 := congrArg Prod.fst h
    have h₁ : L (D P) = 0 := congrArg Prod.snd h
    apply chart_transform g e hz hb m P (D P) _ (hL _ h₁)
    apply hD
    have he' : ![g 0,g 1] = g := by funext i; fin_cases i <;> rfl
    have hdiv := eval_pow_dvd_of_jet _ P h₀ _ _ e (hd 0) (hd 1)
    rw [he'] at hdiv
    exact hdiv

theorem Cluster.plane_conditions (m k : ℕ) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module K U) (_ : FiniteDimensional K U)
      (L : (Triangle (k+1) → K) →ₗ[K] U), 2 * finrank K U = m^2 * β + m * A ∧
      ∀ p, L p = 0 → ↑((m*β : ℕ) : ℤ) ≤ V (aeval z (assemble K (k+1) p)) := by
  obtain ⟨U,_,_,_,L,h,hL⟩ := T.conditions hv m
  exact ⟨U,inferInstance,inferInstance,inferInstance,L.comp (assemble K (k+1)),h,
    fun p => hL _⟩

end DML.Eigen
