module

public import LeftEigenform
public import PolynomialWeights
public import ExtremeWeight
public import ExtremeKernel
public import SingleWeight

/-! The pullback of a simple extreme left eigenform is a pure power.
This works for matrices with Jordan blocks as well. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open scoped Matrix

variable [IsAlgClosed K] [CharZero K] {f : space K ⟶ space K}
    [IsDominant f] {d : ℕ} (g : PlaneForms f d)
    (hf : f ≫ base K = base K) (hd : 0 < d)
    {M : Mat K} (hs : ∀ a : K, (shift M a)^3 ≠ 0) (h : Acts M (d:K) g.F)

include hf hd hs h

theorem spectral_power :
    ∃ (a : Triple K) (c : K), a ≠ 0 ∧ c ≠ 0 ∧
      g.subst (linForm a) = C c * (linForm a)^d := by
  obtain ⟨w,μ,hμ,hw,hdim⟩ := extreme_weight M hs
  obtain ⟨a,ha,hl,hspan⟩ := extreme_kernel M μ hμ hdim
  have hle (ν : K) (hv : IsValue M ν) : w ν ≤ w μ := by
    by_cases he : ν = μ
    · exact le_of_eq (congrArg w he)
    exact (hw ν hv he).le
  have hp := g.subst_degree (linForm_homogeneous a)
  rw [mul_one] at hp
  have hn : g.subst (linForm a) ≠ 0 := fun e =>
    linForm_ne_zero ha (subst_injective f hf g hd (e.trans (map_zero _).symm))
  have he := Acts.left_form g h hl
  have hsub (ν : K) (hne : ν ≠ μ) :
      Module.End.maxGenEigenspace M.toLin' ν ≤ annihilator (g.subst (linForm a)) := by
    intro x hx
    by_cases hz : x = 0
    · rw [hz]; exact zero_mem _
    exact extreme_annihilator M w μ hle hd hp he (hw ν (isValue_of_generalized hx hz) hne) hx
  obtain ⟨c,hc,heq⟩ := single_weight a ha hp hn (hspan _ hsub)
  exact ⟨a,c,ha,hc,heq⟩

theorem spectral_invariant : InvariantCurve f := by
  obtain ⟨a,c,ha,hc,he⟩ := spectral_power g hf hd hs h
  exact g.invariant_of_power hf Nat.one_pos (linForm_homogeneous a)
    (linForm_ne_zero ha) hd hc he

end DML.ProjectivePlane
