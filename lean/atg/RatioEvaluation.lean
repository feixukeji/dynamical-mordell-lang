module

public import IntegralRatios
public import LocalIntegral

/-! Uniform local estimates on the standard patches of a generating system. -/
@[expose] public noncomputable section
namespace DML.Specialization
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {H : X.Line} {s t : X.Raw}

def evalLocal (p : X.pt E) : X.fnLocal p.support →+* E :=
  p.evalOs.comp (X.toFnEquiv p.support).symm.toRingHom

theorem evalLocal_toFn (p : X.pt E) (a : X.Os p.support) :
    evalLocal p ⟨X.toFn p.support a,X.toFn_mem _ a⟩ = p.evalOs a := by
  change p.evalOs ((X.toFnEquiv p.support).symm (X.toFnEquiv p.support a)) = _
  rw [RingEquiv.symm_apply_apply]

theorem evalLocal_base (π : X ⟶ Sp K) (p : X.pt E)
    (hp : p.hom ≫ π = Sp.map (algebraMap K E)) (c : K) :
    evalLocal p ⟨π.spFn c,π.spFn_mem p.support c⟩ = algebraMap K E c := by
  have h := evalLocal_toFn p (π.spOs p.support c)
  simp only [Scheme.Hom.toFn_spOs] at h
  rw [h]
  change p.eval (π.spCoord c) = _
  rw [π.eval_spCoord,show π.pt p = Sp.pt (algebraMap K E) from Scheme.pt.ext hp,Sp.toRingHom_pt]

theorem evalLocal_ratio (p : X.pt E) (ht : H.Reg t) (hs : H.Reg s)
    (hn : p.eval s ≠ 0) :
    ∃ h : ratio t s ∈ X.fnLocal p.support,
      evalLocal p ⟨ratio t s,h⟩ = p.eval t / p.eval s := by
  have hu : IsUnit (s p.support) :=
    not_not.mp (fun h => hn ((p.eval_eq_zero_iff _).mpr h))
  obtain ⟨a,ha,he⟩ := ratio_local (ht p.support) (hs p.support) hu
  rw [← ha]
  refine ⟨X.toFn_mem _ a,?_⟩
  rw [evalLocal_toFn,eq_div_iff hn]
  exact (map_mul p.evalOs a (s p.support)).symm.trans (congrArg p.evalOs he)

theorem local_section {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (g : Geometric K E L) (π : X ⟶ Sp K) [IsProper π] {n : ℕ}
    {v : Fin n → X.Raw} (hv : H.Generates v) (ht : H.Reg t) (k : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      p.eval (v k) ≠ 0 → g.Local (fun j => p.eval (v j) / p.eval (v k))
        (p.eval t / p.eval (v k)) C := by
  let := π.spFn.toAlgebra
  let z := fun j => ratio (v j) (v k)
  obtain ⟨C,hC,h⟩ := g.controlled_integral (z := z) (integral_ratio π hv ht k)
  refine ⟨C,hC,?_⟩
  intro p hp hn
  choose hm he using fun j => evalLocal_ratio p (hv.reg j) (hv.reg k) hn
  obtain ⟨ht',ht''⟩ := evalLocal_ratio p ht (hv.reg k) hn
  have hR : ∀ a ∈ Algebra.adjoin K (range z), a ∈ X.fnLocal p.support := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact hm j
    | algebraMap c => exact π.spFn_mem p.support c
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  have hb := h _ (evalLocal p) hR (evalLocal_base π p hp) ht'
  rw [ht''] at hb
  exact (show (fun j => evalLocal p ⟨z j,hm j⟩) = _ from funext he) ▸ hb

end DML.Specialization
