module

public import PlaneGeometry

/-! The coordinate sections are independent and a linear equation can pass through two points. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [IsAlgClosed K]

private def point (p : space K) (hp : IsClosed {p}) : (space K).pt K :=
  ⟨pointOfClosedPoint (base K) p hp⟩

private theorem point_support (p : space K) (hp : IsClosed {p}) :
    (point p hp).support = p := by
  exact pointOfClosedPoint_apply (base K) p hp _

private theorem point_over (p : space K) (hp : IsClosed {p}) :
    (point p hp).hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp _ _ _

set_option maxHeartbeats 2000000 in
omit [IsAlgClosed K] in
theorem combo_nonzero (c : Fin 3 → K) (hc : c ≠ 0) :
    DML.Equations.combination (base K) (PSpace.relX (Sp K)) c ≠ 0 := by
  classical
  intro h
  apply hc
  funext i
  let v : Fin 3 → K := Pi.single i 1
  have hv : PSpace.Unimod v := PSpace.unimod_of_isUnit (i := i) (by simp [v])
  let a := PSpace.relPtLift (Sp.pt (RingHom.id K)) (PSpace.ofVec v hv)
  have h₁ : PSpace.Rep (PSpace.relPt a) v := by
    simpa [a] using PSpace.rep_ofVec v hv
  have h₂ : PSpace.Rep (PSpace.relPt a) (fun j => a.val.eval (PSpace.relX (Sp K) j)) :=
    (PSpace.hasCoords_relX (Sp K)).rep a.val
  obtain ⟨u, hu⟩ := h₁.exists_unit_smul h₂
  have he : a.val.hom ≫ base K = 𝟙 _ := by
    have h := congrArg Scheme.pt.hom a.property
    change a.val.hom ≫ base K = Sp.map (RingHom.id K) at h
    simpa using h
  have hsum := DML.Equations.evaluate (base K) (PSpace.relX (Sp K)) c a.val he
  rw [h, map_zero] at hsum
  have hh : ∑ j, c j * (u • v) j = 0 := by rw [hu]; exact hsum.symm
  change c i = 0
  have hi : c i * (u : K) = 0 := by
    simpa [v, Pi.single_apply, mul_ite, Units.smul_def, smul_eq_mul, mul_comm] using hh
  exact (mul_eq_zero.mp hi).resolve_right u.ne_zero

theorem exists_hyperplane_through (p q : space K) (hp : IsClosed {p})
    (hq : IsClosed {q}) :
    ∃ s : (space K).Raw, (hyperplane K).Reg s ∧ s ≠ 0 ∧
      ¬ IsUnit (s p) ∧ ¬ IsUnit (s q) := by
  classical
  let a := point p hp
  let b := point q hq
  let v := PSpace.relX (Sp K) (ι := Fin 3)
  let A : Fin 2 → Fin 3 → K := ![fun i => a.eval (v i), fun i => b.eval (v i)]
  obtain ⟨c, hc, hs⟩ := DML.Equations.dependent (by decide : 2 < 3) A
  let s := DML.Equations.combination (base K) v c
  have ha : a.eval s = 0 := by
    rw [show s = _ from rfl, DML.Equations.evaluate _ _ _ _ (point_over p hp)]
    exact hs 0
  have hb : b.eval s = 0 := by
    rw [show s = _ from rfl, DML.Equations.evaluate _ _ _ _ (point_over q hq)]
    exact hs 1
  refine ⟨s, DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _, combo_nonzero c hc, ?_, ?_⟩
  · rw [Scheme.pt.eval_eq_zero_iff] at ha
    change s a.support ∈ maximalIdeal ((space K).Os a.support) at ha
    rw [point_support] at ha
    exact mem_nonunits_iff.mp ha
  · rw [Scheme.pt.eval_eq_zero_iff] at hb
    change s b.support ∈ maximalIdeal ((space K).Os b.support) at hb
    rw [point_support] at hb
    exact mem_nonunits_iff.mp hb

end DML.ProjectivePlane
