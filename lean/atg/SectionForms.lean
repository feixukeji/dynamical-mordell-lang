module

public import PlaneForms
public import SectionChart
public import HyperplaneDivision

/-! Clear the temporary power of a coordinate introduced on an affine
chart. Vanishing along the omitted hyperplane removes it one factor
at a time, so no degree inflation remains. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

variable [IsAlgClosed K] [CharZero K] {p : space K} {u : Axes K}

theorem section_form (hc : u.Centered p) (d : ℕ) (s : (space K).Raw)
    (hs : (hyperplane K ^ d).Reg s) :
    ∃ P : Form K, P.IsHomogeneous d ∧ PSpace.poly P = s := by
  obtain ⟨k,P,hP,he⟩ := section_chart u.i d s hs
  induction k generalizing P with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact ⟨P,hP,he⟩
  | succ k ih =>
    obtain ⟨Q,hQ,hPQ⟩ := divide_on_hyperplane (n := d+k) u.i P hP (by
      intro z hz
      rw [he,pow_succ',mul_assoc,Pi.mul_apply]
      exact fun h => hz (IsUnit.mul_iff.mp h).1)
    refine ih Q hQ ?_
    have hreg : (hyperplane K ^ (d+k)).Reg (coord K u.i ^ k * s) := by
      rw [pow_add,mul_comm]
      exact ((PSpace.reg_relX (Sp K) u.i).pow k).mul hs
    apply (PSpace.reg_poly hQ).eq_of_atGen_eq hreg
    rw [hPQ,map_mul,PSpace.poly_X,pow_succ',mul_assoc] at he
    have h := congrArg (space K).atGen he
    rw [map_mul,map_mul] at h
    exact mul_left_cancel₀ hc.gen_ne h

theorem forms_of_polarization (hc : u.Centered p) (f : space K ⟶ space K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    Nonempty (PlaneForms f d) := by
  obtain ⟨w,hw⟩ := hp
  have hs (i : Fin 3) : (hyperplane K ^ d).Reg ((show (space K).Raw from w.val) * f.rawMap (coord K i)) := by
    rw [← hw,LineBundle.reg_principal_mul]
    exact (PSpace.reg_relX (Sp K) i).pull _
  choose F hF h using fun i => section_form hc d _ (hs i)
  exact ⟨⟨F,w,hF,h⟩⟩

theorem exists_planeForms (f : space K ⟶ space K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    Nonempty (PlaneForms f d) := by
  have := IsProjective.isProper (base K)
  have := QuasiCompact.compactSpace_of_compactSpace (base K)
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := space K))
  obtain ⟨v,hv⟩ := Axes.exists_centered x hx
  exact forms_of_polarization hv f hp

end DML.ProjectivePlane
