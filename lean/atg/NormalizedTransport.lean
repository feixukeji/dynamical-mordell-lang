import LinearObstruction
import ShiftDirection
import LinearFlow
import InvariantCurvePower

/-! The remaining field on the cone is not nilpotent even after
subtracting a scalar. On the sixth iterate its multiplier is precisely
the degree. These conclusions retain the original plane morphism. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}
open scoped Matrix

variable [IsAlgClosed K] [CharZero K]

theorem normalized_transport (hf : f ≫ base K = base K) (hd : 1 < d)
    (h : MatrixObstruction g) :
    ∃ (M : Mat K) (c : K), M ≠ 0 ∧ c ≠ 0 ∧ Acts M c g.F ∧
      c^6 = (d:K)^6 ∧ (∀ a : K, (shift M a)^3 ≠ 0) ∧
      ∃ w : PlaneForms (morphismIterate f 6) (d^6),
        Acts M (↑(d^6 : ℕ)) w.F := by
  obtain ⟨M,c,hn,hc,ha,T,hA,_,_⟩ := h
  have hM := linear_flow_nonzero g.F hd g.homogeneous (forms_base_free g) M c ha hn
  obtain ⟨w,hw⟩ := sixth_transport hf hd hM hc ha
  refine ⟨M,c,hn,hc,ha,sixth_multiplier hd hM hc ha,?_,w,hw⟩
  intro a
  have hne := nonscalar_shift hn T.w.ha T.w.ha₀ (parameter_degree_pos T.t T.w) hA a
  exact linear_flow_nonzero w.F (one_lt_pow₀ hd (by decide : (6:ℕ) ≠ 0)) w.homogeneous
    (forms_base_free w) (shift M a) _ (Acts.shifted M a w.homogeneous hw) hne

theorem normalized_obstruction [IsFinite f]
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} {u : Axes K} (hc : u.Centered p)
    (hfix : f p = p) (hv : EigenInput f u d) (hn : ¬ InvariantCurve f)
    (bad : ¬ FieldDML (base K) f hf) :
    ∃ (M : Mat K) (w : PlaneForms (morphismIterate f 6) (d^6)),
      (∀ a : K, (shift M a)^3 ≠ 0) ∧
      Acts M (↑(d^6 : ℕ)) w.F ∧ ¬ InvariantCurve (morphismIterate f 6) := by
  obtain ⟨G⟩ := forms_of_polarization hc f hp
  obtain ⟨M,_,_,_,_,_,hs,w,hw⟩ :=
    normalized_transport hf hd (linear_obstruction G hf hd hp hc hfix hv hn bad)
  exact ⟨M,w,hs,hw,fun h => hn (invariantCurve_of_iterate f 6 (by decide) h)⟩

end DML.ProjectivePlane
