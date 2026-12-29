module

public import ParameterForms
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Two reduced presentations of a homogeneous rational function
agree up to a single nonzero constant. In particular the degrees agree. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

theorem homogeneous_constant {P : Form K} (hp : P.IsHomogeneous 0) :
    P = C (P.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp.totalDegree_le)

theorem parameter_degree_pos {f : space K ⟶ space K} [IsDominant f]
    (t : Parameter f) (w : FormPair t.r) : 0 < w.n := by
  by_contra! h
  have h₀ := Nat.eq_zero_of_le_zero h
  have ha := homogeneous_constant (h₀ ▸ w.ha)
  have hb := homogeneous_constant (h₀ ▸ w.hb)
  apply t.nonconstant (w.A.coeff 0 / w.B.coeff 0)
  calc
    t.r = _ := w.ratio
    _ = _ := by rw [map_div₀,← formValue_C,← formValue_C,← ha,← hb]

theorem normalized_identity {A B P Q : Form K} {m n : ℕ}
    (ha : A.IsHomogeneous m) (hp : P.IsHomogeneous n) (ha₀ : A ≠ 0) (hp₀ : P ≠ 0)
    (hab : IsRelPrime A B) (hpq : IsRelPrime P Q) (he : A * Q = B * P) :
    m = n ∧ ∃ c : K, c ≠ 0 ∧ A = C c * P ∧ B = C c * Q := by
  have h₁ : A ∣ P := hab.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right ..)
  have h₂ : P ∣ A := hpq.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left ..)
  obtain ⟨v,hv⟩ := associated_of_dvd_dvd h₂ h₁
  obtain ⟨c,hc,hvc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  have ea : A = C c * P := by rw [← hvc,mul_comm]; exact hv.symm
  have ea' : A.IsHomogeneous n := ea.symm ▸ hp.C_mul c
  refine ⟨ha.inj_right ea' ha₀,c,hc.ne_zero,ea,?_⟩
  apply mul_left_cancel₀ hp₀
  rw [mul_comm P B,← he,ea]
  ring

open TopologicalSpace

theorem zeroSet_infinite [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 0 < n)
    (P : Form K) (hp : P.IsHomogeneous n) (hP : P ≠ 0) :
    (zeroSet P).Infinite := by
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  have hs : PSpace.poly P ≠ 0 := fun e =>
    hP (poly_injective_homogeneous hp (isHomogeneous_zero _ _ _) (e.trans (map_zero _).symm))
  obtain ⟨hc,_,_,x,hx,hz⟩ := section_zero_curve hn _ (PSpace.reg_poly hp) hs
  intro h
  have hcl : IsClosed (zeroSet P ∩ closedPoints (space K)) := by
    rw [← Set.biUnion_of_singleton (zeroSet P ∩ closedPoints (space K))]
    exact (h.inter_of_left _).isClosed_biUnion fun _ h => h.2
  change IsClosed (zeroSet P) at hc
  have he := JacobsonSpace.closure_inter_closedPoints_eq_closure hc.isLocallyClosed
  rw [hcl.closure_eq,hc.closure_eq] at he
  have hh := height_zero_of_closed (show IsClosed {x} from (he.ge hz).2)
  exact one_ne_zero (hx.symm.trans hh)

end DML.ProjectivePlane
