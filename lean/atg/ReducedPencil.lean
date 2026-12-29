module

public import NormalizedIdentity
public import FormReduction
public import CommonPlaneFinite

/-! Removing the common divisor of the pencil and checking that
pullback by the finite plane map introduces no new common divisor. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

variable [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ}
    {p : space K} {u : Axes K}

theorem Parameter.reduced_forms (t : Parameter f) (hc : u.Centered p) :
    ∃ w : FormPair t.r, IsRelPrime w.A w.B := by
  obtain ⟨v⟩ := t.forms hc
  obtain ⟨m,k,A,B,H,_,ha,hb,hh,hr,ea,eb⟩ :=
    form_reduction v.n _ _ v.ha v.hb v.ha₀ v.hb₀
  have hn := left_ne_zero_of_mul (ea.symm.trans_ne v.ha₀)
  have e := v.ratio
  rw [ea,eb,map_mul,map_mul,mul_div_mul_left _ _ (formValue_ne hh hn)] at e
  exact ⟨⟨m,A,B,ha,hb,right_ne_zero_of_mul (ea.symm.trans_ne v.ha₀),
    right_ne_zero_of_mul (eb.symm.trans_ne v.hb₀),e⟩,hr⟩

omit [IsAlgClosed K] [CharZero K] in
theorem form_zero_mul (P Q : Form K) : zeroSet P ⊆ zeroSet (P * Q) := by
  intro z hz hu
  rw [map_mul,Pi.mul_apply] at hu
  exact hz (IsUnit.mul_iff.mp hu).1

theorem coprime_of_finite {A B : Form K} {m : ℕ} (ha : A.IsHomogeneous m)
    (hb : B.IsHomogeneous m) (ha₀ : A ≠ 0) (hb₀ : B ≠ 0)
    (hfin : (zeroSet A ∩ zeroSet B).Finite) : IsRelPrime A B := by
  obtain ⟨n,k,P,Q,H,_,_,_,hh,hrel,ea,eb⟩ := form_reduction m A B ha hb ha₀ hb₀
  have hn := left_ne_zero_of_mul (ea.symm.trans_ne ha₀)
  have hk : k = 0 := by
    by_contra h
    apply zeroSet_infinite (Nat.pos_of_ne_zero h) H hh hn
    apply hfin.subset
    rw [ea,eb]
    exact subset_inter (form_zero_mul H P) (form_zero_mul H Q)
  subst k
  have e := homogeneous_constant hh
  have hu : IsUnit H := by
    rw [e]
    exact (isUnit_iff_ne_zero.mpr (show H.coeff 0 ≠ 0 from
      fun h => hn (e.trans (by rw [h,map_zero])))).map C
  intro r hr hs
  rw [ea,hu.dvd_mul_left] at hr
  rw [eb,hu.dvd_mul_left] at hs
  exact hrel hr hs

theorem PlaneForms.coprime [IsFinite f] (g : PlaneForms f d) (hf : f ≫ base K = base K)
    {A B : Form K} {m : ℕ} (ha : A.IsHomogeneous m) (hb : B.IsHomogeneous m)
    (ha₀ : A ≠ 0) (hb₀ : B ≠ 0) (hrel : IsRelPrime A B) :
    IsRelPrime (g.subst A) (g.subst B) := by
  apply coprime_of_finite (g.subst_degree ha) (g.subst_degree hb)
    (FormPair.transformed_ne g hf ha ha₀) (FormPair.transformed_ne g hf hb hb₀)
  rw [g.preimage_form hf ha,g.preimage_form hf hb,← Set.preimage_inter]
  exact f.finite_preimage (common_plane_finite _ _ ha hb ha₀ hb₀ hrel)

end DML.ProjectivePlane
