module

public import FormField
public import SectionCurve
public import PowerRigidity
import Mathlib.Tactic.LinearCombination

/-! The power identity obtained in the function field extends across
the line at infinity. Its homogeneous zero locus is a nonempty proper
totally invariant closed set containing a prime curve. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

def InvariantCurve (f : space K ⟶ space K) : Prop :=
  ∃ Z : Set (space K), IsClosed Z ∧ Z ≠ univ ∧ (⇑f) ⁻¹' Z = Z ∧
    ∃ x ∈ Z, Order.height x = 1

def zeroSet (P : Form K) : Set (space K) := {z | ¬ IsUnit (PSpace.poly P z)}

namespace PlaneForms
variable {f : space K ⟶ space K} {d : ℕ} (g : PlaneForms f d)
    {p : space K} {u : Axes K} (hc : u.Centered p)
    (hf : f ≫ base K = base K)

include hf

theorem preimage_form {P : Form K} {n : ℕ} (hp : P.IsHomogeneous n) :
    zeroSet (g.subst P) = (⇑f) ⁻¹' zeroSet P := by
  ext z
  change (¬ IsUnit (PSpace.poly (g.subst P) z)) ↔ ¬ IsUnit (PSpace.poly P (f z))
  rw [g.pull hf hp,Pi.mul_apply,IsUnit.mul_iff,f.isUnit_rawMap,
    and_iff_right ((g.unit.isUnit.pow n).apply z)]

variable [IsAlgClosed K] [CharZero K]

theorem invariant_of_power {P : Form K} {n : ℕ} (hn : 0 < n)
    (hp : P.IsHomogeneous n) (hne : P ≠ 0) (hd : 0 < d) {c : K} (hc : c ≠ 0)
    (he : g.subst P = C c * P^d) : InvariantCurve f := by
  have hs : PSpace.poly P ≠ 0 := fun e =>
    hne (poly_injective_homogeneous hp (isHomogeneous_zero _ _ _) (e.trans (map_zero _).symm))
  obtain ⟨hcl,_,hproper,z,hz,hz'⟩ := section_zero_curve hn _ (PSpace.reg_poly hp) hs
  refine ⟨zeroSet P,hcl,hproper,?_,z,hz',hz⟩
  rw [← g.preimage_form hf hp,he]
  ext t
  have hu := ((isUnit_iff_ne_zero.mpr hc).map (base K).spCoord).apply t
  change (¬ IsUnit (PSpace.poly _ t)) ↔ ¬ IsUnit (PSpace.poly P t)
  rw [map_mul,map_pow,PSpace.poly_C,Pi.mul_apply,Pi.pow_apply,IsUnit.mul_iff,
    and_iff_right hu,isUnit_pow_iff hd.ne']

variable [IsDominant f]

include hc in
theorem polynomial_power {P : Poly K} {c : K}
    (he : fieldPull f hf (aeval u.coords P) *
          (aeval u.coords (g.denominator u))^P.totalDegree =
          algebraMap K (space K).Fn c * (aeval u.coords P)^d) :
    g.subst (u.homogenize P P.totalDegree) = C c * u.homogenize P P.totalDegree ^ d := by
  have hh := u.homogenize_degree P le_rfl
  apply formValue_injective (g.subst_degree hh)
  · rw [Nat.mul_comm]
    exact (hh.pow d).C_mul c
  have e : formValue K (u.homogenize P P.totalDegree) = _ := lift_value hc P le_rfl
  rw [g.pull_homogenize hc hf P le_rfl,map_mul,formValue_C,map_pow,e,mul_pow,mul_pow]
  rw [← pow_mul,← pow_mul, Nat.mul_comm d]
  linear_combination (xGen K u.i ^ (P.totalDegree * d)) * he

include hc in
theorem invariant_of_affine_power (hd : 0 < d) {P : Poly K} (hp : Prime P) {c : K}
    (hcn : c ≠ 0)
    (he : fieldPull f hf (aeval u.coords P) *
          (aeval u.coords (g.denominator u))^P.totalDegree =
          algebraMap K (space K).Fn c * (aeval u.coords P)^d) :
    InvariantCurve f := by
  have hn : u.homogenize P P.totalDegree ≠ 0 := fun e => hp.ne_zero
    ((u.restrict_homogenize P P.totalDegree).symm.trans (by rw [e,map_zero]))
  exact g.invariant_of_power hf (prime_degree_pos hp) (u.homogenize_degree P le_rfl) hn
    hd hcn (g.polynomial_power hc hf he)

end PlaneForms

end DML.ProjectivePlane
