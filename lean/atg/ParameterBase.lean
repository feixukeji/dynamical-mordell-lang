module

public import PlaneEigenInput
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Write the action on the relatively algebraically closed subfield
with relatively prime univariate polynomials. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f]

namespace Parameter

variable (t : Parameter f)

theorem nonzero : t.r ≠ 0 := fun h => t.transcendental (h.symm ▸ isAlgebraic_zero)

theorem eval_ne {P : Polynomial K} (hP : P ≠ 0) : Polynomial.aeval t.r P ≠ 0 :=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp t.transcendental)).mpr hP

theorem base_pair :
    ∃ P Q : Polynomial K, P ≠ 0 ∧ Q ≠ 0 ∧ IsCoprime P Q ∧
      f.mapFn t.r = Polynomial.aeval t.r P / Polynomial.aeval t.r Q := by
  obtain ⟨p,q,e⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp t.stable
  let j := algebraMap (Polynomial K) (RatFunc K)
  let v := j p / j q
  let g := (Polynomial.aeval t.r : Polynomial K →ₐ[K] (space K).Fn).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp t.transcendental
  let φ : RatFunc K →+* (space K).Fn := IsFractionRing.lift hg
  have h (P) : φ (j P) = Polynomial.aeval t.r P := IsFractionRing.lift_algebraMap hg P
  have eq : f.mapFn t.r = Polynomial.aeval t.r v.num / Polynomial.aeval t.r v.denom := by
    rw [← h,← h,← map_div₀,show j v.num / j v.denom = v from v.num_div_denom]
    rw [show v = j p / j q from rfl,map_div₀,h,h,e]
  refine ⟨v.num,v.denom,?_,v.denom_ne_zero,v.isCoprime_num_denom,eq⟩
  intro hz
  rw [hz,map_zero,zero_div] at eq
  exact t.nonzero (f.mapFn.injective (eq.trans (map_zero _).symm))

theorem nonconstant (c : K) : t.r ≠ algebraMap K (space K).Fn c := by
  intro h
  exact t.transcendental (h.symm ▸ isAlgebraic_algebraMap (x := c))

end Parameter

end DML.ProjectivePlane
