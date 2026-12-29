module

public import LogPole
public import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! The rank-one canonical volume defines a derivation with constant
kernel. Its logarithmic derivative, multiplied by the boundary
section, is a global section of the logarithmic canonical bundle. -/
@[expose] public noncomputable section
namespace DML.LogCurve
open AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp k}

theorem curve_derivation (h : SmoothN π 1) :
    letI := π.spFn.toAlgebra
    ∃ d : Derivation k X.Fn X.Fn,
      (∀ a, d a = 0 → IsAlgebraic k a) ∧
      ∀ (x : X) (a : X.Os x), (canonical π).Regular x (d (X.toFn x a)) := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_algebraMap (algebraMap k X.Fn).injective
  obtain ⟨b,c,hc,det⟩ := h.genericVolume_det
  let d := (c • b.coord 0).compDer (KaehlerDifferential.D k X.Fn)
  have hd (z : X.Fn) : d z = c * (b.repr (KaehlerDifferential.D k X.Fn z)) 0 := rfl
  refine ⟨d,?_,?_⟩
  · intro a ha
    rw [hd] at ha
    apply Fields.D_eq_zero.mp
    apply b.ext_elem
    intro i
    rw [Subsingleton.elim i 0,map_zero b.repr,Finsupp.zero_apply]
    exact (mul_eq_zero.mp ha).resolve_left hc.ne_zero
  · intro x a
    obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
    have hv : (canonical π).RegAt x (fun y => h.volume y (fun _ => s y)) :=
      h.cot.regAt_volume (t := fun _ y => cotangent.dx π y (s y))
        (fun _ => cotangent.regAt_dx π hs)
    have he : d (X.atGen s) = h.genericVolume (fun _ => X.atGen s) := by
      rw [hd,det,Module.Basis.det_apply,Matrix.det_fin_one,Module.Basis.toMatrix_apply]
      rfl
    rw [hs.toFn,he]
    exact hv.regular

omit [CharZero k] in
theorem regular_slope {D : Set X} (h : SNC π D)
    (d : letI := π.spFn.toAlgebra; Derivation k X.Fn X.Fn)
    (hd : ∀ (x : X) (a : X.Os x), (canonical π).Regular x (d (X.toFn x a)))
    (f : X.Fn) (hf : f ≠ 0) (unit : ∀ x ∉ D, f ∈ X.fnLocal x ∧ f⁻¹ ∈ X.fnLocal x) :
    letI := π.spFn.toAlgebra
    ∀ x, (logCanonical π D).Regular x (slope d f * X.atGen (boundarySection D)) := by
  let := π.spFn.toAlgebra
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian π
  intro x
  have : IsNoetherianRing (X.Os x) := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  have := normal_of_smooth π x
  apply Regular.of_dvr
  intro y _ hy
  have hb := (cuts_boundary h.nc.isCartier).reg y
  by_cases he : y ∈ D
  · have hm : boundarySection D y ∈ maximalIdeal (X.Os y) :=
      not_not.mp fun hn => (isUnit_boundarySection h.isClosed h.nc.isCartier).mp
        (notMem_maximalIdeal.mp hn) he
    have hs := @simple_pole k X.Fn _ _ π.spFn.toAlgebra d (X.Os y) (X.instCommRingOs y)
      (Scheme.instIsDomainOs X y) hy (X.instAlgebraOsFn y) (Scheme.instIsFractionRingOsFn X y)
      ((canonical π).coeff y)
      (fun a => hd y a) (boundarySection D y) hm f hf
    rw [Regular,logCanonical,coeff_mul,mul_mul_mul_comm,← hb.toFn]
    exact hs
  · obtain ⟨⟨a,ha⟩,hi⟩ := unit y he
    have hw := hd y a
    rw [ha] at hw
    have hi' := hw.mul (regular_one.mpr hi)
    rw [mul_one] at hi'
    rw [logCanonical,slope,div_eq_mul_inv]
    exact hi'.mul hb.regular

end DML.LogCurve
