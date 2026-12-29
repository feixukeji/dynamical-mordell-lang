module

public import PencilBase
public import VerticalFibre
public import DirectionCritical

/-! On vertical prime curves the orbit of directions determines the
orbit of generic points, even though projection forgets the fibre. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d) (c : NormalizedChain (base K) f)

theorem vertical_injective [IsFinite f] {z : (punctured hc).toScheme}
    (hz : Order.height ((punctured hc).ι z) = 1) (hy : IsClosed {B.map z})
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] ((punctured hc).ι z))) :
    Function.Injective (fun n : ℕ => (⇑B.b)^[n] (B.map z)) := by
  let j := (punctured hc).ι
  let x (n : ℕ) := (⇑B.F)^[n] z
  have sj : Function.Semiconj j B.F f := fun t =>
    congrArg (fun u : (punctured hc).toScheme ⟶ space K => u t) B.restrict
  have sm : Function.Semiconj B.map B.F B.b := fun t =>
    congrArg (fun u : (punctured hc).toScheme ⟶ source K => u t) B.commute
  have ej (n) : j (x n) = (⇑f)^[n] (j z) := sj.iterate_right n z
  have em (n) : B.map (x n) = (⇑B.b)^[n] (B.map z) := sm.iterate_right n z
  have hclosed (n) : IsClosed {B.map (x n)} := by
    rw [em]
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply',← image_singleton]; exact B.b.isClosedMap _ ih
  have hfib (n) : closure {x n} = (⇑B.map) ⁻¹' {(⇑B.b)^[n] (B.map z)} := by
    have eq : Order.height (j (x n)) = 1 := by rw [ej,height_iterate (base K),hz]
    rw [← em n]
    exact (vertical_fibre B.toProjection (x n) eq (hclosed n)).2
  intro i k he
  change (⇑B.b)^[i] (B.map z) = (⇑B.b)^[k] (B.map z) at he
  have e : closure {x i} = closure {x k} := by rw [hfib,hfib,he]
  have ep : x i = x k := (show IsGenericPoint (x i) (closure {x k}) from e).eq
    (show IsGenericPoint (x k) (closure {x k}) from rfl)
  exact hi ((ej i).symm.trans ((congrArg j ep).trans (ej k)))

omit [IsAlgClosed K] [CharZero K] in
theorem pcf_no_wandering {b : source K ⟶ source K} (h : LinePCF b) {x : source K}
    (hx : ¬ b.EtaleAt x) (hi : Function.Injective (fun n : ℕ => (⇑b)^[n] x)) : False := by
  have hi' : Function.Injective (fun n : ℕ => (⇑b)^[n+1] x) :=
    fun _ _ e => Nat.succ.inj (hi e)
  apply (Set.infinite_range_of_injective hi').not_finite
  apply Set.Finite.subset (show (linePostcritical b).Finite from h)
  rintro _ ⟨n,rfl⟩
  exact mem_iUnion.mpr ⟨n,x,hx,rfl⟩

end DML.ProjectivePlane
