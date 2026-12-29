module

public import VisitCurve
public import OAI.NumberTheory.Vojta.Geometry.Numerical.FiniteDimension
public import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-! An ample bundle detects whether a test curve has been contracted.
The map from the curve is allowed to have arbitrary degree. -/
@[expose] public noncomputable section
namespace DML.Numeric
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

variable {k : Type} [Field k] [IsAlgClosed k] {C X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] (π : C ⟶ Sp k) [IsProjective π]
    (hd : topologicalKrullDim C = 1)
include π hd

theorem power_degree (L : C.Line) (n : ℕ) :
    degree (L ^ n) = n * degree L := by
  induction n with
  | zero =>
    have h := degree_mul π hd 1 1
    simp only [one_mul] at h
    rw [pow_zero,Nat.cast_zero,zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ,degree_mul π hd,ih,Nat.cast_succ,add_mul,one_mul]

theorem degree_zero_of_constant (f : C ⟶ X) {H : X.Line} (ha : H.IsAmple)
    (hc : ∀ x y : C, f x = f y) : degree (f.lineMap H) = 0 := by
  let x := genericPoint C
  obtain ⟨n,hn,s,hs,hx,_⟩ := ha.exists_affine (f x)
  have hu (y : C) : IsUnit (f.rawMap s y) :=
    (f.isUnit_rawMap s y).mpr (by rwa [hc y x])
  have he : f.rawMap s ≠ 0 := fun h => (hu x).ne_zero (congrFun h x)
  have hz : zeros (f.rawMap s) = 0 := by
    change (∑ᶠ y, (vanishing (f.rawMap s) y).toNat) = 0
    apply finsum_eq_zero_of_forall_eq_zero
    intro y
    rw [(vanishing_eq_zero y).mpr (hu y)]
    rfl
  have ht := degree_eq_zeros π hd (hs.pull f) he
  rw [map_pow,power_degree π hd,hz,Nat.cast_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

theorem degree_ne_of_separated (f : C ⟶ X) {H : X.Line} (ha : H.IsAmple)
    (x y : C) (h : ¬ f y ⤳ f x) : degree (f.lineMap H) ≠ 0 := by
  let U : X.Opens := ⟨(closure {f y})ᶜ,isClosed_closure.isOpen_compl⟩
  have hx : f x ∈ U := fun hm => h (specializes_iff_mem_closure.mpr hm)
  obtain ⟨n,_,s,hs,hu,_,hle⟩ := ha.exists_unitOpen_le hx
  have hn : f.rawMap s ≠ 0 := fun he =>
    ((f.isUnit_rawMap s x).mpr (hs.mem_unitOpen.mp hu)).ne_zero (congrFun he x)
  have hz : ¬ IsUnit (f.rawMap s y) := fun he =>
    hle (hs.mem_unitOpen.mpr ((f.isUnit_rawMap s y).mp he)) (subset_closure rfl)
  have hp := (finiteZeros π hd.le (hs.pull f) hn).pos y hz
  have ht := degree_eq_zeros π hd (hs.pull f) hn
  intro h0
  rw [map_pow,power_degree π hd,h0,mul_zero] at ht
  omega

end DML.Numeric
