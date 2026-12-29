import EffectivePrimePresentation
import WanderingDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)

omit [CharZero K] in
theorem intersection_zero_effective {L N : X.Line} {s : X.Raw} (hs : L.Reg s) (hn : s ≠ 0)
    (hN : ∀ x : X, Order.height x = 1 → 0 ≤ weight N x)
    (hz : intersection π dim L N = 0) {x : X} (hx : Order.height x = 1)
    (hu : ¬ IsUnit (s x)) : weight N x = 0 := by
  classical
  obtain ⟨P,hP⟩ := effective_prime_presentation π dim hs hn
  rw [intersection_eq_of_presentation π dim P N] at hz
  have hm := (hP x hx).1.mpr hu
  have hpos := (hP x hx).2 hm
  have hall : ∀ y ∈ P.F, 0 ≤ P.a y * weight N y :=
    fun y hy => mul_nonneg ((hP y (P.prime y hy)).2 hy).le (hN y (P.prime y hy))
  have hle := Finset.single_le_sum (f := fun y => P.a y * weight N y) hall hm
  rw [hz] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (hN x hx)

variable (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (N : X.Line)

include hf in
omit [IsFinite f] in
theorem zero_intersection_critical
    (hne : ∀ x : X, Order.height x = 1 → 0 ≤ weight N x)
    (hz : intersection π dim (canonical π / f.lineMap (canonical π)) N = 0) :
    ∀ x ∈ primes f, weight N x = 0 := by
  let w := rank_two π dim
  let J := w.jacobian w hf
  have hreg := w.reg_jacobian w hf
  have hn : J ≠ 0 := fun h => jacobian_ne_zero w w f hf (genericPoint X) (congrFun h _)
  intro x hx
  exact intersection_zero_effective π dim hreg hn hne hz hx.1
    (fun h => hx.2 (etale_of_det w w f hf x h))

def ZeroPrime (N : X.Line) : Set X := {x | Order.height x = 1 ∧ weight N x = 0}

include π hf in
omit [CharZero K] [Smooth π] in
theorem zero_prime_invariant {b : ℤ} (hb : 0 < b)
    (hpol : ∀ x : X, Order.height x = 1 →
      weight (f.lineMap N) x = b * weight N x) :
    (⇑f) ⁻¹' ZeroPrime N = ZeroPrime N := by
  ext x
  have := IsProjective.isProper π
  have hh := height_image π f x
  change Order.height (f x) = 1 ∧ weight N (f x) = 0 ↔
    Order.height x = 1 ∧ weight N x = 0
  rw [hh]
  by_cases hx : Order.height x = 1
  · simp only [hx,true_and]
    obtain ⟨H,hH⟩ := IsProjective.exists_isAmple π
    obtain ⟨a,ha,hprop⟩ := DML.Numeric.weight_pull_proportional π f hf hx H hH
    have he := hprop N
    rw [hpol x hx,Int.cast_mul] at he
    constructor
    · intro h
      rw [h,Int.cast_zero,mul_zero] at he
      exact_mod_cast (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hb.ne')
    · intro h
      rw [h,Int.cast_zero,mul_zero] at he
      exact_mod_cast (mul_eq_zero.mp he.symm).resolve_left ha.ne'
  · simp [hx]

theorem finite_zero_class_dml [GeometricallyIntegral π] {b : ℤ} (hb : 0 < b)
    (hpol : ∀ x : X, Order.height x = 1 →
      weight (f.lineMap N) x = b * weight N x)
    (hne : ∀ x : X, Order.height x = 1 → 0 ≤ weight N x)
    (hz : intersection π dim (canonical π / f.lineMap (canonical π)) N = 0)
    (hfin : (ZeroPrime N).Finite) : FieldDML π f hf := by
  have := IsProjective.isQuasiProjective π
  have hinv := zero_prime_invariant π f hf N hb hpol
  have hm : MapsTo f (ZeroPrime N) (ZeroPrime N) := hinv.ge
  apply finite_branch_dml π dim f hf
  intro x hx
  have hx' : x ∈ ZeroPrime N := ⟨hx.1,zero_intersection_critical π dim f hf N hne hz x hx⟩
  have hR : Set.range (fun n : ℕ => (⇑f)^[n] x) ⊆ ZeroPrime N := by
    rintro _ ⟨n,rfl⟩
    exact hm.iterate n hx'
  have hni : ¬ Function.Injective (fun n : ℕ => (⇑f)^[n] x) := by
    intro he
    have hfinite := (hfin.subset hR).preimage he.injOn
    apply (Set.infinite_univ (α := ℕ)).not_finite
    convert hfinite using 1
    ext n
    simp
  obtain ⟨i,j,hij,hne'⟩ := Function.not_injective_iff.mp hni
  exact (lt_or_gt_of_ne hne').elim (fun h => ⟨i,j,h,hij⟩) (fun h => ⟨j,i,h,hij.symm⟩)

end DML.Ramification
