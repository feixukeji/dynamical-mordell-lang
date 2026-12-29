module

public import GeneratedTests

/-! In a finite extension the tests induce exactly the original filter on
each fixed ground-field scalar and the common weight. -/
@[expose] public noncomputable section
namespace DML.Specialization.Tests
open Filter Polynomial

variable {K L : Type} [Field K] [Field L] [CharZero L] (s : Tests K L)

theorem poly_C (x : K) : ∀ᶠ i in s.large, s.poly i (C x) = C (s.e i x) := by
  filter_upwards [s.coeff (C x),s.zero] with i h hz
  ext j
  rw [h,coeff_C,coeff_C]
  split <;> first | rfl | assumption

variable {E : Type} [Field E] [Algebra K E] (b : PowerBasis K E)

theorem alg_base (x : K) : ∀ᶠ y in s.above (minpoly K b.gen),
    s.alg b y (algebraMap K E x) = s.e y.1 x := by
  have h := s.comparison b (algebraMap K E x) (C x) (aeval_C _ _)
  apply s.above_iff.mpr
  filter_upwards [s.above_iff.mp h,s.poly_C x] with i hi hc
  exact fun t ht => (hi t ht).trans (by rw [hc,eval_C])

variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]

theorem algebraic_base (x : K) (p : L → ℝ → Prop) :
    (∀ᶠ i in (s.algebraic b).large,
      p ((s.algebraic b).e i (algebraMap K E x)) ((s.algebraic b).w i)) ↔
    (∀ᶠ i in s.large, p (s.e i x) (s.w i)) := by
  change (∀ᶠ i in s.above (minpoly K b.gen),
    p (s.alg b i (algebraMap K E x)) (s.w i.1)) ↔ _
  rw [s.above_iff]
  have he := s.above_iff.mp (s.alg_base b x)
  refine eventually_congr ?_
  have hr := s.roots (minpoly.monic b.isIntegral_gen)
    (minpoly.irreducible b.isIntegral_gen).separable b.natDegree_minpoly
  filter_upwards [he,hr] with i hi hh
  obtain ⟨t,_,ht⟩ := hh
  constructor
  · intro h
    have hn := ht ⟨0,b.dim_pos⟩
    have ha := h _ hn
    rwa [hi _ hn] at ha
  · intro h u hu
    rw [hi _ hu]
    exact h

theorem finite_extension (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E] :
    ∃ a : Tests E L, ∀ (x : K) (p : L → ℝ → Prop),
      (∀ᶠ i in a.large, p (a.e i (algebraMap K E x)) (a.w i)) ↔
      (∀ᶠ i in s.large, p (s.e i x) (s.w i)) :=
  ⟨s.algebraic (Field.powerBasisOfFiniteOfSeparable K E),s.algebraic_base _⟩

end DML.Specialization.Tests
