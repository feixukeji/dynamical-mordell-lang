module

public import SpecializedRoots

/-! Evaluate the power-basis representative at a root of the specialized
minimal polynomial. All fixed relations survive on a large set. -/
@[expose] public noncomputable section
namespace DML.Specialization.Tests
open Filter Polynomial OAI.NumberTheory.Transcendence.Arith

variable {K L E : Type} [Field K] [Field L] [CharZero L] [Field E] [Algebra K E]
    (s : Tests K L) (b : PowerBasis K E)

def rep (x : E) : K[X] := (b.exists_eq_aeval x).choose

theorem rep_degree (x : E) : (rep b x).natDegree < b.dim :=
  (b.exists_eq_aeval x).choose_spec.1

theorem rep_eq (x : E) : aeval b.gen (rep b x) = x :=
  (b.exists_eq_aeval x).choose_spec.2.symm

theorem rep_injective : Function.Injective (rep b) :=
  Function.LeftInverse.injective (f := rep b) (g := aeval b.gen) (rep_eq b)

def alg (y : s.I × L) (x : E) : L := (s.poly y.1 (rep b x)).eval y.2

theorem comparison (x : E) (P : K[X]) (h : aeval b.gen P = x) :
    ∀ᶠ y in s.above (minpoly K b.gen), s.alg b y x = (s.poly y.1 P).eval y.2 := by
  have hd : minpoly K b.gen ∣ rep b x - P := minpoly.dvd K _ (by
    rw [map_sub,rep_eq,h,sub_self])
  obtain ⟨q,hq⟩ := hd
  have he : rep b x = minpoly K b.gen * q + P := sub_eq_iff_eq_add.mp hq
  apply s.above_iff.mpr
  filter_upwards [s.poly_add (minpoly K b.gen * q) P,s.poly_mul (minpoly K b.gen) q]
    with i ha hm
  intro t ht
  change (s.poly i (rep b x)).eval t = (s.poly i P).eval t
  rw [he,ha,hm,eval_add,eval_mul,show (s.poly i (minpoly K b.gen)).eval t = 0 from ht,
    zero_mul,zero_add]

theorem alg_zero : ∀ᶠ y in s.above (minpoly K b.gen), s.alg b y 0 = 0 := by
  have h := s.comparison b 0 0 (map_zero _)
  apply s.above_iff.mpr
  filter_upwards [s.above_iff.mp h,s.poly_zero] with i hi hz
  exact fun t ht => (hi t ht).trans (by simp [hz])

theorem alg_one : ∀ᶠ y in s.above (minpoly K b.gen), s.alg b y 1 = 1 := by
  have h := s.comparison b 1 1 (map_one _)
  apply s.above_iff.mpr
  filter_upwards [s.above_iff.mp h,s.poly_one] with i hi ho
  exact fun t ht => (hi t ht).trans (by simp [ho])

theorem alg_add (x z : E) :
    ∀ᶠ y in s.above (minpoly K b.gen), s.alg b y (x+z) = s.alg b y x + s.alg b y z := by
  have h := s.comparison b (x+z) (rep b x + rep b z) (by rw [map_add,rep_eq,rep_eq])
  apply s.above_iff.mpr
  filter_upwards [s.above_iff.mp h,s.poly_add (rep b x) (rep b z)] with i hi ha
  exact fun t ht => (hi t ht).trans (by rw [ha,eval_add]; rfl)

theorem alg_mul (x z : E) :
    ∀ᶠ y in s.above (minpoly K b.gen), s.alg b y (x*z) = s.alg b y x * s.alg b y z := by
  have h := s.comparison b (x*z) (rep b x * rep b z) (by rw [map_mul,rep_eq,rep_eq])
  apply s.above_iff.mpr
  filter_upwards [s.above_iff.mp h,s.poly_mul (rep b x) (rep b z)] with i hi hm
  exact fun t ht => (hi t ht).trans (by rw [hm,eval_mul]; rfl)

theorem alg_bound [Algebra.IsAlgebraic ℚ L] (x : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in s.above (minpoly K b.gen), height (s.alg b y x) ≤ C * s.w y.1 := by
  obtain ⟨A,ha,hv⟩ := s.value_bound (rep b x)
  obtain ⟨B,hb,hr⟩ := s.root_bound (minpoly.ne_zero b.isIntegral_gen)
  refine ⟨A*(1+B),by positivity,s.above_iff.mpr ?_⟩
  filter_upwards [hv,hr] with i hi hr'
  intro t ht
  rw [mul_assoc,add_mul,one_mul]
  exact (hi t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hr' t ht)) ha)

end DML.Specialization.Tests
