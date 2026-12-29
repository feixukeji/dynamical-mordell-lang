module

public import SpecializedPolynomial
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-! Height estimates for the coefficients, roots and values of a fixed
polynomial in a varying algebraic specialization. -/
@[expose] public noncomputable section
namespace DML.Specialization.Tests
open Filter Polynomial Set OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (s : Tests K L)

theorem coefficient_bound (P : K[X]) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ i in s.large, affineHeight (s.poly i P).coeff ≤ C * s.w i := by
  let n := P.natDegree + 2
  obtain ⟨C,hC,h⟩ := s.simultaneous (fun j : Fin n => P.coeff j.val)
  refine ⟨n * C,by positivity,?_⟩
  filter_upwards [h,s.coeff P] with i hi he
  let v := fun j : Fin n => s.e i (P.coeff j.val)
  have hv : range (s.poly i P).coeff ⊆ range v := by
    rintro _ ⟨j,rfl⟩
    rw [he]
    by_cases hj : j < n
    · exact ⟨⟨j,hj⟩,rfl⟩
    refine ⟨⟨P.natDegree+1,by unfold n; omega⟩,?_⟩
    change s.e i (P.coeff (P.natDegree+1)) = _
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by unfold n at hj; omega)]
  refine (affineHeight_mono (finite_range v) hv).trans ((affineHeight_le_sum v).trans ?_)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hb
  exact hb

theorem root_bound {P : K[X]} (hp : P ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ i in s.large, ∀ t, (s.poly i P).IsRoot t → height t ≤ C * s.w i := by
  obtain ⟨C,hC,h⟩ := s.coefficient_bound P
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨Real.log 2 + C,add_nonneg hl hC,?_⟩
  filter_upwards [h,s.poly_ne_zero hp] with i hi hn
  intro t ht
  rw [add_mul]
  exact (height_root_le hn ht).trans (add_le_add
    (le_mul_of_one_le_right hl (s.one_le i)) ((projectiveHeight_le_affineHeight _).trans hi))

theorem value_bound (P : K[X]) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ i in s.large, ∀ t : L, height ((s.poly i P).eval t) ≤ C * (s.w i + height t) := by
  obtain ⟨C,hC,h⟩ := s.coefficient_bound P
  let n := P.natDegree + 1
  have hl := Real.log_natCast_nonneg n
  refine ⟨Real.log n + n * (C + P.natDegree),by positivity,?_⟩
  filter_upwards [h] with i hi
  intro t
  have ht := height_nonneg t
  have hw := s.nonneg i
  have hb (j : ℕ) (hj : j ∈ Finset.range n) :
      height ((s.poly i P).coeff j * t^j) ≤ (C + P.natDegree) * (s.w i + height t) := by
    refine (height_mul_le ..).trans ?_
    rw [height_pow,add_mul]
    apply add_le_add
    · exact ((height_le_affineHeight (s.poly i P).finite_range_coeff j).trans hi).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hC)
    exact mul_le_mul (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (le_add_of_nonneg_left hw) ht (Nat.cast_nonneg _)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (s.degree_le i P))]
  refine (height_sum_le ..).trans ?_
  have hh := Finset.sum_le_sum hb
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc] at hh
  rw [Finset.card_range,add_mul]
  exact add_le_add (le_mul_of_one_le_right hl ((s.one_le i).trans (le_add_of_nonneg_right ht))) hh

end DML.Specialization.Tests
