module

public import GeometricTests

/-! Arithmetic of uniform bounds under geometric specialization. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open Filter OAI.NumberTheory.Transcendence.Arith

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    (g : Geometric K E L)

def Small (x : E) (B : ℝ) : Prop := ∀ᶠ i in g.large, height (g.e i x) ≤ B * g.w i

def Projective {n : ℕ} (v : Fin n → E) (B : ℝ) : Prop :=
  ∀ᶠ i in g.large, projectiveHeight (g.e i ∘ v) ≤ B * g.w i

theorem nonneg (i : g.I) : 0 ≤ g.w i := zero_le_one.trans (g.one_le i)

theorem ne_zero {x : E} (hx : x ≠ 0) : ∀ᶠ i in g.large, g.e i x ≠ 0 := by
  filter_upwards [g.mul x x⁻¹,g.one] with i h ho
  rw [mul_inv_cancel₀ hx,ho] at h
  exact left_ne_zero_of_mul_eq_one h.symm

theorem inv (x : E) : ∀ᶠ i in g.large, g.e i x⁻¹ = (g.e i x)⁻¹ := by
  by_cases hx : x = 0
  · filter_upwards [g.zero] with i h
    rw [hx,inv_zero,h,inv_zero]
  filter_upwards [g.mul x x⁻¹,g.one] with i h ho
  rw [mul_inv_cancel₀ hx,ho] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

theorem neg (x : E) : ∀ᶠ i in g.large, g.e i (-x) = -(g.e i x) := by
  filter_upwards [g.add x (-x),g.zero] with i h hz
  rw [add_neg_cancel,hz] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem sum {J : Type} (u : Finset J) (a : J → E) :
    ∀ᶠ i in g.large, g.e i (∑ j ∈ u, a j) = ∑ j ∈ u, g.e i (a j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using g.zero
  | @insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [ih,g.add (a j) (∑ k ∈ u, a k)] with i h h' using h'.trans (by rw [h])

variable {g} {x y : E} {A B : ℝ}

theorem Small.mono (h : g.Small x A) (hab : A ≤ B) : g.Small x B :=
  Eventually.mono h (fun i hi => hi.trans (mul_le_mul_of_nonneg_right hab (g.nonneg i)))

variable [Algebra.IsAlgebraic ℚ L]

theorem small_zero (g : Geometric K E L) : g.Small 0 0 := by
  unfold Small
  filter_upwards [g.zero] with i h
  rw [h,height_zero,zero_mul]

theorem small_one (g : Geometric K E L) : g.Small 1 0 := by
  unfold Small
  filter_upwards [g.one] with i h
  rw [h,height_one,zero_mul]

theorem Small.neg (h : g.Small x A) : g.Small (-x) A := by
  unfold Small at *
  filter_upwards [g.neg x,h] with i he hi
  rwa [he,height_neg]

theorem Small.inv (h : g.Small x A) : g.Small x⁻¹ A := by
  unfold Small at *
  filter_upwards [g.inv x,h] with i he hi
  rwa [he,height_inv]

theorem Small.mul (h : g.Small x A) (k : g.Small y B) : g.Small (x*y) (A+B) := by
  unfold Small at *
  filter_upwards [g.mul x y,h,k] with i he hi ki
  rw [he,add_mul]
  exact (height_mul_le ..).trans (add_le_add hi ki)

theorem Small.div (h : g.Small x A) (k : g.Small y B) : g.Small (x/y) (A+B) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem Small.add (h : g.Small x A) (k : g.Small y B) :
    g.Small (x+y) (Real.log 2 + (A+B)) := by
  unfold Small at *
  filter_upwards [g.add x y,h,k] with i he hi ki
  rw [he,add_mul,add_mul]
  exact (height_add_le ..).trans (add_le_add
    (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) (g.one_le i)) (add_le_add hi ki))

theorem Small.sub (h : g.Small x A) (k : g.Small y B) :
    g.Small (x-y) (Real.log 2 + (A+B)) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem small_sum {n : ℕ} {a : Fin n → E} (h : ∀ j, g.Small (a j) A) :
    g.Small (∑ j, a j) (Real.log n + n * A) := by
  unfold Small at *
  filter_upwards [g.sum Finset.univ a,eventually_all.mpr h] with i he hi
  rw [he,add_mul]
  refine (height_sum_le ..).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  refine add_le_add (le_mul_of_one_le_right (Real.log_natCast_nonneg _) (g.one_le i)) ?_
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
  rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hh

theorem Projective.ratio {n : ℕ} {v : Fin n → E} (h : g.Projective v A)
    {j : Fin n} (hj : v j ≠ 0) (k : Fin n) : g.Small ((v j)⁻¹ * v k) A := by
  unfold Projective at h
  unfold Small
  filter_upwards [h,g.ne_zero hj,g.mul (v j)⁻¹ (v k),g.inv (v j)] with i hi hn hm he
  rw [hm,he]
  exact (Equations.ratio_bound (g.e i ∘ v) j k hn).trans hi

end DML.Specialization.Geometric
