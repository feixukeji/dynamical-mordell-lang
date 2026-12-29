module

public import SpecializedBounds

/-! Extend a system of tests by a transcendental generator. Use iterated
filters, so the poles to avoid can depend on the base specialization. -/
@[expose] public noncomputable section
namespace DML.Specialization.Tests
open Filter Polynomial Set OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [Field L] [CharZero L] (s : Tests K L)

def frac (i : s.I × L) (x : RatFunc K) :=
  (s.poly i.1 x.num).eval i.2 / (s.poly i.1 x.denom).eval i.2

theorem frac_zero : ∀ᶠ i in s.large.curry cofinite, s.frac i 0 = 0 := by
  apply eventually_curry_iff.mpr
  filter_upwards [s.poly_zero] with i hi
  exact Eventually.of_forall fun t => by simp [frac,hi]

theorem frac_one : ∀ᶠ i in s.large.curry cofinite, s.frac i 1 = 1 := by
  apply eventually_curry_iff.mpr
  filter_upwards [s.poly_one] with i hi
  exact Eventually.of_forall fun t => by simp [frac,hi]

theorem frac_add (x y : RatFunc K) :
    ∀ᶠ i in s.large.curry cofinite, s.frac i (x+y) = s.frac i x + s.frac i y := by
  apply eventually_curry_iff.mpr
  filter_upwards [s.poly_mul (x+y).num (x.denom*y.denom),s.poly_mul x.denom y.denom,
    s.poly_mul (x.num*y.denom+x.denom*y.num) (x+y).denom,s.poly_add (x.num*y.denom) (x.denom*y.num),
    s.poly_mul x.num y.denom,s.poly_mul x.denom y.num,
    s.poly_ne_zero x.denom_ne_zero,s.poly_ne_zero y.denom_ne_zero,
    s.poly_ne_zero (x+y).denom_ne_zero] with i ha hb hc hd he hf hx hy hz
  have H := congrArg (s.poly i) (RatFunc.num_denom_add x y)
  rw [ha,hb,hc,hd,he,hf] at H
  filter_upwards [eval_ne_zero hx,eval_ne_zero hy,eval_ne_zero hz] with t ht hu hv
  simp only [frac,div_add_div _ _ ht hu,div_eq_div_iff hv (mul_ne_zero ht hu)]
  simpa only [eval_add,eval_mul] using congrArg (eval t) H

theorem frac_mul (x y : RatFunc K) :
    ∀ᶠ i in s.large.curry cofinite, s.frac i (x*y) = s.frac i x * s.frac i y := by
  apply eventually_curry_iff.mpr
  filter_upwards [s.poly_mul (x*y).num (x.denom*y.denom),s.poly_mul x.denom y.denom,
    s.poly_mul (x.num*y.num) (x*y).denom,s.poly_mul x.num y.num,
    s.poly_ne_zero x.denom_ne_zero,s.poly_ne_zero y.denom_ne_zero,
    s.poly_ne_zero (x*y).denom_ne_zero] with i ha hb hc hd hx hy hz
  have H := congrArg (s.poly i) (RatFunc.num_denom_mul x y)
  rw [ha,hb,hc,hd] at H
  filter_upwards [eval_ne_zero hx,eval_ne_zero hy,eval_ne_zero hz] with t ht hu hv
  simp only [frac,div_mul_div_comm,div_eq_div_iff hv (mul_ne_zero ht hu)]
  simpa only [eval_mul] using congrArg (eval t) H

variable [Algebra.IsAlgebraic ℚ L]

theorem frac_bound (x : RatFunc K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ i in s.large.curry cofinite, height (s.frac i x) ≤ C * (s.w i.1 + height i.2) := by
  obtain ⟨A,ha,h⟩ := s.value_bound x.num
  obtain ⟨B,hb,k⟩ := s.value_bound x.denom
  refine ⟨A+B,add_nonneg ha hb,eventually_curry_iff.mpr ?_⟩
  filter_upwards [h,k] with i hi ki
  exact Eventually.of_forall fun t => (height_div_le ..).trans
    ((add_le_add (hi t) (ki t)).trans_eq (add_mul ..).symm)

variable [IsAlgClosed L]

theorem frac_finite (A : ℝ) :
    {x | ∀ᶠ i in s.large.curry cofinite, height (s.frac i x) ≤ A * (s.w i.1 + height i.2)}.Finite := by
  let B := max A 0
  let u := {x | ∀ᶠ i in s.large.curry cofinite,
    height (s.frac i x) ≤ A * (s.w i.1 + height i.2)}
  have hb : 0 ≤ B := le_max_right ..
  have H (x : RatFunc K) (hx : x ∈ u) :
      ∀ᶠ i in s.large, ∀ᶠ t in cofinite,
        height ((s.poly i x.num).eval t / (s.poly i x.denom).eval t) ≤
          B * height t + B * s.w i := by
    apply (eventually_curry_iff.mp (show ∀ᶠ i in s.large.curry cofinite,
      height (s.frac i x) ≤ A * (s.w i.1 + height i.2) from hx)).mono
    intro i hi
    filter_upwards [hi] with t ht
    rw [← mul_add,add_comm]
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (add_nonneg (s.nonneg i) (height_nonneg t)))
  refine finite_pencils (s := u) (A := B) ?_ ?_
  · intro x hx
    obtain ⟨i,hi,hc,hm,hp,hq⟩ := ((H x hx).and ((s.coprime x.isCoprime_num_denom).and
      ((s.monic x.monic_denom).and ((s.degree x.num).and (s.degree x.denom))))).exists
    simpa only [order,hp,hq] using pencil_degree hc hm.ne_zero hi
  intro n
  obtain ⟨C,_,hC⟩ := pencil_coefficients n
  refine ⟨_,s.northcott (C * (1 + 2*B)),?_⟩
  intro x hx he j
  suffices ∀ᶠ i in s.large,
      height (s.e i (x.num.coeff j)) ≤ C * (1 + 2*B) * s.w i ∧
      height (s.e i (x.denom.coeff j)) ≤ C * (1 + 2*B) * s.w i from
    ⟨this.mono (fun _ h => h.1),this.mono (fun _ h => h.2)⟩
  filter_upwards [H x hx,s.coprime x.isCoprime_num_denom,s.monic x.monic_denom,
    s.degree x.num,s.degree x.denom,s.coeff x.num,s.coeff x.denom] with i hi hc hm hp hq hf hg
  have hd : n = max (s.poly i x.num).natDegree (s.poly i x.denom).natDegree := by
    rw [hp,hq]; exact he.symm
  have hw := s.one_le i
  have hk := le_mul_of_one_le_right hb hw
  have hh := hC hc hm hd hb (w := (1 + 2*B) * s.w i)
    (by linarith) (by linarith) (by linarith) hi j
  rwa [hf,hg,← mul_assoc] at hh

def rational : Tests (RatFunc K) L where
  I := s.I × L
  large := s.large.curry cofinite
  proper := by
    refine ⟨fun h => ?_⟩
    have hf : ∀ᶠ _ in s.large.curry (cofinite : Filter L), False := by rw [h]; simp
    obtain ⟨_,ht⟩ := (eventually_curry_iff.mp hf).exists
    exact ht.exists.choose_spec
  e := s.frac
  w i := s.w i.1 + height i.2
  one_le i := (s.one_le i.1).trans (le_add_of_nonneg_right (height_nonneg _))
  zero := s.frac_zero
  one := s.frac_one
  add := s.frac_add
  mul := s.frac_mul
  bound := s.frac_bound
  northcott := s.frac_finite

end DML.Specialization.Tests
