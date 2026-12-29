module

public import PencilInterpolation
public import PencilDegree

/-! Specialization controls the normalized numerator and denominator.
Both the exceptional set and the pencil may vary with the specialization. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Polynomial Set Filter Equations OAI.NumberTheory.Transcendence.Arith

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

theorem row_bound {n : ℕ} {t y : L} {w : ℝ} (ht : height t ≤ 1)
    (hy : height y ≤ w) (hn : (n : ℝ) ≤ w) (j : Fin (n+1+(n+1))) :
    height (sampleRow n t y j) ≤ 2*w := by
  have hp (i : Fin (n+1)) : height (t^i.val) ≤ w := by
    rw [height_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) ht).trans
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans hn)
  cases j using Fin.addCases with
  | left i =>
    rw [sampleRow,Fin.append_left]
    linarith [hp i, Nat.cast_nonneg (α := ℝ) n]
  | right i =>
    rw [sampleRow,Fin.append_right,height_neg]
    exact (height_mul_le _ _).trans (by linarith [hp i])

theorem samples [IsAlgClosed L] {p : L → Prop} (h : ∀ᶠ x in cofinite, p x) (m : ℕ) :
    ∃ t : Fin m → L, Function.Injective t ∧ ∀ i, height (t i) ≤ 1 ∧ p (t i) := by
  have hi := (low_samples L).sdiff (eventually_cofinite.mp h)
  let f := hi.natEmbedding _
  exact ⟨fun i => (f i.val).val,fun _ _ e =>
    Fin.ext (f.injective (Subtype.ext e)),fun i =>
      ⟨(f i.val).property.1,not_not.mp (f i.val).property.2⟩⟩

theorem pencil_coefficients (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
      [IsAlgClosed L] {P Q : L[X]}, IsCoprime P Q → Q.Monic →
      n = max P.natDegree Q.natDegree → ∀ {A B w : ℝ}, 0 ≤ A → 1 ≤ w → A ≤ w → A+B ≤ w →
      (∀ᶠ t in cofinite, height (P.eval t / Q.eval t) ≤ A * height t + B) →
      ∀ j, height (P.coeff j) ≤ C*w ∧ height (Q.coeff j) ≤ C*w := by
  obtain ⟨C,hC,hrel⟩ := weighted_relation (n+1+(n+1))
  refine ⟨4*C,by positivity,?_⟩
  intro L _ _ _ _ P Q hc hq hd A B w hA hw haw hab h
  have hn : (n:ℝ) ≤ A := hd ▸ pencil_degree hc hq.ne_zero h
  obtain ⟨t,hi,ht⟩ := samples (h.and (eval_ne_zero hq.ne_zero)) (n+n+1)
  let Y := fun i => sampleRow n (t i) (P.eval (t i) / Q.eval (t i))
  have hy (i j) : height (Y i j) ≤ 2*w := by
    obtain ⟨hl,hh,_⟩ := ht i
    exact row_bound hl (hh.trans ((add_le_add_left
      (mul_le_of_le_one_right hA hl) B).trans hab)) (hn.trans haw) j
  obtain ⟨v,hv,hs,hv'⟩ := hrel Y (2*w) (by linarith) hy (dependent (by omega) Y)
  obtain ⟨z,hz,he⟩ := sample_kernel hc hq.ne_zero hd hi (fun i => (ht i).2.2) v hv hs
  have hzc : height z ≤ C * (2*w) := by
    let i : Fin (n+1) := ⟨Q.natDegree,by omega⟩
    have e : v (Fin.natAdd (n+1) i) = z := by
      rw [(he i).2,show i.val = Q.natDegree from rfl,coeff_natDegree,hq.leadingCoeff,one_mul]
    exact e ▸ hv' (Fin.natAdd (n+1) i)
  have aux (x : L) (hx : height (x*z) ≤ C * (2*w)) : height x ≤ 4*C*w := by
    have hb := height_div_le (x*z) z
    rw [mul_div_cancel_right₀ _ hz] at hb
    linarith
  intro j
  by_cases hj : j ≤ n
  · let i : Fin (n+1) := ⟨j,by omega⟩
    exact ⟨aux _ ((he i).1 ▸ hv' _),aux _ ((he i).2 ▸ hv' _)⟩
  rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < j),
    coeff_eq_zero_of_natDegree_lt (p := Q) (by omega : Q.natDegree < j),height_zero]
  constructor <;> positivity

end DML.Specialization
