module

public import DML.Padic
public import Mathlib.Algebra.MvPolynomial.Eval

/-! The analytic return argument in §§4 and 12. No smoothness or coordinate
independence is required on the set of integral points. -/
@[expose] public section
namespace DML.Local
open Filter Function IsUltrametricDist
open scoped fwdDiff Topology

variable {K X ι : Type*} [NormedField K]

/-- Expressions built from integral constants and coordinates, with pointwise
limits on the given domain. In particular this includes convergent sums of
polynomials over the valuation ring. -/
inductive Expr (v : ι → X → K) : (X → K) → Prop
  | const (a : K) (ha : ‖a‖ ≤ 1) : Expr v (fun _ => a)
  | coord (i : ι) : Expr v (v i)
  | add {f g} : Expr v f → Expr v g → Expr v (fun x => f x + g x)
  | mul {f g} : Expr v f → Expr v g → Expr v (fun x => f x * g x)
  | lim {f : X → K} (s : ℕ → X → K) :
      (∀ i, Expr v (s i)) → (∀ x, Tendsto (fun i => s i x) atTop (𝓝 (f x))) → Expr v f

variable {v : ι → X → K} {f : X → K}

theorem Expr.poly {R : Type*} [CommRing R] (φ : R →+* K) (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (P : MvPolynomial ι R) : Expr v (fun x => P.eval₂ φ (fun i => v i x)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C]; exact .const _ (hφ _)
  | add P Q hp hq => simp only [MvPolynomial.eval₂_add]; exact hp.add hq
  | mul_X P i hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact hp.mul (.coord i)

theorem Expr.series (s : ℕ → X → K) (h : ∀ j, Expr v (s j))
    (hs : ∀ x, HasSum (fun j => s j x) (f x)) : Expr v f := by
  apply Expr.lim (fun n x => ∑ j ∈ Finset.range n, s j x) _ (fun x => (hs x).tendsto_sum_nat)
  intro n
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact .const _ (by simp)
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)

theorem Expr.bound [IsUltrametricDist K] (h : Expr v f) (hv : ∀ i x, ‖v i x‖ ≤ 1) (x : X) :
    ‖f x‖ ≤ 1 := by
  induction h with
  | const _ ha => exact ha
  | coord i => exact hv i x
  | add _ _ ih ik => exact (norm_add_le_max _ _).trans (max_le ih ik)
  | mul _ _ ih ik =>
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ih).trans ik
  | lim s _ hs ih => exact le_of_tendsto' (hs x).norm ih

noncomputable def diff (G : X → X) (a : K) (u : X → K) (x : X) := (u (G x) - u x) / a

theorem Expr.diff_closed {G : X → X} {a : K} (ha : a ≠ 0) (ha' : ‖a‖ ≤ 1)
    (hg : ∀ i, Expr v (diff G a (v i))) (h : Expr v f) : Expr v (diff G a f) := by
  induction h with
  | const b _ =>
    have he : diff G a (fun _ => b) = fun _ => 0 := by funext; simp [diff]
    rw [he]
    exact .const _ (by simp)
  | coord i => exact hg i
  | @add u w _ _ ih ik =>
    have he : diff G a (fun x => u x + w x) = fun x => diff G a u x + diff G a w x := by
      funext; unfold diff; ring
    rw [he]
    exact ih.add ik
  | @mul u w hu hw ih ik =>
    have he : diff G a (fun x => u x * w x) =
        fun x => diff G a u x * w x + (u x + a * diff G a u x) * diff G a w x := by
      funext; unfold diff; field_simp; ring
    rw [he]
    exact (ih.mul hw).add ((hu.add ((Expr.const a ha').mul ih)).mul ik)
  | lim s _ hs ih =>
    exact .lim (fun n => diff G a (s n)) ih fun x =>
      ((hs (G x)).sub (hs x)).div_const a

theorem differences (G : X → X) (a : K) (ha : a ≠ 0) (x : X) (u : X → K) (j n : ℕ) :
    (Δ_[1]^[j] (fun m : ℕ => u (G^[m] x))) n = a^j * ((diff G a)^[j] u) (G^[n] x)
    := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',fwdDiff,ih,ih,iterate_succ_apply' G,iterate_succ_apply' (diff G a),
      diff,pow_succ]
    field_simp

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CharZero K]

theorem estimate (hv : ∀ i x, ‖v i x‖ ≤ 1) {G : X → X}
    (hg : ∀ i, Expr v (diff G (p : K) (v i))) (hf : Expr v f) (x : X) (j : ℕ) :
    ‖(Δ_[1]^[j] (fun m : ℕ => f (G^[m] x))) 0‖ ≤ ‖(p : ℚ_[p])‖^j := by
  have h0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : Expr v ((diff G (p : K))^[j] f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [iterate_succ_apply']
      exact Expr.diff_closed h0 (norm_natCast_le_one K p) hg ih
  rw [differences G _ h0,norm_mul,norm_pow,Newton.norm_nat (p := p)]
  exact mul_le_of_le_one_right (by positivity) (he.bound hv _)

/-- Local DML for G = id + pF in coordinates, with integral power-series
observations. The equations need only describe the target on the orbit. -/
theorem return_dml (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1) {G : X → X}
    (F : ι → X → K) (hF : ∀ i, Expr v (F i))
    (hg : ∀ i x, v i (G x) = v i x + (p : K) * F i x)
    (x : X) {Y : Set X} {α : Type*} (H : α → X → K) (hH : ∀ a, Expr v (H a))
    (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ a, H a (G^[n] x) = 0) : Visits G x Y := by
  have h0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdiff (i : ι) : Expr v (diff G (p : K) (v i)) := by
    have he : diff G (p : K) (v i) = F i := by
      funext z
      rw [diff,hg,add_sub_cancel_left,mul_div_cancel_left₀ _ h0]
    exact he.symm ▸ hF i
  unfold Visits
  simp only [hy]
  exact Newton.padic_zeros hp (fun a n => H a (G^[n] x))
    (fun a j => estimate hv hdiff (hH a) x j)

end DML.Local
