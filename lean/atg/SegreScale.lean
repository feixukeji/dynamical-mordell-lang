module

public import SegreForms

/-! Detect the two independent degrees with one polynomial variable
at a time. A nonzero factor inherits each scaling law. -/
@[expose] public noncomputable section
namespace DML.Segre
open MvPolynomial

variable {K : Type} [Field K]
open Polynomial

def dilate (χ : Ix → Bool) (t : K) (z : Ix → K) : Ix → K :=
  fun i => if χ i then t * z i else z i

def Scales (χ : Ix → Bool) (P : Quad K) (m : ℕ) : Prop :=
  ∀ (z : Ix → K) (t : K), MvPolynomial.eval (dilate χ t z) P = t^m * MvPolynomial.eval z P

def graded (K : Type) [Field K] (χ : Ix → Bool) :
    Quad K →+* Polynomial (Quad K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => if χ i then Polynomial.X * Polynomial.C (MvPolynomial.X i)
      else Polynomial.C (MvPolynomial.X i))

theorem graded_one (χ : Ix → Bool) (P : Quad K) :
    Polynomial.eval 1 (graded K χ P) = P := by
  have he : (Polynomial.evalRingHom 1).comp (graded K χ) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [graded]
    · intro i; cases h : χ i <;> simp [graded,h]
  exact DFunLike.congr_fun he P

theorem graded_ev (χ : Ix → Bool) (P : Quad K) (t : K) (z : Ix → K) :
    MvPolynomial.eval z (Polynomial.eval (MvPolynomial.C t) (graded K χ P)) =
      MvPolynomial.eval (dilate χ t z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [graded]
  | add a b ha hb => simp only [map_add,Polynomial.eval_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,Polynomial.eval_mul,map_mul,ha,map_mul]
    cases h : χ i <;> simp [graded,h,dilate]
    exact Or.inl (mul_comm _ _)

theorem scale_iff [Infinite K] (χ : Ix → Bool) (P : Quad K) (m : ℕ) :
    Scales χ P m ↔ graded K χ P = Polynomial.C P * Polynomial.X ^ m := by
  constructor
  · intro h
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (MvPolynomial.C : K →+* Quad K) := MvPolynomial.C_injective _ _
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨t,rfl⟩
    change Polynomial.eval _ _ = _
    apply MvPolynomial.funext
    intro z
    rw [graded_ev,h]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow,MvPolynomial.eval_C,mul_comm]
  intro h z t
  rw [← graded_ev,h]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow,MvPolynomial.eval_C,mul_comm]

theorem Scales.factor [Infinite K] {χ : Ix → Bool} {A B : Quad K} {m : ℕ}
    (h : Scales χ (A*B) m) (hne : A*B ≠ 0) : ∃ a, Scales χ A a := by
  have hn (P : Quad K) (hp : P ≠ 0) : graded K χ P ≠ 0 := by
    intro he
    exact hp (by rw [← graded_one χ P,he,Polynomial.eval_zero])
  have ha := hn A (left_ne_zero_of_mul hne)
  have hb := hn B (right_ne_zero_of_mul hne)
  have e := (scale_iff χ _ _).mp h
  have hd : (graded K χ A).natDegree + (graded K χ B).natDegree = m := by
    rw [← Polynomial.natDegree_mul ha hb,← map_mul,e,
      Polynomial.natDegree_C_mul_X_pow _ _ hne]
  have ht : (graded K χ A).natTrailingDegree + (graded K χ B).natTrailingDegree = m := by
    rw [← Polynomial.natTrailingDegree_mul ha hb,← map_mul,e,
      Polynomial.C_mul_X_pow_eq_monomial,Polynomial.natTrailingDegree_monomial hne]
  let f := graded K χ A
  let k := f.natDegree
  have he : f.natTrailingDegree = k := by
    have := (graded K χ A).natTrailingDegree_le_natDegree
    have := (graded K χ B).natTrailingDegree_le_natDegree
    unfold k f; omega
  have hf : f = Polynomial.monomial k (f.coeff k) := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_monomial]
    by_cases hj : k = j
    · subst j; simp
    simp only [hj,↓reduceIte]
    rcases lt_or_gt_of_ne hj with h|h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt h
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (he.symm ▸ h)
  have he' : f.coeff k = A := by
    have hh := congrArg (Polynomial.eval 1) hf
    simpa [f,graded_one] using hh.symm
  refine ⟨k,(scale_iff χ A k).mpr ?_⟩
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact hf.trans (congrArg _ he')

end DML.Segre
