module

public import DML.ResidueCycle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Affine reduction and rescaling at a fixed residue class. -/
@[expose] public section
namespace DML.Local
open Matrix MvPolynomial
variable {K R S ι : Type*} [NormedField K] [CommRing R] {v : ι → S → K}

theorem Expr.substitute {τ : Type*} {w : τ → S → K} {h : S → K}
    (hh : Expr w h) (hw : ∀ i, Expr v (w i)) : Expr v h := by
  induction hh with
  | const a ha => exact .const a ha
  | coord i => exact hw i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | lim s _ hs ih => exact .lim s ih hs

variable [Fintype ι] [DecidableEq ι]

theorem affine_dml {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CharZero K] (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1)
    (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    {k : Type*} [CommRing k] [Finite k] (red : R →+* k)
    (hker : ∀ b, red b = 0 → (p : R) ∣ b)
    (A : Matrix ι ι R) (ha : IsUnit (A.map red)) (b : ι → R)
    (G : S → S) (H : ι → S → K) (hH : ∀ i, Expr v (H i))
    (hG : ∀ i x, v i (G x) = φ (b i) + (∑ j, φ (A i j) * v j x) + (p : K) * H i x)
    (x : S) {Y : Set S} {α : Type*} (T : α → S → K) (hT : ∀ a, Expr v (T a))
    (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ a, T a (G^[n] x) = 0) : Visits G x Y := by
  let B : Matrix ι Unit R := Matrix.of fun i _ => b i
  let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R := fromBlocks 1 0 B A
  have hM : IsUnit (M.map red) := by
    have he : M.map red = fromBlocks 1 0 (B.map red) (A.map red) := by
      ext i j
      cases i <;> cases j <;> simp [M]
    rw [he,isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂, det_one,one_mul]
    exact (isUnit_iff_isUnit_det _).mp ha
  let w : (Unit ⊕ ι) → S → K := Sum.elim (fun _ _ => 1) v
  let J : (Unit ⊕ ι) → S → K := Sum.elim (fun _ _ => 0) H
  have hvw (i : ι) : Expr w (v i) := Expr.coord (v := w) (Sum.inr i)
  have hJ (i) : Expr w (J i) := by
    cases i with
    | inl => exact .const 0 (by simp)
    | inr j => exact (hH j).substitute hvw
  have hw (i) (z) : ‖w i z‖ ≤ 1 := by
    cases i with
    | inl => exact (norm_one (α := K)).le
    | inr j => exact hv j z
  apply cycle_dml hp hw φ hφ red hker M hM G J hJ _ x T (fun a => (hT a).substitute hvw) hy
  intro i z
  cases i with
  | inl => simp [M,w,J,Fintype.sum_sum_type]
  | inr j => simpa [M,w,J,B,Fintype.sum_sum_type] using hG j z

/-- Taylor expansion modulo a² with an integral polynomial remainder. -/
theorem expand_poly (c : ι → R) (a : R) (P : MvPolynomial ι R) :
    ∃ Q : MvPolynomial ι R, ∀ z : ι → R,
      eval (fun i => c i + a*z i) P = eval c P +
      a * (∑ j, eval c (pderiv j P) * z j) + a^2 * eval z Q := by
  induction P using MvPolynomial.induction_on with
  | C b => exact ⟨0,fun z => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨P',hp⟩ := hP
    obtain ⟨Q',hq⟩ := hQ
    refine ⟨P'+Q',fun z => ?_⟩
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X P i hP =>
    obtain ⟨Q,hq⟩ := hP
    refine ⟨Q * (C (c i) + C a * X i) +
      (∑ j, C (eval c (pderiv j P)) * X j) * X i,fun z => ?_⟩
    have hlin : (∑ j, eval c (pderiv j (P * X i)) * z j) =
        (∑ j, eval c (pderiv j P) * z j) * c i + eval c P * z i := by
      simp only [pderiv_mul,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [pderiv_X_of_ne (Ne.symm hji)]
        · simp
    rw [hlin,map_mul,hq,eval_X,map_mul,eval_X]
    simp only [map_add,map_mul,map_sum,eval_X,eval_C]
    ring

end DML.Local
