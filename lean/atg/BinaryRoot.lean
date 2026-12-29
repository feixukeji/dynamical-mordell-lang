module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace DML.Segre

theorem binary_root {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {m : ℕ}
    (hm : 0 < m) (P : MvPolynomial (Fin 2) K)
    (hp : ∀ (v : Fin 2 → K) (t : K),
      MvPolynomial.eval (t • v) P = t^m * MvPolynomial.eval v P) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ MvPolynomial.eval v P = 0 := by
  classical
  by_contra hn
  have hn' (v : Fin 2 → K) (hv : v ≠ 0) : MvPolynomial.eval v P ≠ 0 :=
    fun h => hn ⟨v, hv, h⟩
  have chart (g : Fin 2 → Polynomial K)
      (hg : ∀ t, (fun i => Polynomial.eval t (g i)) ≠ 0) (s t : K) :
      MvPolynomial.eval (fun i => Polynomial.eval s (g i)) P =
        MvPolynomial.eval (fun i => Polynomial.eval t (g i)) P := by
    let q := MvPolynomial.eval₂Hom Polynomial.C g P
    have he (x : K) : Polynomial.eval x q =
        MvPolynomial.eval (fun i => Polynomial.eval x (g i)) P := by
      change (Polynomial.evalRingHom x) (MvPolynomial.eval₂ Polynomial.C g P) = _
      rw [MvPolynomial.eval₂_comp_left]
      have hc : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K := by ext; simp
      rw [hc]
      rfl
    have hq : q.degree = 0 := by
      by_contra hh
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hh
      exact hn' _ (hg x) (he x ▸ hx)
    rw [← he s, ← he t, Polynomial.eq_C_of_degree_eq_zero hq]
    simp
  have h1 := chart ![Polynomial.X, 1] (by
    intro t hh
    have := congrFun hh 1
    simp at this) 2 1
  have h2 := chart ![1, Polynomial.X] (by
    intro t hh
    have := congrFun hh 0
    simp at this) (1 / 2) 1
  have f1 (t : K) : (fun i => Polynomial.eval t (![Polynomial.X, 1] i)) = ![t, 1] := by
    ext i
    fin_cases i <;> simp
  have f2 (t : K) : (fun i => Polynomial.eval t (![1, Polynomial.X] i)) = ![1, t] := by
    ext i
    fin_cases i <;> simp
  rw [f1, f1] at h1
  rw [f2, f2] at h2
  have h1' : MvPolynomial.eval ![2, 1] P = MvPolynomial.eval ![1, 1] P := h1
  have h2' : MvPolynomial.eval ![1, 1 / 2] P = MvPolynomial.eval ![1, 1] P := h2
  have hv : ( ![1, 1 / 2] : Fin 2 → K) ≠ 0 := by
    intro hh
    have := congrFun hh 0
    simp at this
  have he : (2 : K) • (![1, 1 / 2] : Fin 2 → K) = ![2, 1] := by
    ext i
    fin_cases i <;> simp
  have hh := hp ![1, 1 / 2] 2
  rw [he] at hh
  have hn0 := hn' _ hv
  have ht : (2 : K)^m = 1 := by
    rw [h1', ← h2'] at hh
    apply (mul_right_cancel₀ hn0)
    rw [one_mul]
    simpa using hh.symm
  have ht' : (2 : ℕ)^m ≠ 1 := by
    exact ne_of_gt (by simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2) hm))
  exact ht' (by exact_mod_cast ht)

end DML.Segre
