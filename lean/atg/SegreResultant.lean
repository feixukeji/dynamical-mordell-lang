module
public import SegreForms
public import SliceResultant
public import SliceDegree
public import BinaryRoot

@[expose] public noncomputable section
namespace DML.Segre
open Polynomial MvPolynomial

private def chart {K : Type} [Field K] (g : Fin 2 → Polynomial (MvPolynomial (Fin 2) K)) :
    Quad K →+* Polynomial (MvPolynomial (Fin 2) K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Sum.elim g (fun i => Polynomial.C (MvPolynomial.X i)))

private theorem chart_eval {K : Type} [Field K]
    (g : Fin 2 → Polynomial (MvPolynomial (Fin 2) K)) (x y : V2 K) (t : K)
    (hg : ∀ i, ((g i).map (MvPolynomial.eval y)).eval t = x i) (P : Quad K) :
    ((chart g P).map (MvPolynomial.eval y)).eval t = ev x y P := by
  have he : (Polynomial.evalRingHom t).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval y)).comp (chart g)) = ev x y := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [chart, ev]
    · intro i
      cases i with
      | inl i => simpa [chart, ev] using hg i
      | inr i => simp [chart, ev]
  exact DFunLike.congr_fun he P

private def leftChart {K : Type} [Field K] : Fin 2 → Polynomial (MvPolynomial (Fin 2) K) :=
  ![Polynomial.X, 1]

private def rightChart {K : Type} [Field K] : Fin 2 → Polynomial (MvPolynomial (Fin 2) K) :=
  ![1, Polynomial.X]

private def pa {K : Type} [Field K] (P : Quad K) (y : V2 K) : Polynomial K :=
  (chart leftChart P).map (MvPolynomial.eval y)

private def pb {K : Type} [Field K] (P : Quad K) (y : V2 K) : Polynomial K :=
  (chart rightChart P).map (MvPolynomial.eval y)

private theorem pa_eval {K : Type} [Field K] (P : Quad K) (y : V2 K) (t : K) :
    (pa P y).eval t = ev ![t,1] y P := by
  apply chart_eval
  intro i
  fin_cases i <;> simp [leftChart]

private theorem pb_eval {K : Type} [Field K] (P : Quad K) (y : V2 K) (t : K) :
    (pb P y).eval t = ev ![1,t] y P := by
  apply chart_eval
  intro i
  fin_cases i <;> simp [rightChart]

private theorem pa_degree {K : Type} [Field K] [Infinite K] {P : Quad K} {m n : ℕ}
    (hp : Bi P m n) (y : V2 K) :
    (pa P y).natDegree ≤ m ∧ (pa P y).coeff m = ev ![1,0] y P := by
  have hh (t : K) (ht : t ≠ 0) : (pa P y).eval t = t^m * (pb P y).eval t⁻¹ := by
    rw [pa_eval, pb_eval]
    have he : t • (![1,t⁻¹] : V2 K) = ![t,1] := by
      ext i
      fin_cases i <;> simp [ht]
    simpa [he] using hp ![1,t⁻¹] y t 1
  obtain ⟨hd, hc⟩ := DML.ProjectivePlane.slice_degree (pa P y) (pb P y) m hh
  exact ⟨hd, hc.trans (pb_eval P y 0)⟩

private theorem pa_scale {K : Type} [Field K] [Infinite K] {P : Quad K} {m n : ℕ}
    (hp : Bi P m n) (y : V2 K) (s : K) :
    pa P (s • y) = Polynomial.C (s^n) * pa P y := by
  apply Polynomial.funext
  intro t
  rw [pa_eval, Polynomial.eval_mul, Polynomial.eval_C, pa_eval]
  simpa using hp ![t,1] y 1 s

private def res {K : Type} [Field K] (A B : Quad K) (m : ℕ) : MvPolynomial (Fin 2) K :=
  Polynomial.resultant (chart leftChart A) (chart leftChart B) m m

private theorem res_eval {K : Type} [Field K] (A B : Quad K) (m : ℕ) (y : V2 K) :
    MvPolynomial.eval y (res A B m) = Polynomial.resultant (pa A y) (pa B y) m m := by
  exact (Polynomial.resultant_map_map _ _ m m (MvPolynomial.eval y)).symm

theorem biform_split {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {A B : Quad K} {m n : ℕ}
    (ha : Bi A m n) (hb : Bi B m n)
    (h : ∀ x y : V2 K, x ≠ 0 → y ≠ 0 → ev x y A ≠ 0 ∨ ev x y B ≠ 0) :
    m = 0 ∨ n = 0 := by
  classical
  by_cases hm : m = 0
  · exact Or.inl hm
  by_cases hn : n = 0
  · exact Or.inr hn
  have hne (y : V2 K) (hy : y ≠ 0) : MvPolynomial.eval y (res A B m) ≠ 0 := by
    rw [res_eval]
    have hi : ( ![1,0] : V2 K) ≠ 0 := by
      intro hh
      have := congrFun hh 0
      simp at this
    have ht (t : K) : ( ![t,1] : V2 K) ≠ 0 := by
      intro hh
      have := congrFun hh 1
      simp at this
    obtain ⟨had, hac⟩ := pa_degree ha y
    obtain ⟨hbd, hbc⟩ := pa_degree hb y
    exact DML.ProjectivePlane.slice_resultant_ne _ _ m had hbd
      (by rw [hac,hbc]; exact h _ _ hi hy)
      (fun t => by rw [pa_eval,pa_eval]; exact h _ _ (ht t) hy)
  have hs (y : V2 K) (s : K) :
      MvPolynomial.eval (s • y) (res A B m) = s^(n*m+n*m) * MvPolynomial.eval y (res A B m) := by
    rw [res_eval, pa_scale ha, pa_scale hb, Polynomial.resultant_C_mul_left,
      Polynomial.resultant_C_mul_right, res_eval]
    rw [pow_add, pow_mul]
    ring
  obtain ⟨y, hy, he⟩ := binary_root (show 0 < n*m+n*m by positivity) (res A B m) hs
  exact False.elim (hne y hy he)

end DML.Segre
