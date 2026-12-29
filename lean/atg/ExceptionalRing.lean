module
public import ExceptionalFractions

@[expose] public noncomputable section
namespace DML.Eigen

set_option backward.isDefEq.respectTransparency false in
theorem exceptional_ring {K F : Type} [Field K] [Field F] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (x y : F)
    (h : IntermediateField.adjoin K ({x,y} : Set F) = ⊤) (hy : V y = 1)
    (hr : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval (x/y) P) = 0) (a : F) :
    0 ≤ V a ↔ ∃ P Q : Polynomial (Polynomial K), ¬ Polynomial.X ∣ Q ∧
      a = evaluateChart (K := K) (x/y) y P / evaluateChart (K := K) (x/y) y Q := by
  classical
  let φ := evaluateChart (K := K) (x/y) y
  have hy0 : y ≠ 0 := by
    intro he
    rw [he, V.map_zero] at hy
    exact (by decide : (⊤ : WithTop ℤ) ≠ 1) hy
  have hval (Q : Polynomial (Polynomial K)) (hQ : Q ≠ 0) :
      V (φ Q) = ↑(Q.natTrailingDegree : ℤ) := value_evaluateChart V y (x/y) hy hr Q hQ
  constructor
  · intro ha
    by_cases ha0 : a = 0
    · exact ⟨0, 1, (by intro hh; have := Polynomial.X_dvd_iff.mp hh; simp at this), by simp [ha0]⟩
    obtain ⟨P,Q,he⟩ := exceptional_fractions x y hy0 h a
    change a = φ P / φ Q at he
    have hQv : φ Q ≠ 0 := by
      intro hQ
      exact ha0 (by rw [he, hQ, div_zero])
    have hPv : φ P ≠ 0 := by
      intro hP
      exact ha0 (by rw [he, hP, zero_div])
    have hQ : Q ≠ 0 := fun hQ => hQv (by rw [hQ, map_zero])
    have hP : P ≠ 0 := fun hP => hPv (by rw [hP, map_zero])
    have hle : Q.natTrailingDegree ≤ P.natTrailingDegree := by
      rw [he, V.map_div, hval P hP, hval Q hQ] at ha
      change (↑(0 : ℤ) : WithTop ℤ) ≤ ↑((P.natTrailingDegree : ℤ) - Q.natTrailingDegree) at ha
      have hh : (0 : ℤ) ≤ (P.natTrailingDegree : ℤ) - Q.natTrailingDegree :=
        WithTop.coe_nonneg.mp ha
      omega
    have hdP : Polynomial.X ^ Q.natTrailingDegree ∣ P :=
      (pow_dvd_pow _ hle).trans (trailingDegree_order P hP).1
    let N := Q.natTrailingDegree
    obtain ⟨P', hPe⟩ := hdP
    obtain ⟨Q', hQe⟩ := (trailingDegree_order Q hQ).1
    change P = Polynomial.X ^ N * P' at hPe
    change Q = Polynomial.X ^ N * Q' at hQe
    have hN : ¬ Polynomial.X ^ (N+1) ∣ Q := (trailingDegree_order Q hQ).2
    have hQ' : ¬ Polynomial.X ∣ Q' := by
      intro hd
      apply hN
      obtain ⟨r, hr'⟩ := hd
      refine ⟨r, ?_⟩
      rw [hQe, hr', pow_succ]
      ring
    refine ⟨P', Q', hQ', ?_⟩
    have hxv : φ (Polynomial.X ^ N) ≠ 0 := by
      rw [map_pow, show φ Polynomial.X = y by simp [φ, evaluateChart]]
      exact pow_ne_zero _ hy0
    change a = φ P' / φ Q'
    rw [hPe, hQe, map_mul, map_mul, mul_div_mul_left _ _ hxv] at he
    exact he
  · rintro ⟨P,Q,hQ,he⟩
    change a = φ P / φ Q at he
    have hQ0 : Q ≠ 0 := fun h => hQ (h ▸ dvd_zero _)
    have hQd : Q.natTrailingDegree = 0 := by
      by_contra hh
      exact hQ ((dvd_pow_self _ hh).trans (trailingDegree_order Q hQ0).1)
    have hvQ : V (φ Q) = 0 := by rw [hval Q hQ0, hQd]; rfl
    by_cases hP : P = 0
    · rw [he, hP, map_zero, zero_div, V.map_zero]
      exact le_top
    · rw [he, V.map_div, hvQ, hval P hP]
      simp

end DML.Eigen
