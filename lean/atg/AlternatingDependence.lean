import AlternatingPolynomial

noncomputable section
namespace DML.ProjectivePlane
open Function MvPolynomial DML.Ramification

private theorem alternating_poly_step {K : Type} [Field K] (c C : K) (d : ℕ) :
    Semiconj (fun x : MvPolynomial (Fin 2) ℤ × Fin 2 =>
      ((aeval ![c,C] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) x.1, x.2))
      (alternatingStep (fun x => 1 + X 0 * x^d) (fun x => 1 + X 1 * x^d))
      (alternatingStep (fun x => 1+c*x^d) (fun x => 1+C*x^d)) := by
  rintro ⟨x,j⟩
  fin_cases j <;> simp [alternatingStep]

theorem alternating_period_polynomial {K : Type} [Field K] (d : ℕ)
    (c C : K) (_hd : 0 < d)
    (h : ∃ n : ℕ, 0 < n ∧ ∃ j : Fin 2,
      (alternatingStep (fun x => 1+c*x^d) (fun x => 1+C*x^d))^[n] (0,j) = (0,j)) :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ constantCoeff P = 1 ∧
      (aeval ![c,C] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) P = 0 := by
  classical
  let G := alternatingStep (fun x : MvPolynomial (Fin 2) ℤ => 1 + X 0 * x^d)
    (fun x => 1 + X 1 * x^d)
  obtain ⟨n,hn,j,hj⟩ := h
  let P := (G^[n] (0,j)).1
  have hconst : constantCoeff P = 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp only [P]
    rw [iterate_succ_apply']
    unfold G alternatingStep
    split <;> simp
  have heval : (aeval ![c,C] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) P = 0 := by
    have hh := ((alternating_poly_step c C d).iterate_right n) (0,j)
    simp only [map_zero] at hh
    rw [hj] at hh
    have hh' := congrArg Prod.fst hh
    simpa only [P, G, map_zero] using hh'
  exact ⟨P,fun hp => by rw [hp, map_zero] at hconst; exact zero_ne_one hconst,
    hconst,heval⟩

theorem alternating_coeff_dependence {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    {a b u A B v : K} (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hv : v ≠ 0)
    (h : ∃ n : ℕ, 0 < n ∧ ∃ j : Fin 2,
      (alternatingStep (fun x => (a*x+b)^d/u) (fun x => (A*x+B)^d/v))^[n] (0,j) = (0,j)) :
    let c := A*b^d/(B*u)
    let C := a*B^d/(b*v)
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ constantCoeff P = 1 ∧
      (aeval ![c,C] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) P = 0 := by
  dsimp only
  have h1 := alternating_normalized hb hB hu hv h
  have hc : A*b^d/(B*u) ≠ 0 :=
    div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) (mul_ne_zero hB hu)
  have hC : a*B^d/(b*v) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hB)) (mul_ne_zero hb hv)
  exact alternating_period_polynomial d _ _ hd (normalized_zero_of_periodic_one hd hc hC h1)

end DML.ProjectivePlane
