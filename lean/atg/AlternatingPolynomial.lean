import AlternatingArithmetic

/-! Two nonzero transverse constant terms can also be normalized.
Returning zero gives a nonzero polynomial equation in the two
normalized coefficients, with constant coefficient one. -/
noncomputable section
namespace DML.ProjectivePlane
open Function DML.Ramification MvPolynomial

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem alternating_normalized {d : ℕ}
    {a b u A B v : K} (hb : b ≠ 0) (hB : B ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∃ n : ℕ, 0<n ∧ ∃ j : Fin 2,
      (alternatingStep (fun x => (a*x+b)^d/u) (fun x => (A*x+B)^d/v))^[n] (0,j) = (0,j)) :
    let c := A*b^d/(B*u)
    let C := a*B^d/(b*v)
    ∃ n : ℕ, 0<n ∧ ∃ j : Fin 2,
      (alternatingStep (fun x => 1+c*x^d) (fun x => 1+C*x^d))^[n] (1,j) = (1,j) := by
  intro c C
  let T : K × Fin 2 → K × Fin 2 := fun x =>
    (if x.2 = 0 then (a*x.1+b)/b else (A*x.1+B)/B,x.2)
  have he : Semiconj T
      (alternatingStep (fun x => (a*x+b)^d/u) (fun x => (A*x+B)^d/v))
      (alternatingStep (fun x => 1+c*x^d) (fun x => 1+C*x^d)) := by
    rintro ⟨x,j⟩
    fin_cases j <;> simp [alternatingStep,T,c,C,div_pow] <;> field_simp <;> ring
  obtain ⟨n,hn,j,hj⟩ := h
  have ht : T (0,j) = (1,j) := by
    unfold T
    simp [hb,hB]
  exact ⟨n,hn,j,by
    have hh := he.iterate_right n (0,j)
    rw [hj,ht] at hh
    exact hh.symm⟩

omit [CharZero K] in
theorem normalized_zero_of_periodic_one {d : ℕ} (hd : 0<d)
    {c C : K} (hc : c ≠ 0) (hC : C ≠ 0)
    (h : ∃ n : ℕ, 0<n ∧ ∃ j : Fin 2,
      (alternatingStep (fun x => 1+c*x^d) (fun x => 1+C*x^d))^[n] (1,j) = (1,j)) :
    ∃ n : ℕ, 0<n ∧ ∃ j : Fin 2,
      (alternatingStep (fun x => 1+c*x^d) (fun x => 1+C*x^d))^[n] (0,j) = (0,j) := by
  let F := alternatingStep (fun x => 1+c*x^d) (fun x => 1+C*x^d)
  obtain ⟨n,hn,j,hj⟩ := h
  let k : Fin 2 := if j = 0 then 1 else 0
  have hk : F (0,k) = (1,j) := by
    fin_cases j <;> norm_num [F,k,alternatingStep,zero_pow hd.ne']
  have hpre (x : K × Fin 2) (he : F x = (1,j)) : x = (0,k) := by
    rcases x with ⟨x,i⟩
    fin_cases j <;> fin_cases i <;> simp [F,k,alternatingStep, hc,hC,pow_eq_zero_iff hd.ne'] at he ⊢ <;> assumption
  refine ⟨n,hn,k,hpre _ ?_⟩
  rw [← iterate_succ_apply' F n (0,k),iterate_succ_apply,hk]
  exact hj

end DML.ProjectivePlane
