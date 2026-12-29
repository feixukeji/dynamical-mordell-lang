import BoundaryPeriodWord
import BoundaryArithmetic

/-! The arithmetic obstruction when one member of a two-cycle has
full first-step order. The two-step residue polynomial then has
one critical point and degree d squared. -/
noncomputable section
namespace DML.ProjectivePlane
open Function DML.Ramification

variable {K : Type} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
private theorem alternating_even (P Q : K → K) (n : ℕ) (x : K) :
    (alternatingStep P Q)^[2*n] (x,0) = ((Q ∘ P)^[n] x,0) ∧
    (alternatingStep P Q)^[2*n] (x,1) = ((P ∘ Q)^[n] x,1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h0 : (alternatingStep P Q)^[2] (x,0) = (Q (P x),0) := by
      rw [iterate_succ_apply',iterate_one]
      simp [alternatingStep]
    have h1 : (alternatingStep P Q)^[2] (x,1) = (P (Q x),1) := by
      rw [iterate_succ_apply',iterate_one]
      simp [alternatingStep]
    constructor
    · rw [Nat.mul_succ,iterate_add_apply,h0,iterate_succ_apply]
      exact (ih _).1
    · rw [Nat.mul_succ,iterate_add_apply,h1,iterate_succ_apply]
      exact (ih _).2

omit [CharZero K] in
private theorem zero_both_periodic (P Q : K → K) (hP : P 0 = 0)
    (h : ∃ n : ℕ, 0 < n ∧
    ∃ j : Fin 2, (alternatingStep P Q)^[n] (0,j) = (0,j)) :
    ∃ n : ℕ, 0 < n ∧ (P ∘ Q)^[n] 0 = 0 := by
  obtain ⟨n,hn,j,hj⟩ := h
  have h2 : (alternatingStep P Q)^[2*n] (0,j) = (0,j) := by
    rw [Nat.mul_comm,iterate_mul]
    exact iterate_fixed hj 2
  fin_cases j
  · change (alternatingStep P Q)^[2*n] (0,0) = (0,0) at h2
    have hzero := (alternating_even P Q n 0).1
    rw [h2] at hzero
    have hh : (Q ∘ P)^[n] 0 = 0 := (congrArg Prod.fst hzero).symm
    refine ⟨n,hn,?_⟩
    have sc : Semiconj P (Q ∘ P) (P ∘ Q) := fun _ => rfl
    have he := sc.iterate_right n 0
    change P ((Q ∘ P)^[n] 0) = (P ∘ Q)^[n] (P 0) at he
    rwa [hh,hP,eq_comm] at he
  · change (alternatingStep P Q)^[2*n] (0,1) = (0,1) at h2
    have hzero := (alternating_even P Q n 0).2
    rw [h2] at hzero
    exact ⟨n,hn,(congrArg Prod.fst hzero).symm⟩

theorem alternating_arithmetic {d : ℕ} (hd : 1 < d)
    {a b u A v : K} (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hA : A ≠ 0) (hv : v ≠ 0)
    (h : ∃ n : ℕ, 0 < n ∧ ∃ j : Fin 2,
      (alternatingStep (fun x => (A*x)^d / v) (fun x => (a*x+b)^d/u))^[n] (0,j) = (0,j)) :
    let c := a * b^(d*d-1) / (v*u^d/A^d)
    criticalOrbit (d*d) c ∧ IsIntegral ℤ c ∧ IsIntegral ℤ c⁻¹ ∧
      ∀ r : ℚ, c = algebraMap ℚ K r → c = -1 := by
  intro c
  let P : K → K := fun x => (A*x)^d/v
  let Q : K → K := fun x => (a*x+b)^d/u
  have hP : P 0 = 0 := by simp [P,zero_pow (by omega : d ≠ 0)]
  have he : P ∘ Q = fun x => (a*x+b)^(d*d)/(v*u^d/A^d) := by
    funext x
    dsimp [P,Q]
    rw [mul_pow,div_pow,← pow_mul]
    field_simp
  have hv' : v*u^d/A^d ≠ 0 := div_ne_zero (mul_ne_zero hv (pow_ne_zero _ hu)) (pow_ne_zero _ hA)
  obtain ⟨n,hn,hn'⟩ := zero_both_periodic P Q hP h
  rw [he] at hn'
  have hdd : 1 < d*d := by nlinarith
  have hh : criticalOrbit (d*d) c := (critical_cycle_iff hdd ha hb hv').mp ⟨n,hn,hn'⟩
  obtain ⟨h1,h2⟩ := critical_integer c (d*d) hdd hh
  exact ⟨hh,h1,h2,fun r hr => hr ▸ critical_rational r (d*d) hdd (hr ▸ hh)⟩

end DML.ProjectivePlane
