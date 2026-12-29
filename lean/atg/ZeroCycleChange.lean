import TransverseCoefficients

/-! The cycle condition survives both rescaling of the transverse
quotient and arbitrary field embeddings. -/
noncomputable section
namespace DML.ProjectivePlane
open Function

variable {K : Type} [Field K]

def zeroCycle (d : ℕ) (a b u : K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (fun x => (a*x+b)^d / u)^[n] 0 = 0

theorem zeroCycle_change {F : Type} [Field F] (e : K →+* F) (d : ℕ) (a b u : K) :
    zeroCycle d (e a) (e b) (e u) ↔ zeroCycle d a b u := by
  have h : Semiconj e (fun x => (a*x+b)^d / u) (fun x => (e a*x+e b)^d / e u) :=
    fun x => by simp
  unfold zeroCycle
  refine exists_congr fun n => and_congr_right fun _ => ?_
  have hh := h.iterate_right n 0
  rw [map_zero] at hh
  rw [← hh, map_eq_zero_iff e e.injective]

theorem zeroCycle_scale {d : ℕ} {a b u a' b' u' L A : K}
    (hL : L ≠ 0) (hA : A ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h1 : u'*L^d = L*u) (h2 : a'*A^d = A*a) (h3 : L*b' = A*b) :
    zeroCycle d a' b' u' ↔ zeroCycle d a b u := by
  let c := A^d / L
  have hn : c ≠ 0 := div_ne_zero (pow_ne_zero d hA) hL
  have h : Semiconj (fun x => c*x) (fun x => (a*x+b)^d / u)
      (fun x => (a'*x+b')^d / u') := by
    intro x
    have he : a'*(c*x)+b' = A*(a*x+b)/L := by
      unfold c
      field_simp
      linear_combination x * h2 + h3
    dsimp
    rw [he,div_pow,mul_pow]
    unfold c
    field_simp
    ring_nf
    rw [mul_comm (L^d),h1]
  unfold zeroCycle
  refine exists_congr fun n => and_congr_right fun _ => ?_
  have hh := h.iterate_right n 0
  simp only [mul_zero] at hh
  rw [← hh,mul_eq_zero,or_iff_right hn]

end DML.ProjectivePlane
