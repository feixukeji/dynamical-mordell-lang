module
public import FixedStalk
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section
namespace DML.ProjectivePlane
open Function

private theorem map_iter_pow {R : Type} [CommRing R] (φ : R →+* R)
    (I : Ideal R) (k n : ℕ) :
    ((fun J : Ideal R => J.map φ)^[k] (I^n)) =
      (((fun J : Ideal R => J.map φ)^[k] I)^n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, Ideal.map_pow, iterate_succ_apply']

theorem iterate_order {R : Type} [CommRing R] (φ : R →+* R)
    (M : Ideal R) (a : R) (d : ℕ)
    (ha : a ∈ M) (hM : M.map φ ≤ M)
    (h1 : M.map φ ≤ M^d ⊔ Ideal.span {a})
    (h2 : (Ideal.span {a}).map φ ≤ (Ideal.span {a})^d) (k : ℕ) :
    (fun J : Ideal R => J.map φ)^[k+1] M ≤ M^(d^k) := by
  let g : Ideal R → Ideal R := fun J => J.map φ
  have mono : Monotone g := fun _ _ h => Ideal.map_mono h
  have hpow (I : Ideal R) (k n : ℕ) : g^[k] (I^n) = (g^[k] I)^n :=
    map_iter_pow φ I k n
  have hsup (I J : Ideal R) (k : ℕ) : g^[k] (I ⊔ J) = g^[k] I ⊔ g^[k] J := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, show g _ = _ from Ideal.map_sup ..,
        iterate_succ_apply', iterate_succ_apply']
  have ha' : Ideal.span {a} ≤ M := by
    rw [Ideal.span_le]
    simpa using ha
  have hsmall (k : ℕ) : g^[k] (Ideal.span {a}) ≤ (Ideal.span {a})^(d^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      calc
        g (g^[k] (Ideal.span {a})) ≤ g ((Ideal.span {a})^(d^k)) := mono ih
        _ = (g (Ideal.span {a}))^(d^k) := Ideal.map_pow ..
        _ ≤ ((Ideal.span {a})^d)^(d^k) := pow_le_pow_left' h2 _
        _ = _ := by rw [← pow_mul, pow_succ, Nat.mul_comm d]
  have hmono (k : ℕ) : Monotone (g^[k]) := mono.iterate _
  change g^[k+1] M ≤ _
  induction k with
  | zero => simpa using hM
  | succ k ih =>
    rw [iterate_succ_apply]
    calc
      g^[k+1] (g M) ≤ g^[k+1] (M^d ⊔ Ideal.span {a}) := hmono _ h1
      _ = (g^[k+1] M)^d ⊔ g^[k+1] (Ideal.span {a}) := by rw [hsup, hpow]
      _ ≤ M^(d^(k+1)) := by
        apply sup_le
        · rw [pow_succ, pow_mul]
          exact pow_le_pow_left' ih _
        · exact (hsmall _).trans (pow_le_pow_left' ha' _)

end DML.ProjectivePlane
