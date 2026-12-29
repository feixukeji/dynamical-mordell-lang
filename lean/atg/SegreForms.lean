module

public import LinearTransport
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! Biforms of two binary arguments. Their bidegree is expressed
by the two independent scaling actions. -/
@[expose] public noncomputable section
namespace DML.Segre
open MvPolynomial

variable {K : Type} [Field K]

abbrev V2 (K : Type) := Fin 2 → K
abbrev Ix := Fin 2 ⊕ Fin 2
abbrev Quad (K : Type) [Field K] := MvPolynomial Ix K

def ev (x y : V2 K) : Quad K →+* K := MvPolynomial.eval (Sum.elim x y)
def Bi (P : Quad K) (m n : ℕ) : Prop :=
  ∀ (x y : V2 K) (t s : K), ev (t • x) (s • y) P = t^m * s^n * ev x y P

theorem ev_ext [Infinite K] {P Q : Quad K} (h : ∀ x y, ev x y P = ev x y Q) : P = Q := by
  apply MvPolynomial.funext
  intro z
  have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simpa only [ev,e] using h (z ∘ Sum.inl) (z ∘ Sum.inr)

theorem ev_ne [Infinite K] {P : Quad K} (hp : P ≠ 0) : ∃ x y, ev x y P ≠ 0 := by
  by_contra! h
  exact hp (ev_ext (fun x y => (h x y).trans (map_zero _).symm))

variable {m n r k : ℕ} {P Q : Quad K}

theorem Bi.mul (hp : Bi P m n) (hq : Bi Q r k) : Bi (P*Q) (m+r) (n+k) := by
  intro x y t s
  rw [map_mul,hp,hq,map_mul,pow_add,pow_add]
  ring

theorem Bi.add (hp : Bi P m n) (hq : Bi Q m n) : Bi (P+Q) m n := by
  intro x y t s
  rw [map_add,hp,hq,map_add,mul_add]

theorem Bi.sub (hp : Bi P m n) (hq : Bi Q m n) : Bi (P-Q) m n := by
  intro x y t s
  rw [map_sub,hp,hq,map_sub,mul_sub]

theorem Bi.smul (hp : Bi P m n) (c : K) : Bi (C c * P) m n := by
  intro x y t s
  rw [map_mul,hp,map_mul]
  simp only [ev,eval_C]
  ring

theorem Bi.pow (hp : Bi P m n) (d : ℕ) : Bi (P^d) (m*d) (n*d) := by
  intro x y t s
  rw [map_pow,hp,map_pow,mul_pow,mul_pow,pow_mul,pow_mul]

theorem Bi.unique [Infinite K] (hp : Bi P m n) (hq : Bi P r k) (hne : P ≠ 0) :
    m = r ∧ n = k := by
  obtain ⟨x,y,h⟩ := ev_ne hne
  have eq (t s : K) : t^m * s^n = t^r * s^k :=
    mul_right_cancel₀ h ((hp x y t s).symm.trans (hq x y t s))
  have aux (a b : ℕ) (he : ∀ t : K, t^a = t^b) : a = b := by
    have hh : (Polynomial.X : Polynomial K)^a = Polynomial.X^b := by
      apply Polynomial.funext
      intro t; simpa using he t
    simpa using congrArg Polynomial.natDegree hh
  exact ⟨aux _ _ (fun t => by simpa using eq t 1),aux _ _ (fun s => by simpa using eq 1 s)⟩

end DML.Segre
