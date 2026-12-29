module

public import SegreScale

/-! After factoring a rank-one matrix of biforms, the two entries
of each factor have matching bidegrees. -/
@[expose] public noncomputable section
namespace DML.Segre
open MvPolynomial

variable {K : Type} [Field K]
def leftSide : Ix → Bool := Sum.elim (fun _ => true) (fun _ => false)
def rightSide : Ix → Bool := Sum.elim (fun _ => false) (fun _ => true)

variable {P Q : Quad K} {m n : ℕ}

theorem Bi.left (h : Bi P m n) : Scales leftSide P m := by
  intro z t
  have he : Sum.elim (t • (z ∘ Sum.inl)) ((1:K) • (z ∘ Sum.inr)) = dilate leftSide t z := by
    funext i; cases i <;> simp [dilate,leftSide]
  have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simpa only [ev,he,e,one_pow,mul_one] using h (z ∘ Sum.inl) (z ∘ Sum.inr) t 1

theorem Bi.right (h : Bi P m n) : Scales rightSide P n := by
  intro z t
  have he : Sum.elim ((1:K) • (z ∘ Sum.inl)) (t • (z ∘ Sum.inr)) = dilate rightSide t z := by
    funext i; cases i <;> simp [dilate,rightSide]
  have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simpa only [ev,he,e,one_pow,one_mul] using h (z ∘ Sum.inl) (z ∘ Sum.inr) 1 t

theorem bi_of_scales (h : Scales leftSide P m) (k : Scales rightSide P n) :
    Bi P m n := by
  intro x y t s
  have e : Sum.elim (t • x) (s • y) =
      dilate leftSide t (dilate rightSide s (Sum.elim x y)) := by
    funext i; cases i <;> simp [dilate,leftSide,rightSide]
  rw [ev,ev,e,h,k,mul_assoc]

variable [Infinite K]

theorem Bi.factor (h : Bi (P*Q) m n) (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ r k, Bi P r k := by
  obtain ⟨r,hr⟩ := h.left.factor (mul_ne_zero hp hq)
  obtain ⟨k,hk⟩ := h.right.factor (mul_ne_zero hp hq)
  exact ⟨r,k,bi_of_scales hr hk⟩

theorem matching_degrees {a b c e : Quad K} {d : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hac : Bi (a*c) d d) (hae : Bi (a*e) d d)
    (hbc : Bi (b*c) d d) (hbe : Bi (b*e) d d) :
    ∃ m n, m ≤ d ∧ n ≤ d ∧ Bi a m n ∧ Bi b m n ∧
      Bi c (d-m) (d-n) ∧ Bi e (d-m) (d-n) := by
  obtain ⟨m,n,hA⟩ := hac.factor ha hc
  obtain ⟨r,k,hB⟩ := hbe.factor hb he
  obtain ⟨p,q,hC⟩ := (show Bi (c*a) d d by rwa [mul_comm]).factor hc ha
  obtain ⟨s,t,hE⟩ := (show Bi (e*a) d d by rwa [mul_comm]).factor he ha
  obtain ⟨h₁,h₂⟩ := (hA.mul hC).unique hac (mul_ne_zero ha hc)
  obtain ⟨h₃,h₄⟩ := (hA.mul hE).unique hae (mul_ne_zero ha he)
  obtain ⟨h₅,h₆⟩ := (hB.mul hC).unique hbc (mul_ne_zero hb hc)
  refine ⟨m,n,by omega,by omega,hA,?_,?_,?_⟩
  · rwa [show m = r by omega,show n = k by omega]
  · rwa [show d-m = p by omega,show d-n = q by omega]
  · rwa [show d-m = s by omega,show d-n = t by omega]

omit [Infinite K] in
theorem Bi.first_only (h : Bi P m 0) (x y : V2 K) : ev x y P = ev x 0 P := by
  simpa using (h x y 1 0).symm

omit [Infinite K] in
theorem Bi.second_only (h : Bi P 0 n) (x y : V2 K) : ev x y P = ev 0 y P := by
  simpa using (h x y 0 1).symm

end DML.Segre
