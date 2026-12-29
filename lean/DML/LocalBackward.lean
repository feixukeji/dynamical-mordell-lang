module

public import DML.History
public import DML.Precision

/-! Section 12.4. Instead of an idempotent on a completed ring we use all
the predecessor coordinates. Over a finite residue ring the powers of a
matrix eventually repeat, even when it is singular. -/
@[expose] public section
namespace DML.Local
open History Matrix Function
variable {K R S ι : Type*} [NormedField K] [CommRing R] {v : ι → S → K}
    [Fintype ι] [DecidableEq ι] {d : R}

theorem eventual_difference (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    {k : Type*} [CommRing k] [Finite k] (red : R →+* k)
    (hker : ∀ b, red b = 0 → d ∣ b) (A : Matrix ι ι R)
    (G : S → S) (H : ι → S → K) (hH : ∀ i, Expr v (H i))
    (hG : ∀ i x, v i (G x) = (∑ j, φ (A i j) * v j x) + φ d * H i x) :
    ∃ m q : ℕ, 0 < q ∧ ∀ i, ∃ F, Expr v F ∧ ∀ z,
      v i (G^[q+m] z) = v i (G^[m] z) + φ d * F z := by
  obtain ⟨m,q,hq,he⟩ := repeat_pair
    (not_injective_infinite_finite (fun n : ℕ => red.mapMatrix (A^n)))
  have hd (i j : ι) : ∃ b : R, (A^(q+m)) i j - (A^m) i j = d*b := by
    apply hker
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun M : Matrix ι ι k => M i j) he
  choose B hB using hd
  refine ⟨m,q,hq,fun i => ?_⟩
  obtain ⟨F,hF,hf⟩ := lift_iterate (hφ d) φ hφ A G H hH hG (q+m) i
  obtain ⟨J,hJ,hj⟩ := lift_iterate (hφ d) φ hφ A G H hH hG m i
  have hs := Expr.sum Finset.univ (fun j x => φ (B i j) * v j x)
    (fun j => (Expr.const _ (hφ _)).mul (Expr.coord (v := v) j))
  have hn : Expr v (fun x => -J x) := by
    simpa only [neg_one_mul] using (Expr.const (v := v) (-1 : K) (by simp)).mul hJ
  refine ⟨_,(hs.add hF).add hn,fun z => ?_⟩
  have hcoef (j) : φ ((A^(q+m)) i j) =
      φ ((A^m) i j) + φ d * φ (B i j) := by
    rw [sub_eq_iff_eq_add'.mp (hB i j),map_add,map_mul]
  rw [hf,hj]
  simp_rw [hcoef,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CharZero K]

/-- Local backward criterion in an integral coordinate chart with affine
reduction. A constant coordinate can encode the translation term. -/
theorem backward_dml [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1)
    (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    {k : Type*} [CommRing k] [Finite k] (red : R →+* k)
    (hker : ∀ b, red b = 0 → d ∣ b) (A : Matrix ι ι R)
    (hne : φ d ≠ 0) (hlt : ‖φ d‖ < 1)
    (G : S → S) (cont : Continuous G) (H : ι → S → K) (hH : ∀ i, Expr v (H i))
    (hG : ∀ i x, v i (G x) = (∑ j, φ (A i j) * v j x) + φ d * H i x)
    (x : S) (hx : ∀ n : ℕ, ∃ y, G^[n] y = x)
    {Y : Set S} {α : Type*} (T : α → S → K) (hT : ∀ a, Expr v (T a))
    (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ a, T a (G^[n] x) = 0) : Visits G x Y := by
  obtain ⟨m,q,hq,h⟩ := eventual_difference φ hφ red hker A G H hH hG
  choose F hF he using h
  obtain ⟨w,hw⟩ := exists_of_depth cont x hx
  let V : ℕ × ι → History G → K := fun b z => v b.2 (atDepth b.1 z)
  have hV (b) (z) : ‖V b z‖ ≤ 1 := hv _ _
  have coord (l : ℕ) (i) : Expr V (fun z => v i (atDepth l z)) :=
    Expr.coord (v := V) (l,i)
  let J : ℕ × ι → History G → K := fun b z => F b.2 (atDepth (b.1+m) z)
  have hJ (b) : Expr V (J b) := (hF b.2).pull _ (coord _)
  have hstep (b) (z) : V b (advance^[q] z) = V b z + φ d * J b z := by
    unfold V J
    have e := he b.2 (atDepth (b.1+m) z)
    rw [iterate_add_apply,rewind] at e
    rw [forward]
    exact e
  have near : Near V (advance^[q]) (φ d) := by
    intro b
    have heq : diff (advance^[q]) (φ d) (V b) = J b := by
      funext z
      rw [diff,hstep,add_sub_cancel_left,mul_div_cancel_left₀ _ hne]
    rw [heq]
    exact hJ b
  let T' := fun a (z : History G) => T a (atDepth 0 z)
  have ht (a) : Expr V (T' a) := (hT a).pull _ (coord 0)
  have hs : Visits advance w (atDepth 0 ⁻¹' Y) := by
    apply Visits.of_classes hq
    intro i
    apply near_dml hp hV near hne hlt _ T' ht
    intro n
    simp only [ap_apply,Set.mem_preimage,T',forward,hw]
    exact hy _
  unfold Visits at hs ⊢
  simpa only [Set.mem_preimage,forward,hw] using hs

theorem affine_backward [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1)
    (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    {k : Type*} [CommRing k] [Finite k] (red : R →+* k)
    (hker : ∀ b, red b = 0 → (p : R) ∣ b)
    (A : Matrix ι ι R) (b : ι → R)
    (G : S → S) (cont : Continuous G) (H : ι → S → K) (hH : ∀ i, Expr v (H i))
    (hG : ∀ i x, v i (G x) = φ (b i) + (∑ j, φ (A i j) * v j x) + (p : K) * H i x)
    (x : S) (hx : ∀ n : ℕ, ∃ y, G^[n] y = x) {Y : Set S} {α : Type*} (T : α → S → K) (hT : ∀ a, Expr v (T a))
    (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ a, T a (G^[n] x) = 0) : Visits G x Y := by
  let B : Matrix ι Unit R := Matrix.of fun i _ => b i
  let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R := fromBlocks 1 0 B A
  let w : (Unit ⊕ ι) → S → K := Sum.elim (fun _ _ => 1) v
  let J : (Unit ⊕ ι) → S → K := Sum.elim (fun _ _ => 0) H
  have hvw (i : ι) : Expr w (v i) := Expr.coord (v := w) (Sum.inr i)
  have hJ (i) : Expr w (J i) := by
    cases i with
    | inl => exact .const 0 (by simp)
    | inr j => exact (hH j).substitute hvw
  have hw (i) (z) : ‖w i z‖ ≤ 1 := by
    cases i with
    | inl => exact (norm_one (α := K)).le
    | inr j => exact hv j z
  have hne : φ (p : R) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlt : ‖φ (p : R)‖ < 1 := by
    rw [map_natCast, Newton.norm_nat (p := p)]
    exact Padic.norm_p_lt_one
  apply backward_dml hp hw φ hφ red hker M hne hlt G cont J hJ _ x hx T (fun a => (hT a).substitute hvw) hy
  intro i z
  rw [map_natCast]
  cases i with
  | inl => simp [M,w,J,Fintype.sum_sum_type]
  | inr j => simpa [M,w,J,B,Fintype.sum_sum_type] using hG j z

end DML.Local
