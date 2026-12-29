module

public import ValuationIdeal
public import LengthGap
public import LengthDecay
import Mathlib.Tactic.Ring

/-! A strict gain on a single germ gives a deficit in the length
at every scale. A positive quadratic lower bound rules this out. -/
@[expose] public noncomputable section
namespace DML.Ramification.NonnegativeOrder

open scoped ENat
variable {R : Type} [CommRing R] (V : NonnegativeOrder R)
    (φ : R →+* R) {d : ℕ} (hd : 0 < d)
    (hlen : ∀ I : Ideal R, Module.length R (R ⧸ I.map φ) ≤
      (d:ℕ∞)^2 * Module.length R (R ⧸ I))
    (h : ∀ x, d • V.v x ≤ V.v (φ x))

theorem cast_scale (n m : ℕ) :
    (↑((n*m:ℕ):ℤ) : WithTop ℤ) = n • (↑(m:ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul,nsmul_eq_mul,Nat.cast_mul]

include hlen h in
theorem deficit (x : R) (t : ℕ) (ht : V.v x = ↑(t:ℤ))
    (hg : ↑((d*t+1:ℕ):ℤ) ≤ V.v (φ x)) (k : ℕ) :
    V.cost (d*((d*t+1)*k)) + (d:ℕ∞)^2 * V.cost k ≤ (d:ℕ∞)^2 * V.cost ((d*t+1)*k) := by
  let b := d*t+1
  let J := (V.cut (d*(b*k))).comap φ
  have hle : V.cut (b*k) ≤ J := by
    intro a ha
    change ↑((d*(b*k):ℕ):ℤ) ≤ V.v (φ a)
    rw [cast_scale]
    exact (nsmul_le_nsmul_right ((V.mem_cut _ _).mp ha) d).trans (h a)
  have hx : x^(d*k) ∈ J := by
    change ↑((d*(b*k):ℕ):ℤ) ≤ V.v (φ (x^(d*k)))
    rw [map_pow,V.v.map_pow,show d*(b*k) = d*k*b by ring,cast_scale]
    exact nsmul_le_nsmul_right hg _
  have hy (y : R) (ha : x^(d*k)*y ∈ V.cut (b*k)) : y ∈ V.cut k := by
    rw [mem_cut,V.v.map_mul,V.v.map_pow,ht,← cast_scale,
      show b*k = d*k*t+k by dsimp [b]; ring,Nat.cast_add,WithTop.coe_add] at ha
    exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp ha
  have gap := length_gap _ _ _ hle _ hx hy
  have hsub : J.map φ ≤ V.cut (d*(b*k)) := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hh : V.cost (d*(b*k)) ≤ Module.length R (R ⧸ J.map φ) := by
    rw [cost,Module.length_quotient,Module.length_quotient]
    exact Order.coheight_anti hsub
  exact (add_le_add_left (hh.trans (hlen J)) _).trans
    (by rw [← mul_add]; exact mul_le_mul_right gap _)

include hd hlen h in
theorem rigid (hf : ∀ n, V.cost n ≠ ⊤) (c : ℕ)
    (hlo : ∀ n : ℕ, (n:ℕ∞)*n ≤ V.cost (c*n)) (x : R) :
    V.v (φ x) = d • V.v x := by
  apply le_antisymm _ (h x)
  by_contra! hlt
  have hn : V.v x ≠ ⊤ := by
    intro ht
    rw [ht,show d = (d-1)+1 by omega,succ_nsmul] at hlt
    simp at hlt
  obtain ⟨i,hi⟩ := WithTop.ne_top_iff_exists.mp hn
  have hn' : 0 ≤ i := WithTop.coe_le_coe.mp (hi.trans_ge (V.nn x))
  let t := i.toNat
  have ht : V.v x = ↑(t:ℤ) := by rw [Int.toNat_of_nonneg hn',hi]
  rw [ht,← cast_scale] at hlt
  have hg : ↑((d*t+1:ℕ):ℤ) ≤ V.v (φ x) := by
    cases he : V.v (φ x) with
    | top => exact le_top
    | coe j =>
      rw [he,WithTop.coe_lt_coe] at hlt
      rw [WithTop.coe_le_coe]; omega
  exact length_decay V.cost d (d*t+1) c hd hf hlo (V.deficit φ hlen h x t ht hg)

end DML.Ramification.NonnegativeOrder
