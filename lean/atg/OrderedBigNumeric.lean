import OrderedBig
import NumericIterateDegrees

/-! The Jacobian inequality forces a big canonical bundle.
Only the polarization needs to scale by d. No assertion about
the action on the remaining numerical classes is used. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Sp K} [IsProjective π] {q : Y ⟶ Sp K} [IsProjective q]
    (h : SmoothN π 2) (w : SmoothN q 2) (f : X ⟶ X)
    {H R : X.Line} {d : ℕ} (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H)

include h w hp in
theorem big_of_jacobian_sum_numeric [IsDominant f] (hf : f ≫ π = π) (hd : 0 < d) (hH : H.IsAmple)
    {a b : ℕ} (ha : Eff (R ^ a / H)) (hb : Eff (H ^ b * canonical π))
    (k l : ℕ) (u : Fin (d+1) → (Y ⟶ X)) [∀ i, IsDominant (u i)]
    (hu : ∀ i, u i ≫ π = q) (G : Y ⟶ X) (he : ∀ i, u i ≫ morphismIterate f l = G)
    {A : ℕ} (hs : Eff (((∏ i, canonical q / (u i).lineMap (canonical π)) ^ A) /
      (u 0 ≫ morphismIterate f k).lineMap R))
    (hgap : a * A * (d+1) * b < d^k) : Big (canonical q) := by
  have := w.smooth
  have : Nontrivial Y := nontrivial_of_dim (by rw [dim_surface w]; decide)
  by_contra hsmall
  obtain ⟨F,hF,hK,hpos⟩ := separator q (pullback_big h w (u 0) (hu 0) hH.big) hsmall
  have hcommon (i) : F (numClass ((u i).lineMap H)) = 1 := by
    have e := eval_iterate_numeric π q f hf hH hp (u i) (hu i) F l
    rw [he,← he 0,eval_iterate_numeric π q f hf hH hp (u 0) (hu 0) F l,hF] at e
    exact mul_left_cancel₀ (pow_ne_zero l (Nat.cast_ne_zero.mpr hd.ne')) e.symm
  have hcoord (i) : F (numClass (canonical q / (u i).lineMap (canonical π))) ≤ (b : ℝ) := by
    have e := eval_nonnegative F hpos (hb.pull (u i))
    rw [map_mul,map_pow,numClass_mul q,numClass_pow q,map_add,map_nsmul,nsmul_eq_mul,
      hcommon,mul_one] at e
    rw [numClass_div q,map_sub]
    linarith
  have hsum : F (numClass (∏ i, canonical q / (u i).lineMap (canonical π))) ≤
      (↑(d+1 : ℕ) : ℝ) * b := by
    rw [eval_product q]
    apply (Finset.sum_le_sum (fun i _ => hcoord i)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have := iterate_dominant f k
  let p := u 0 ≫ morphismIterate f k
  have low : (d:ℝ)^k ≤ (a:ℝ) * F (numClass (p.lineMap R)) := by
    have e := eval_nonnegative F hpos (ha.pull p)
    rw [map_div,map_pow,numClass_div q,numClass_pow q,map_sub,map_nsmul,nsmul_eq_mul] at e
    unfold p at e ⊢
    rw [eval_iterate_numeric π q f hf hH hp (u 0) (hu 0) F k,hF,mul_one] at e
    exact sub_nonneg.mp e
  have high := eval_nonnegative F hpos hs
  rw [numClass_div q,numClass_pow q,map_sub,map_nsmul,nsmul_eq_mul] at high
  have bound := low.trans (mul_le_mul_of_nonneg_left ((sub_nonneg.mp high).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg A))) (Nat.cast_nonneg a))
  rw [← mul_assoc,← mul_assoc] at bound
  exact hgap.not_ge (by exact_mod_cast bound)

end DML.Ramification
