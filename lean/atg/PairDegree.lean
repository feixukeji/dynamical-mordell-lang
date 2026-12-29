module

public import PairDivisor

/-! Numerical form of the ordered-pair estimate. Three initial steps
already make the pullback degree at least eight times the original
degree, while both canonical error terms together cost at most four. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D]
    {π : X ⟶ Sp K} [IsProjective π] {q : D ⟶ Sp K} [IsProjective q]
    (h : SmoothN π 1) (w : SmoothN q 1)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    {x : X} {n : ℕ}
    (hn : ProjectivePlane.DirectionLate f x n)
    (k : ℕ) (u : Fin 2 → (D ⟶ X)) [∀ i, IsDominant (u i)]
    (hu : ∀ i, u i ≫ π = q)
    (hi : Function.Injective (fun i => u i ≫ morphismIterate f (k+n)))
    (G : D ⟶ X) (he : ∀ i, u i ≫ morphismIterate f (k+n+1) = G)
    (hx : IsClosed {x}) (hr : ¬ f.EtaleAt x)

include h w hf hn hu hi he hx hr

theorem pair_degree_bound {H : X.Line} (hH : degree H = 1)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H ^ d)) (hk : 3 ≤ k) :
    2 * degree ((u 0).lineMap H) ≤ degree (canonical q) := by
  have := iterate_dominant f k
  obtain ⟨P,hP,heff⟩ := pair_divisor h w f hf hn k u hu hi G he hx hr
  have hpos : 0 < degree H := by omega
  have h0 := pull_nonneg π (dim_curve h) q (dim_curve w) (u 0) hpos.le
  have hb := nonneg_qeff q (dim_curve w) heff.qEff
  rw [degree_div q (dim_curve w), degree_prod q (dim_curve w)] at hb
  have hu' (i) : degree ((u i).lineMap H) = degree ((u 0).lineMap H) := by
    apply mul_left_cancel₀ (pow_ne_zero (k+n+1) (show (d:ℤ) ≠ 0 by omega))
    rw [← degree_after_iterate w f hp,← degree_after_iterate w f hp,he,he]
  have bound (i) : degree (canonical q / (u i).lineMap (canonical π)) ≤
      degree (canonical q) + 2 * degree ((u 0).lineMap H) := by
    have e := base_slope h w (u i) (canonical_floor h) hpos
    rw [hH,one_mul,hu'] at e
    rw [degree_div q (dim_curve w)]
    omega
  have cost := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cost
  have lower := pull_degree_le π (dim_curve h) q (dim_curve w)
    (u 0 ≫ morphismIterate f k) (show degree H ≤ degree P by omega)
  rw [degree_after_iterate w f hp] at lower
  have hg : (8 : ℤ) ≤ (d:ℤ)^k := calc
    (8 : ℤ) = 2^3 := by norm_num
    _ ≤ (d:ℤ)^3 := pow_le_pow_left₀ (by norm_num) (by omega) _
    _ ≤ (d:ℤ)^k := pow_le_pow_right₀ (by omega) hk
  have ht := (mul_le_mul_of_nonneg_right hg h0).trans lower
  push_cast at cost
  omega

end DML.Ramification
