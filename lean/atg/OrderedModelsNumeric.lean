import OrderedModels
import OrderedBigNumeric

/-! The surface part of Proposition big, for arbitrary smooth
projective models with dominant ordered coordinates. The same k
threshold works on every such model, regardless of the number of
components of the ordered cover. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]

theorem ordered_models_numeric {π : X ⟶ Sp K} [IsProjective π] (h : SmoothN π 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H) {x : X} (hx : x ∈ primes f)
    (hself : 0 < weight (primeLine x) x)
    {n : ℕ} (hn : Late f x n) (hcnt : Few f ((⇑f)^[n] x) d)
    {M : ℕ → ℕ} (hm : ∀ k, MultiplicityBound x f k (M k))
    (hsmall : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k)) :
    ∀ᶠ k in atTop, OrderedBig π f d (k+n) := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  obtain ⟨a,_,hea⟩ := (big_prime h x hx.1 hself).exists_eff_div H
  obtain ⟨b,heb,_⟩ := (ha.big.eventually_eff_big (canonical π)).exists
  filter_upwards [eventually_gap hd hsmall a b] with k hgap
  intro Y _ q _ _ dim u hdom hu hi G he
  have w := rank_two q dim
  have hm' : MultiplicityBound x f k (M k + 1) :=
    fun z hz hmem => hm k z hz (Ideal.pow_le_pow_right (Nat.le_succ _) hmem)
  have hs := jacobian_sum h w f hf hx hn hcnt k u hu hi G he (Nat.succ_pos _) hm'
  exact big_of_jacobian_sum_numeric h w f hp hf (by omega) ha hea heb k _ u hu G he hs hgap

theorem ordered_models_of_wandering_numeric {π : X ⟶ Sp K} [IsProjective π] (h : SmoothN π 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H) {x : X} (hx : x ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (hself : 0 < weight (primeLine x) x)
    {M : ℕ → ℕ} (hm : ∀ k, MultiplicityBound x f k (M k))
    (hsmall : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k)) :
    ∀ᶠ l in atTop, OrderedBig π f d l := by
  have := h.smooth
  have hnum : numClass (f.lineMap H) = (d : ℤ) • numClass H := by
    simpa only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast] using hp
  obtain ⟨n,_,hn,hcnt⟩ := (late π f hf ha hnum (dim_surface h) x hx.1 hi).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ordered_models_numeric h f hf ha hd hp hx hself hn hcnt hm hsmall)
  filter_upwards [eventually_ge_atTop (N+n)] with l hl
  have ho : OrderedBig π f d (l-n+n) := hN (l-n) (by omega)
  rw [Nat.sub_add_cancel (by omega : n ≤ l)] at ho
  intro Y hY
  exact @ho Y hY

end DML.Ramification
