import BackwardCost
import HeightRatioComparison
import GeneratedLifts

noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L) {n r : ℕ}
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {H : X.Line}
    (f : X ⟶ X) (hf : f ≫ π = π) {k l : ℕ} (hk : k < l)
    (hgap : ((f.lineMap H)^k / H^l).IsAmple)

include hf hk hgap

theorem backward_cost_ample_gap {s : Fin n → X.Raw} (hs : H.Generates s)
    (u : Fin r → X.pt K) (hu : ∀ j, (u j).hom ≫ π = 𝟙 _) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ j m, (⇑f)^[m] p.support = (u j).support →
      ∀ᶠ i in g.large, g.cost s p i ≤ B * g.w i := by
  obtain ⟨A,ha,h⟩ := g.rational_cost π s u hu
  obtain ⟨C,hc,hstep⟩ := g.height_ratio_ample π (hs.pull f) hs k l hgap
  refine ⟨A+C,add_nonneg ha hc,?_⟩
  intro p he j m
  induction m generalizing p with
  | zero =>
    intro hz
    filter_upwards [h p he j hz] with i hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (g.nonneg i))
  | succ m ih =>
    intro hz
    have he' : (f.pt p).hom ≫ π = Sp.map (algebraMap K E) := by
      change (p.hom ≫ f) ≫ π = _
      rw [Category.assoc,hf,he]
    have hz' : (⇑f)^[m] (f.pt p).support = (u j).support := by
      rw [Scheme.pt.support_pt]
      exact hz
    filter_upwards [ih (f.pt p) he' hz',hstep p he] with i hi hsi
    have hstep' : (l:ℝ)*g.cost s p i ≤ (k:ℝ)*g.cost s (f.pt p) i+C*g.w i := by
      simpa only [cost,Scheme.pt.eval_pt] using hsi
    have hkl : (k:ℝ)+1 ≤ l := by exact_mod_cast (Nat.succ_le_of_lt hk)
    have hll : (0:ℝ) < l := by exact_mod_cast (Nat.zero_lt_of_lt hk)
    apply (mul_le_mul_iff_right₀ hll).mp
    have hA : 0 ≤ A*g.w i := mul_nonneg ha (g.nonneg i)
    have hAC : 0 ≤ (A+C)*g.w i := mul_nonneg (add_nonneg ha hc) (g.nonneg i)
    nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k),mul_le_mul_of_nonneg_right hkl hAC]

theorem backward_sections_ample_gap (ha : H.IsAmple)
    {m n' : ℕ} (s : Fin n' → X.Raw) (hs : ∀ j, (H^m).Reg (s j))
    (u : Fin r → X.pt K) (hu : ∀ j, (u j).hom ≫ π = 𝟙 _) :
    ∃ B : ℝ, ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ j t, (⇑f)^[t] p.support = (u j).support → g.Projective (fun j => p.eval (s j)) B := by
  obtain ⟨a,hpos,_,v,hv⟩ := generated_power ha
  have hgap' : ((f.lineMap (H^a))^k / (H^a)^l).IsAmple := by
    have hv := hgap.pow hpos
    rw [div_pow,← pow_mul,← pow_mul,Nat.mul_comm k a,Nat.mul_comm l a,pow_mul,pow_mul] at hv
    simpa only [map_pow] using hv
  obtain ⟨C,_,hc⟩ := g.backward_cost_ample_gap π f hf hk hgap' hv u hu
  have ht (j : Fin n') : ((H^a)^m).Reg (s j ^ a) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact (hs j).pow a
  obtain ⟨D,_,hD⟩ := g.section_bound π (hv.pow m) ht
  refine ⟨m*C+D,?_⟩
  intro p h j t he
  change ∀ᶠ i in g.large, g.cost s p i ≤ _
  filter_upwards [hc p h j t he,hD p h,g.cost_pow s p a,g.cost_pow v p m] with i hi hdi hsi hvi
  rw [hsi,hvi] at hdi
  have hn : 0 ≤ g.cost s p i := projectiveHeight_nonneg _
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast hpos
  linarith [mul_le_mul_of_nonneg_right ha' hn,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m)]

end DML.Specialization.Geometric
