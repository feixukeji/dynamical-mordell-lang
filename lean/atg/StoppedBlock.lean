module

public import PeriodicStops

/-! Uniformity when a block first meets a periodic critical curve. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π]
    (h : SmoothN π 2) (f : X ⟶ X) [IsFinite f] [Flat f] [IsDominant f]
    {x : X} (hx : Order.height x = 1) (s : Finset X)
    (hs : ∀ y ∈ s, Order.height y = 1 ∧ NonReturning f y)
    (hh : ∀ z, ¬ localLength f z ≤ 1 → (∃ y ∈ s, z ∈ closure {y}) ∨ z ∈ periodicPart f)
    {b C : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C)
    (ht : ∀ᶠ z in cofinite, IsClosed {z} → z ∈ periodicPart f →
      ∀ k, (depth f x z k : ℝ) ≤ C * b^k)

include h hx hb hC ht hh in
theorem stopped_bound (r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ z in cofinite, IsClosed {z} → ¬ Charged f s 1 z r →
      ∀ k, (depth f x z k : ℝ) ≤ A * b^k := by
  induction r with
  | zero =>
    exact ⟨1,le_rfl,Eventually.of_forall fun _ _ hn =>
      (hn (fun _ hi => (Nat.not_lt_zero _ hi).elim)).elim⟩
  | succ r ih =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨N,hN⟩ := depth_initial f h hx
    let M := max C (max (N:ℝ) ((coverDegree f:ℝ)*A))
    have h1 : C ≤ M := le_max_left ..
    have h2 : (N:ℝ) ≤ M := (le_max_left ..).trans (le_max_right ..)
    have h3 : (coverDegree f:ℝ)*A ≤ M := (le_max_right ..).trans (le_max_right ..)
    refine ⟨M,hC.trans h1,?_⟩
    filter_upwards [ht,(cofinite_map f).eventually hA] with z hz hz'
    intro hc hn k
    by_cases hp : z ∈ periodicPart f
    · exact (hz hc hp k).trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans hb) _))
    have hu : ¬ Charged f s 1 (f z) r := by
      intro hu
      apply hn
      rintro (_|i) hi hne
      · exact (hh z (by simpa using hne)).resolve_right hp
      · exact hu i (Nat.lt_of_succ_lt_succ hi) hne
    cases k with
    | zero =>
      rw [pow_zero,mul_one]
      exact (Nat.cast_le.mpr (hN z)).trans h2
    | succ k =>
      have hd : (depth f x z (k+1) : ℝ) ≤ coverDegree f * (depth f x (f z) k : ℝ) := by
        exact_mod_cast depth_coarse f h hx hc k
      refine hd.trans ((mul_le_mul_of_nonneg_left
        (hz' (image_closed f hc) hu k) (Nat.cast_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul h3 (pow_le_pow_right₀ hb (Nat.le_succ k)) (pow_nonneg (zero_le_one.trans hb) _)
        (zero_le_one.trans (hC.trans h1))

include h hx hs hb hC ht hh in
theorem stopped_block (r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ z in cofinite, IsClosed {z} →
      (∀ k, depth f x z (k+r) ≤ (coverDegree f+1)^s.card * depth f x ((⇑f)^[r] z) k) ∨
      (∀ k, (depth f x z k : ℝ) ≤ A * b^k) := by
  obtain ⟨A,hA,h'⟩ := stopped_bound h f hx s hh hb hC ht r
  refine ⟨A,hA,?_⟩
  filter_upwards [h',charged_bound f h hx (le_refl 1) r s hs] with z hz hc
  intro hcl
  by_cases hu : Charged f s 1 z r
  · left
    simpa only [one_pow,mul_one] using hc hcl hu
  exact Or.inr (hz hcl hu)

end DML.Ramification
