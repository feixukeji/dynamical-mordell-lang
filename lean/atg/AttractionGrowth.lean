module

public import AttractionOrder
public import AttractionLimit
public import OrderComparison

/-! The fixed-point attraction rate exists. Its upper bound is the
polarizing weight, and a strict rate gap bounds the pullback of every
nonfixed prime at this point. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

def MaximalAttraction (f : X ⟶ X) (z : X) (d : ℕ) : Prop :=
  Tendsto (fun k : ℕ => (attract f z k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (d : ℝ))

/-- A closed point with a singleton return fibre and full asymptotic
attraction for that return map. -/
def maximalCycles (f : X ⟶ X) (d : ℕ) : Set X :=
  {z | IsClosed {z} ∧ ∃ a : ℕ, 0 < a ∧ (⇑f)^[a] z = z ∧
    (∀ w, (⇑f)^[a] w = z → w = z) ∧
    MaximalAttraction (morphismIterate f a) z (d^a)}

theorem maximal_subset (f : X ⟶ X) (d : ℕ) :
    maximalCycles f d ⊆ exceptionalPoints f := by
  rintro z ⟨hz,a,ha,h,h',_⟩
  exact ⟨hz,a,ha,h,h'⟩

variable {K : Type} [Field K] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f] {z : X}
    (hz : IsClosed {z}) (hf : f z = z) {d : ℕ} (hd : 1 < d) (hr : coverDegree f ≤ d^2)

include π dim hz hf hr hd

theorem attraction_rate :
    ∃ b : ℝ, 1 ≤ b ∧ b ≤ d ∧
      Tendsto (fun k : ℕ => (attract f z k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 b) ∧
      ∀ k : ℕ, 0 < k → (attract f z k : ℝ) ≤ b^k :=
  root_tendsto _ d hd (one_le_attract π dim f hz hf hr)
    (attract_mul_le π dim f hz hf hr) (attract_le π dim f hz hf hd hr)

theorem attraction_sharp (k : ℕ) (hk : 0 < k) : attract f z k ≤ d^k := by
  obtain ⟨b,hb,hbd,_,hu⟩ := attraction_rate π dim f hz hf hd hr
  exact_mod_cast (hu k hk).trans (pow_le_pow_left₀ (zero_le_one.trans hb) hbd k)

omit hd in
theorem depth_attraction {x : X} (hx : Order.height x = 1) (hne : f x ≠ x) :
    ∃ N : ℕ, ∀ k : ℕ, depth f x z k ≤ attract f z k * N + 1 := by
  have h := rank_two π dim
  obtain ⟨N,hN⟩ := crossing_exponent h f hx hne z
  refine ⟨N,fun k => le_of_not_gt fun hk => ?_⟩
  have ht := crossing_order h f hx hf hz hN k (attract f z k) hk
  exact Nat.not_succ_le_self _ (le_attract π dim f hz hf hr (k := k) ht)

theorem fixed_rate_gap {x : X} (hx : Order.height x = 1) (hne : f x ≠ x)
    (hgap : ¬ MaximalAttraction f z d) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧ ∀ k : ℕ, (depth f x z k : ℝ) ≤ C*b^k := by
  obtain ⟨N,hN⟩ := depth_attraction π dim f hz hf hr hx hne
  obtain ⟨b,hb,hbd,ht,hu⟩ := attraction_rate π dim f hz hf hd hr
  have hn : b < d := hbd.lt_of_ne (fun h => hgap (by rw [h] at ht; exact ht))
  refine ⟨b,3*N+1,hb,hn,le_add_of_nonneg_left (by positivity),?_⟩
  intro k
  have ha : (attract f z k : ℝ) ≤ 3*b^k := by
    by_cases hk : 0 < k
    · exact (hu k hk).trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ hb)) (by norm_num))
    have he := attract_le π dim f hz hf hd hr 0
    rw [Nat.eq_zero_of_not_pos hk,pow_zero]
    rw [pow_zero] at he
    exact_mod_cast he
  have hv : (depth f x z k : ℝ) ≤ (attract f z k : ℝ)*N+1 := by exact_mod_cast hN k
  linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N : (0 : ℝ) ≤ N),one_le_pow₀ hb (n := k)]

end DML.Ramification
