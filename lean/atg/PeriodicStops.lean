module

public import PeriodicCurve

/-! A visit to a periodic critical curve ends the block estimate.
Thereafter use the normalized curve, with a finite exceptional set
of starting points handled separately. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} (f : X ⟶ X)

def periodicPart : Set X :=
  {z | ∃ y ∈ primes f, ¬ NonReturning f y ∧ z ∈ closure {y}}

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    {x : X} (hx : Order.height x = 1) (hi : NonReturning f x)

omit [IsAlgClosed K] [IsFinite f] in
include dim hf in
theorem split_primes :
    ∃ s : Finset X, (∀ y ∈ s, Order.height y = 1 ∧ NonReturning f y) ∧
      ∀ z, ¬ localLength f z ≤ 1 → (∃ y ∈ s, z ∈ closure {y}) ∨ z ∈ periodicPart f := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hs := (primes_finite π dim f hf).sep (NonReturning f)
  refine ⟨hs.toFinset,fun y hy => ?_,?_⟩
  · obtain ⟨h,k⟩ := hs.mem_toFinset.mp hy
    exact ⟨h.1,k⟩
  intro z hz
  obtain ⟨y,hy,hzy⟩ := critical_cover f π dim hf (z := z)
    (fun h => hz (length_etale h).le)
  by_cases hn : NonReturning f y
  · exact Or.inl ⟨y,hs.mem_toFinset.mpr ⟨hy,hn⟩,hzy⟩
  exact Or.inr ⟨y,hy,hn,hzy⟩

include dim hf ha hd hp hx hi in
theorem periodic_part_bound :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧ ∀ᶠ z in cofinite, IsClosed {z} →
      z ∈ periodicPart f → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hs := (primes_finite π dim f hf).sep (fun y => ¬ NonReturning f y)
  have hb := (hs.eventually_all (l := 𝓝 (d:ℝ))
    (p := fun y b => ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z in cofinite, IsClosed {z} →
      z ∈ closure {y} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k)).mpr (by
      intro y hy
      obtain ⟨hm,hn⟩ := hy
      unfold NonReturning at hn
      push Not at hn
      obtain ⟨a,hpos,he⟩ := hn
      exact periodic_curve_bound (rank_two π dim) f hf ha hd hp hx hi hm.1 hpos he)
  have hh := (hb.and (eventually_gt_nhds (by exact_mod_cast hd : (1:ℝ) < d))).filter_mono
    (nhdsWithin_le_nhds (s := Iio (d:ℝ)))
  obtain ⟨b,⟨h,hb'⟩,hlt⟩ := (hh.and eventually_mem_nhdsWithin).exists
  choose! C _ hC using h
  obtain ⟨B,hB⟩ := (hs.image C).bddAbove
  refine ⟨b,max 1 B,hb'.le,hlt,le_max_left ..,?_⟩
  filter_upwards [hs.eventually_all.mpr hC] with z hz
  rintro hc ⟨y,hy,hn,he⟩ k
  have hym : y ∈ {y ∈ primes f | ¬ NonReturning f y} := ⟨hy,hn⟩
  exact (hz y hym hc he k).trans (mul_le_mul_of_nonneg_right
    ((hB (mem_image_of_mem _ hym)).trans (le_max_right ..)) (pow_nonneg (zero_le_one.trans hb'.le) k))

end DML.Ramification
