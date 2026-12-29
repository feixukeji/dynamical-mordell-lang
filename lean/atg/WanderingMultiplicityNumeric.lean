import WanderingMultiplicity
import PeriodicStopsNumeric

/-! An algebraic alternative to the current estimate in §8. It applies
in every algebraically closed field of characteristic zero, on any smooth
polarized projective surface. Periodic critical curves are allowed. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology Asymptotics TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H)
    {x : X} (hx : Order.height x = 1)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    (he : Disjoint (closure {x}) (exceptionalPoints f))

include dim hf ha hd hp hi

include hx in
theorem depth_of_periodic_rates_numeric
    (hper : ∀ z : X, IsClosed {z} → (∃ a : ℕ, 0 < a ∧ (⇑f)^[a] z = z) →
      ∀ᶠ b in 𝓝 (d : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (depth f x z k : ℝ) ≤ C * b^k) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z : X, IsClosed {z} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  have hw := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hw.rdim,hw.rdim])
  have h := rank_two π dim
  obtain ⟨s,hs,hh⟩ := split_primes f π dim hf
  have hn : NonReturning f x := fun n hpos eq =>
    hpos.ne' (hi (show (⇑f)^[n] x = (⇑f)^[0] x from eq))
  obtain ⟨b,C,hb,hbd,hC,ht⟩ := periodic_part_bound_numeric f π dim hf ha hd hp hx hn
  obtain ⟨r,rpos,hq⟩ := block_size hd ((coverDegree f + 1)^s.card) (one_le_pow₀ (by omega))
  rw [one_pow,mul_one] at hq
  obtain ⟨A,hA,hstop⟩ := stopped_block h f hx s hs hh hb hC ht r
  obtain ⟨N,hN⟩ := depth_initial f h hx
  let S := {z : X | IsClosed {z}}
  exact growth_with_stop (⇑f) S (fun _ hz => image_closed f hz) (depth f x) hd
    (D := coverDegree f + 1) (Nat.succ_pos _) (fun z _ => hN z)
    (fun z hz k => (depth_coarse f h hx hz k).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))) rpos hq hA hb hbd hstop hper

include he

include hx in
theorem wandering_depth_numeric (hr : coverDegree f ≤ d^2) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z : X, IsClosed {z} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  have h := rank_two π dim
  have hw := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hw.rdim,hw.rdim])
  apply depth_of_periodic_rates_numeric π dim f hf ha hd hp hx hi
  rintro z hz ⟨a,ha,hz'⟩
  by_cases hy : ∃ y, (⇑f)^[a] y = z ∧ y ≠ z
  · exact periodic_gain h f hx hi hz ha hz' hy hd hr
  have hper : z ∈ exceptionalPoints f := ⟨hz,a,ha,hz',fun y he => of_not_not fun hne =>
    hy ⟨y,he,hne⟩⟩
  filter_upwards [eventually_gt_nhds (by exact_mod_cast hd : (1:ℝ) < d)] with t ht
  refine ⟨1,le_rfl,fun k => ?_⟩
  rw [one_mul]
  exact (show (depth f x z k : ℝ) ≤ 1 by exact_mod_cast exceptional_depth h f hx he hper k).trans
    (one_le_pow₀ ht.le)

include hx in
theorem wandering_multiplicity_numeric (hr : coverDegree f ≤ d^2) :
    ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
      (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k) := by
  obtain ⟨b,C,hb,hbd,hC,hv⟩ := wandering_depth_numeric π dim f hf ha hd hp hx hi he hr
  have h := rank_two π dim
  have hw := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hw.rdim,hw.rdim])
  exact ⟨fun k => ⌊C * b^k⌋₊,fun k => bounded_by_depth f h hx
    (fun z hz => Nat.le_floor (hv z hz k)),rate_small hb hbd hC⟩

end DML.Ramification
