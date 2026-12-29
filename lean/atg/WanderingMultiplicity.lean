module

public import StoppedBlock

/-! An algebraic alternative to the current estimate in §8. It applies
in every algebraically closed field of characteristic zero, on any smooth
polarized projective surface. Periodic critical curves are allowed. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology Asymptotics TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    {x : X} (hx : Order.height x = 1)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    (he : Disjoint (closure {x}) (exceptionalPoints f))

include dim hf ha hd hp hi

omit [CharZero K] in
theorem wandering_map_data : IsFinite f ∧ Flat f ∧ IsDominant f := by
  have := IsProjective.isProper π
  have h := rank_two π dim
  have := finite_of_wandering π dim f hf ha hd hp hi
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [h.rdim,h.rdim])
  have : IsDominant f := by
    have e : f (genericPoint X) = genericPoint X :=
      full_height h ((height_image π f _).trans (generic_height dim))
    exact ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨_,e⟩)⟩
  exact ⟨inferInstance,inferInstance,inferInstance⟩

include hx in
theorem depth_of_periodic_rates
    (hper : ∀ z : X, IsClosed {z} → (∃ a : ℕ, 0 < a ∧ (⇑f)^[a] z = z) →
      ∀ᶠ b in 𝓝 (d : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (depth f x z k : ℝ) ≤ C * b^k) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z : X, IsClosed {z} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  obtain ⟨_,_,_⟩ := wandering_map_data π dim f hf ha hd hp hi
  have h := rank_two π dim
  obtain ⟨s,hs,hh⟩ := split_primes f π dim hf
  have hn : NonReturning f x := fun n hpos eq =>
    hpos.ne' (hi (show (⇑f)^[n] x = (⇑f)^[0] x from eq))
  obtain ⟨b,C,hb,hbd,hC,ht⟩ := periodic_part_bound f π dim hf ha hd hp hx hn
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
theorem wandering_depth :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z : X, IsClosed {z} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  have h := rank_two π dim
  obtain ⟨_,_,_⟩ := wandering_map_data π dim f hf ha hd hp hi
  have hr := polarized_rank π dim f hf ha hd hp
  apply depth_of_periodic_rates π dim f hf ha hd hp hx hi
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
theorem wandering_multiplicity :
    ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
      (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k) := by
  obtain ⟨b,C,hb,hbd,hC,hv⟩ := wandering_depth π dim f hf ha hd hp hx hi he
  have h := rank_two π dim
  obtain ⟨_,_,_⟩ := wandering_map_data π dim f hf ha hd hp hi
  exact ⟨fun k => ⌊C * b^k⌋₊,fun k => bounded_by_depth f h hx
    (fun z hz => Nat.le_floor (hv z hz k)),rate_small hb hbd hC⟩

theorem small_of_avoidance (hc : x ∈ primes f) (hpos : 0 < weight (primeLine x) x) :
    SmallBranch f d :=
  ⟨x,hc,hi,hpos,wandering_multiplicity π dim f hf ha hd hp hc.1 hi he⟩

end DML.Ramification
