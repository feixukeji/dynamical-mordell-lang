module

public import ThinRamification

/-! Subcritical local growth on the full inverse orbit of a curve.
The estimate quantifies over all closed points of the smooth surface. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology Asymptotics IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] (h : SmoothN π 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] {d : ℕ} (hd : 1 < d)
    (hr : coverDegree f ≤ d^2) {x : X} (hx : Order.height x = 1)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    (he : Disjoint (closure {x}) (exceptionalPoints f))

include h hx he in
omit [IsProjective π] [CharZero K] [IsAlgClosed K] in
theorem exceptional_depth {z : X} (hz : z ∈ exceptionalPoints f) (k : ℕ) :
    depth f x z k ≤ 1 := by
  have hn : morphismIterate f k z ∉ closure {x} := by
    rw [iterate_apply]
    exact fun hu => Set.disjoint_left.mp he hu (exceptional_stable f hz k)
  have hu := (prime_equation_unit h hx _).mpr hn
  apply Nat.sInf_le
  simp only [mem_ofPred_eq,pow_one,Scheme.Hom.rawMap_apply]
  exact fun hm => mem_nonunits_iff.mp hm (hu.map _)

include h hd hr hx hi he in
theorem subcritical_depth (ht : ThinRamification f d) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z : X, IsClosed {z} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  have := h.smooth
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [h.rdim,h.rdim])
  obtain ⟨s,hs,hh⟩ := ht
  obtain ⟨r,rpos,hq⟩ := block_size (show d-1 < d by omega) ((coverDegree f + 1)^s.card)
    (one_le_pow₀ (by omega))
  obtain ⟨N,hN⟩ := depth_initial f h hx
  let S := {z : X | IsClosed {z}}
  refine growth_of_block (⇑f) S (fun _ hz => image_closed f hz) (depth f x) hd
    (D := coverDegree f + 1) (Nat.succ_pos _) (fun z _ => hN z)
    (fun z hz k => (depth_coarse f h hx hz k).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))) rpos hq
    (block_bound f h hx (by omega) s hs hh r) ?_
  rintro z hz ⟨a,ha,hz'⟩
  by_cases hy : ∃ y, (⇑f)^[a] y = z ∧ y ≠ z
  · exact periodic_gain h f hx hi hz ha hz' hy hd hr
  have hp : z ∈ exceptionalPoints f := ⟨hz,a,ha,hz',fun y h => of_not_not fun hn =>
    hy ⟨y,h,hn⟩⟩
  filter_upwards [eventually_gt_nhds (by exact_mod_cast hd : (1:ℝ) < d)] with b hb
  refine ⟨1,le_rfl,fun k => ?_⟩
  rw [one_mul]
  exact (show (depth f x z k : ℝ) ≤ 1 by exact_mod_cast exceptional_depth h f hx he hp k).trans
    (one_le_pow₀ hb.le)

include h hd hr hx hi he in
theorem algebraic_multiplicity (ht : ThinRamification f d) :
    ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
      (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k) := by
  obtain ⟨b,C,hb,hbd,hC,hv⟩ := subcritical_depth h f hd hr hx hi he ht
  have := h.smooth
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [h.rdim,h.rdim])
  exact ⟨fun k => ⌊C * b^k⌋₊,fun k => bounded_by_depth f h hx
    (fun z hz => Nat.le_floor (hv z hz k)),rate_small hb hbd hC⟩

include h hd hr he in
theorem small_of_thin (hc : x ∈ primes f)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    (hp : 0 < weight (primeLine x) x) (ht : ThinRamification f d) :
    SmallBranch f d :=
  ⟨x,hc,hi,hp,algebraic_multiplicity h f hd hr hc.1 hi he ht⟩

end DML.Ramification
