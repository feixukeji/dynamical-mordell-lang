module

public import ReturnAttraction

/-! Split an orbit into residue classes for the return map. The endpoint
on the prime, rather than the starting point on the cycle, is tested. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f]
    {x : X} (hx : Order.height x = 1) {z : X}

include π dim hx in
theorem depth_prefix (hz : IsClosed {z}) (r k : ℕ) :
    depth f x z (r+k) ≤ coverDegree f ^ r * depth f x ((⇑f)^[r] z) k := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_add,iterate_succ_apply,pow_succ',mul_assoc]
    exact (depth_coarse f (rank_two π dim) hx hz _).trans
      (Nat.mul_le_mul_left _ (ih (image_closed f hz)))

include π dim hx in
theorem periodic_maximum_gap (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    {d : ℕ} (hd : 1 < d) (hr : coverDegree f ≤ d^2)
    (he : Disjoint (closure {x}) (maximalCycles f d))
    (hz : IsClosed {z}) {a : ℕ} (ha : 0 < a) (hfix : (⇑f)^[a] z = z) :
    ∀ᶠ b in 𝓝 (d : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  by_cases hy : ∃ y, (⇑f)^[a] y = z ∧ y ≠ z
  · exact periodic_gain (rank_two π dim) f hx hi hz ha hfix hy hd hr
  have hp : z ∈ exceptionalPoints f := ⟨hz,a,ha,hfix,fun y h => of_not_not fun hn =>
    hy ⟨y,h,hn⟩⟩
  have hf (r : Fin a) : (⇑f)^[a] ((⇑f)^[r.val] z) = (⇑f)^[r.val] z := by
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,hfix]
  have h := eventually_all.mpr (fun r : Fin a =>
    return_gap f π dim hd hr hx hi he (exceptional_stable f hp r.val) ha (hf r))
  filter_upwards [h,eventually_gt_nhds (by exact_mod_cast hd : (1:ℝ) < d)] with b hb hb'
  choose C hC hc using hb
  let B (r : Fin a) := (coverDegree f : ℝ)^r.val * C r
  obtain ⟨M,hM⟩ := (finite_range B).bddAbove
  refine ⟨max 1 M,le_max_left ..,fun k => ?_⟩
  let r : Fin a := ⟨k%a,Nat.mod_lt _ ha⟩
  suffices bound : ∀ l, (depth f x z (r.val+a*l) : ℝ) ≤ max 1 M * b^(r.val+a*l) by
    simpa only [show r.val+a*(k/a) = k from Nat.mod_add_div _ _] using bound (k/a)
  intro l
  have hh := hc r l
  have eq : depth (morphismIterate f a) x ((⇑f)^[r.val] z) l =
      depth f x ((⇑f)^[r.val] z) (a*l) := by simp only [depth,iterate_mul_hom]
  rw [eq] at hh
  calc
    _ ≤ (coverDegree f : ℝ)^r.val * (depth f x ((⇑f)^[r.val] z) (a*l) : ℝ) := by
      exact_mod_cast depth_prefix π dim f hx hz r.val (a*l)
    _ ≤ (coverDegree f : ℝ)^r.val * (C r * b^(a*l)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = B r * b^(a*l) := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul ((hM (mem_range_self r)).trans (le_max_right ..))
      (pow_le_pow_right₀ hb'.le (Nat.le_add_left _ _))
      (pow_nonneg (zero_le_one.trans hb'.le) _) (zero_le_one.trans (le_max_left ..))

end DML.Ramification
