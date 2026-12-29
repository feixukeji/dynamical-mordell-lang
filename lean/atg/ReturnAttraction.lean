module

public import AttractionGrowth

/-! A return map at an exceptional point has a strict rate gap whenever
the curve misses all cycles where the full rate is attained. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} (f : X ⟶ X)

theorem exceptional_return [IsFinite f] [IsDominant f] {z : X} (hz : z ∈ exceptionalPoints f)
    {a : ℕ} (_ha : 0 < a) (he : (⇑f)^[a] z = z) (w : X) (hw : (⇑f)^[a] w = z) : w = z := by
  have aux (k : ℕ) {p : X} (hp : p ∈ exceptionalPoints f)
      (u v : X) (h : (⇑f)^[k] u = p) (h' : (⇑f)^[k] v = p) : u = v := by
    induction k generalizing p with
    | zero => exact h.trans h'.symm
    | succ k ih =>
      rw [iterate_succ_apply'] at h h'
      have eq := unique_before f hp h h'
      exact ih (exceptional_back f (h'.symm ▸ hp)) eq rfl
  exact aux a hz w z hw he

variable {K : Type} [Field K] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    [IsFinite f] [IsDominant f] [Flat f]
    {d : ℕ} (hd : 1 < d) (hr : coverDegree f ≤ d^2)
    {x : X} (hx : Order.height x = 1) (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    (he : Disjoint (closure {x}) (maximalCycles f d))

include π dim hx hi he hd hr in
theorem return_gap {z : X} (hz : z ∈ exceptionalPoints f)
    {a : ℕ} (ha : 0 < a) (hfix : (⇑f)^[a] z = z) :
    ∀ᶠ b in 𝓝 (d : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ,
      (depth (morphismIterate f a) x z k : ℝ) ≤ C * b^(a*k) := by
  let g := morphismIterate f a
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := iterate_dominant f a
  obtain ⟨_,_⟩ := finite_flat_iterate f a
  have hgz : g z = z := (iterate_apply f a z).trans hfix
  by_cases hm : z ∈ closure {x}
  · have hgap : ¬ MaximalAttraction g z (d^a) := fun ht =>
      Set.disjoint_left.mp he hm ⟨hz.1,a,ha,hfix,exceptional_return f hz ha hfix,ht⟩
    have hne : g x ≠ x := fun eq => ha.ne' (hi (show (⇑f)^[a] x = (⇑f)^[0] x from
      (iterate_apply f a x).symm.trans eq))
    have hr' : coverDegree g ≤ (d^a)^2 := by
      rw [degree_iterate f a,← pow_mul,Nat.mul_comm a 2,pow_mul]
      exact Nat.pow_le_pow_left hr _
    obtain ⟨r,C,hr₁,hr₂,hC,h⟩ := fixed_rate_gap π dim g hz.1 hgz (one_lt_pow₀ hd ha.ne') hr'
      hx hne hgap
    rw [Nat.cast_pow] at hr₂
    have hc : ContinuousAt (fun b : ℝ => b^a) (d : ℝ) := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hc hr₂] with b hb
    refine ⟨C,hC,fun k => ?_⟩
    rw [pow_mul]
    exact (h k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hr₁) hb.le _) (zero_le_one.trans hC))
  filter_upwards [eventually_gt_nhds (by exact_mod_cast hd : (1:ℝ) < d)] with b hb
  refine ⟨1,le_rfl,fun k => ?_⟩
  have hle : depth g x z k ≤ 1 := by
    apply Nat.sInf_le
    simp only [mem_ofPred_eq,pow_one,Scheme.Hom.rawMap_apply]
    have hnk : morphismIterate g k z ∉ closure {x} := by rw [iterate_apply,iterate_fixed hgz]; exact hm
    exact fun ht => mem_nonunits_iff.mp ht
      (((prime_equation_unit (rank_two π dim) hx _).mpr hnk).map _)
  rw [one_mul]
  exact (show (depth g x z k : ℝ) ≤ 1 by exact_mod_cast hle).trans (one_le_pow₀ hb.le)

end DML.Ramification
