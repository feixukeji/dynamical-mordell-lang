import MaximalCycle
import QuadraticObstruction

/-! On the plane the rate test may be stated entirely in terms of
periodic closed points. A test on the differential suffices as well. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Extension

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K^d))
include hf hd hp

theorem maximal_set [IsFinite f] [IsDominant f] :
    (maximalCycles f d).Finite ∧ (⇑f) ⁻¹' maximalCycles f d = maximalCycles f d ∧
    ∀ z, z ∈ maximalCycles f d ↔ IsClosed {z} ∧ ∃ a : ℕ, 0 < a ∧ (⇑f)^[a] z = z ∧
      MaximalAttraction (morphismIterate f a) z (d^a) := by
  have := integral K
  have h := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun w => by rw [h.rdim,h.rdim])
  have hr := polarized_rank (base K) (surface K) f hf (ample K) hd hp
  exact ⟨(exceptional_finite (base K) (surface K) f hf (ample K) hd hp).subset
      (maximal_subset f d),maximal_invariant f (base K) (surface K) hd hr,
      fun _ => maximal_iff f (base K) (surface K) hd hr⟩

theorem differential_test
    (h : ∀ z : space K, IsClosed {z} → ∀ a : ℕ, 0 < a → (⇑f)^[a] z = z →
      (⇑f)^[a] ⁻¹' {z} = {z} →
      ¬ localIdeal f z (a*2) ≤ maximalIdeal ((space K).Os z)^2) : FieldDML (base K) f hf := by
  by_contra bad
  have := integral K
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨_,_,_,⟨x,hx,hi⟩,_⟩ := closed_obstruction f hf bad
  obtain ⟨z,_,hz,a,ha,he,hu,ht⟩ := maximal_on_curve f hf bad hd hp hx hi
  have hret : (⇑f)^[a] ⁻¹' {z} = {z} :=
    Subset.antisymm (fun w hw => hu w hw) (singleton_subset_iff.mpr he)
  apply h z hz a ha he hret
  have h₂ := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun w => by rw [h₂.rdim,h₂.rdim])
  have := iterate_dominant f a
  obtain ⟨_,_⟩ := finite_flat_iterate f a
  have hp' := polarized_iterate f hp a
  have hov := iterate_over f (base K) hf a
  have hd' := one_lt_pow₀ hd ha.ne'
  have hr := polarized_rank (base K) (surface K) _ hov (ample K) hd' hp'
  have hv := maximal_tangent (base K) (surface K) _ hz ((iterate_apply f a z).trans he)
    hd' hr hov ht
  change fibreIdeal (morphismIterate f (a*2)) z ≤ _
  rw [← iterate_mul_hom]
  exact hv

end DML.ProjectivePlane
