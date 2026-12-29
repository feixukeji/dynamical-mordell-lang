module

public import NumericTest

/-! A surjective self-map of a projective integral surface cannot
contract a curve. The argument needs no smoothness or normality:
a contraction would supply infinitely many independent numerical
classes of pullbacks of a fixed ample line bundle. -/
@[expose] public noncomputable section
namespace DML.Numeric
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Function
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

theorem triangular {I J : Type*} [LinearOrder I] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (v : I → V) (ℓ : J → V →ₗ[ℝ] ℝ)
    (test : ∀ i, ∃ j, ℓ j (v i) ≠ 0 ∧ ∀ k > i, ℓ j (v k) = 0) :
    LinearIndependent ℝ v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a he i hi
  by_contra h
  let t := s.filter (fun j => a j ≠ 0)
  have hn : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
  let m := t.min' hn
  obtain ⟨hm,ham⟩ := Finset.mem_filter.mp (show m ∈ t from t.min'_mem hn)
  obtain ⟨j,hj,ht⟩ := test m
  have e := congrArg (ℓ j) he
  rw [map_zero,map_sum,Finset.sum_eq_single_of_mem m hm] at e
  · rw [map_smul,smul_eq_mul] at e
    exact mul_ne_zero ham hj e
  · intro k hk hkm
    rw [map_smul]
    by_cases ha : a k = 0
    · rw [ha,zero_smul]
    · rw [ht k (lt_of_le_of_ne (t.min'_le k (Finset.mem_filter.mpr ⟨hk,ha⟩)) hkm.symm),
        smul_zero]

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (π : X ⟶ Sp k) [IsProjective π] (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
include π hd hf

/-- All first contraction times, over all nonclosed points at once. -/
theorem finite_delays : {n : ℕ | ∃ x : X, ¬ IsClosed {((⇑f)^[n] x)} ∧
    IsClosed {((⇑f)^[n+1] x)}}.Finite := by
  have := IsProjective.isProper π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  have := nOne_finite π
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple π
  let S := {n : ℕ | ∃ x : X, ¬ IsClosed {((⇑f)^[n] x)} ∧ IsClosed {((⇑f)^[n+1] x)}}
  let v := fun i : S => numClass ((morphismIterate f i.val).lineMap H)
  let ℓ := fun t : Test X => (LinearMap.proj t).comp (NOne X).subtype
  apply (triangular v ℓ _).finite
  intro i
  obtain ⟨x,hx,hc⟩ := i.property
  obtain ⟨t,hn,ht⟩ := contraction_test π f hd hH i.val x hx hc
  exact ⟨t,hn,fun j hj => ht j.val hj⟩

theorem reflects_closed (x : X) (hc : IsClosed {f x}) : IsClosed {x} := by
  have := IsProjective.isProper π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  have sur : Function.Surjective f :=
    range_eq_univ.mp (f.isClosedMap.isClosed_range.closure_eq.symm.trans f.denseRange.closure_range)
  by_contra h
  have bad := finite_delays π hd f hf
  apply Set.infinite_univ (α := ℕ)
  apply bad.subset
  intro n _
  obtain ⟨z,hz⟩ := sur.iterate n x
  exact ⟨z,by rwa [hz],by rwa [iterate_succ_apply',hz]⟩

end DML.Numeric
