import UnequalRationalOrbit

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

theorem visits_of_repeat {T : Type} (f : T → T) (x : T) (W : Set T)
    {m n : ℕ} (hmn : m < n) (he : f^[m] x = f^[n] x) : DML.Visits f x W := by
  refine ⟨n-m,by omega,?_⟩
  apply eventually_atTop.mpr
  refine ⟨m,fun k hk => ?_⟩
  have hh : f^[k + (n-m)] x = f^[k] x := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    calc
      _ = f^[t] (f^[n] x) := by rw [← iterate_add_apply]; congr 1; omega
      _ = f^[t] (f^[m] x) := congrArg _ he.symm
      _ = _ := by rw [← iterate_add_apply, Nat.add_comm t m]
  exact iff_of_eq (congrArg (· ∈ W) hh)

set_option backward.isDefEq.respectTransparency false in
theorem curve_visits {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (hd : topologicalKrullDim X = 1) (f : X ⟶ X) (x : X)
    (W : Set X) (hW : IsClosed W) : DML.Visits f x W := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  by_cases hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x)
  · by_cases hw : W = univ
    · subst W
      exact ⟨1,by decide,Eventually.of_forall fun _ => iff_of_true (mem_univ _) (mem_univ _)⟩
    · exact DML.PeriodicTail.of_eventually_not
        (avoids_finite hi (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve hd hW hw).1)
  · obtain ⟨m,n,he,hn⟩ := Function.not_injective_iff.mp hi
    rcases lt_or_gt_of_ne hn with h|h
    · exact visits_of_repeat f x W h he
    · exact visits_of_repeat f x W h he.symm

end DML.Product
