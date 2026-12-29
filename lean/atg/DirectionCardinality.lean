module
public import PencilBase

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification
open scoped ENat

set_option backward.isDefEq.respectTransparency false in
theorem direction_cardinality {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (_hg : g ≫ lineBase K = lineBase K) {d : ℕ}
    (z : Fin (d+1) → source K) (hz : Function.Injective z) (y : source K)
    (he : ∀ i, g (z i) = y) (hy : IsClosed {y}) :
    letI := Line.integral_source K
    d < coverDegree g := by
  classical
  have := Line.integral_source K
  have hs := Line.source_smooth K
  have := hs.smooth
  have : Flat g := g.flat_of_smooth_lqf (lineBase K) (lineBase K)
    (fun x => by rw [hs.rdim, hs.rdim])
  have : IsProjective (lineBase K) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have : LocallyOfFinitePresentation g :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let i := pointOfClosedPoint (lineBase K) y hy
  have : IsClosedImmersion (i ≫ lineBase K) := by
    rw [pointOfClosedPoint_comp]
    infer_instance
  have : IsClosedImmersion i := .of_comp _ (lineBase K)
  let j := pullback.fst g i
  let t := pullback.snd g i
  have := t.finite_of_isFinite_field
  let _ := Fintype.ofFinite (pullback g i : Scheme)
  let k : Sp K := IsLocalRing.closedPoint K
  have hi : i k = y := pointOfClosedPoint_apply ..
  have heq : (coverDegree g : ℕ∞) = ∑ w : (pullback g i : Scheme), localLength g (j w) := by
    rw [← rank_eq_degree g (i k), ← Scheme.Hom.finrank_pullback_snd g i k,
      t.finrank_field]
    exact Finset.sum_congr rfl fun w _ => (fibre_length g i w).symm
  choose w hw _ using fun n => Scheme.Pullback.exists_preimage_pullback (z n) k ((he n).trans hi.symm)
  have hw' (n) : j (w n) = z n := hw n
  have hwi : Function.Injective w := fun m n h => hz ((hw' m).symm.trans
    ((congrArg j h).trans (hw' n)))
  have hle : ((d+1 : ℕ) : ℕ∞) ≤ ∑ a : (pullback g i : Scheme), localLength g (j a) := by
    calc
      ((d+1 : ℕ) : ℕ∞) = ∑ n : Fin (d+1), (1 : ℕ∞) := by simp
      _ ≤ ∑ n : Fin (d+1), localLength g (j (w n)) :=
        Finset.sum_le_sum fun n _ => Order.one_le_iff_pos.mpr (localLength_pos _ _)
      _ = ∑ a ∈ Finset.univ.image w, localLength g (j a) := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ h => hwi h
      _ ≤ ∑ a : (pullback g i : Scheme), localLength g (j a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
  rw [← heq] at hle
  exact Nat.lt_of_succ_le (ENat.natCast_le_natCast.mp hle)

end DML.ProjectivePlane
