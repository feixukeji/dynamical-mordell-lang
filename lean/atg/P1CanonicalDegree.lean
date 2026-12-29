import P1SquareMap
import CanonicalFloor

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification
open scoped ENat

attribute [local instance] Line.integral_source
local instance (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    IsFinite (squareP1 K) := (squareP1_finite_dominant K).1
local instance (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    IsDominant (squareP1 K) := (squareP1_finite_dominant K).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem p1_canonical_degree (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    degree (canonical (lineBase K)) = -2 := by
  classical
  have : IsProjective (lineBase K) := inferInstance
  have h := Line.source_smooth K
  let b := squareP1 K
  have hb : b ≫ lineBase K = lineBase K := squareP1_over K
  have : Flat b := b.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (b x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  let J := h.jacobian h hb
  have hreg : (canonical (lineBase K) / b.lineMap (canonical (lineBase K))).Reg J :=
    h.reg_jacobian h hb
  have hn : J ≠ 0 := fun hh =>
    jacobian_ne_zero h h b hb (genericPoint (source K)) (congrFun hh _)
  let y (i : Fin 2) : source K := ProjectiveLine.center (Sp K) i (closedPoint K)
  have hy (i : Fin 2) : IsClosed {y i} := squareP1_center_closed K i
  have hfix (i : Fin 2) : b (y i) = y i := by
    have he : y i ∈ (⇑b) ⁻¹' {y i} := by
      rw [show (⇑b) ⁻¹' {y i} = {y i} from squareP1_center K i]
      exact mem_singleton _
    exact he
  have hlen (i : Fin 2) : localLength b (y i) = 2 := by
    have he := singleton_length (lineBase K) b (y i)
      (by rw [hfix]; exact hy i)
      (by rw [hfix]; exact squareP1_center K i)
    rw [show coverDegree b = 2 from squareP1_degree K] at he
    exact he
  have hf := finiteZeros (lineBase K) (Line.source_dim K).le hreg hn
  have hpos (i : Fin 2) : 0 < (vanishing J (y i)).toNat := by
    have hj := jacobian_order_of_length h b hb (y i) (hy i)
      (by rw [hfix]; exact hy i) (by decide : 0 < 2) (hlen i)
    rw [show 2 - 1 = 1 by decide, pow_one] at hj
    exact ENat.toNat_pos (mt (vanishing_eq_zero (y i)).mp (mem_nonunits_iff.mp hj))
      (hf.length _).ne
  let V : source K → ℕ := fun z => (vanishing J z).toNat
  have hV : Function.HasFiniteSupport V := by
    apply hf.finite.subset
    intro z hz
    change V z ≠ 0 at hz
    change vanishing J z ≠ 0
    intro he
    exact hz (by simp [V, he])
  have hne : y 0 ≠ y 1 := squareP1_centers_ne K
  have hsub : ({y 0, y 1} : Finset (source K)) ⊆ hV.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (Set.Finite.mem_toFinset hV).mpr (Nat.ne_of_gt (hpos 0))
    · exact (Set.Finite.mem_toFinset hV).mpr (Nat.ne_of_gt (hpos 1))
  have hlow : 2 ≤ ∑ z ∈ hV.toFinset, V z := calc
    2 = ∑ _z ∈ ({y 0, y 1} : Finset (source K)), 1 := by simp [hne]
    _ ≤ ∑ z ∈ ({y 0, y 1} : Finset (source K)), V z := by
      apply Finset.sum_le_sum
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hpos 0
      · exact hpos 1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
  have hz : zeros J = ∑ z ∈ hV.toFinset, V z := by
    change (∑ᶠ z, V z) = _
    exact finsum_eq_sum V hV
  have he := degree_eq_zeros (lineBase K) (Line.source_dim K) hreg hn
  rw [degree_div (lineBase K) (Line.source_dim K),
    flat_projection (lineBase K) (Line.source_dim K) (lineBase K) (Line.source_dim K) b hb,
    show coverDegree b = 2 from squareP1_degree K, hz] at he
  have hlo := canonical_floor h
  omega

end DML.ProjectivePlane
