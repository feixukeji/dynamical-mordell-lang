module

public import LineIncidence

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

abbrev linearSection {K : Type} [Field K] (a : Fin 3 → K) : (space K).Raw :=
  DML.Equations.combination (base K) (PSpace.relX (Sp K)) a

private def row {K : Type} [Field K] (v : Fin 3 → K) (i j : Fin 3) : Fin 3 → K :=
  Pi.single j 1 - (v j / v i) • Pi.single i 1

private theorem row_sum {K : Type} [Field K] (v w : Fin 3 → K) (i j : Fin 3) :
    (∑ k, row v i j k * w k) = w j - v j / v i * w i := by
  classical
  simp [row, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem nonunit_section_iff {K : Type} [Field K] [IsAlgClosed K]
    (p : space K) (hp : IsClosed {p}) (a : Fin 3 → K) :
    ¬ IsUnit (linearSection a p) ↔
      ∑ i, a i * (closedRelativePoint p hp).val.eval (PSpace.relX (Sp K) i) = 0 := by
  let x := closedRelativePoint p hp
  have hx : x.val.hom ≫ base K = 𝟙 _ := by
    have h := congrArg Scheme.pt.hom x.property
    exact h
  let t := linearSection a
  have he : x.val.eval t =
      ∑ i, a i * x.val.eval (PSpace.relX (Sp K) i) :=
    DML.Equations.evaluate _ _ _ _ hx
  change ¬ IsUnit (t p) ↔ _
  rw [← he, Scheme.pt.eval_eq_zero_iff]
  change ¬ IsUnit (t p) ↔ t x.val.support ∈ _
  rw [closedRelativePoint_support]
  exact mem_nonunits_iff.symm

set_option backward.isDefEq.respectTransparency false in
theorem projection_forms {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (p : space K) (hp : IsClosed {p}) :
    ∃ a b : Fin 3 → K,
      (∀ z : space K, (¬ IsUnit (linearSection a z) ∧ ¬ IsUnit (linearSection b z)) ↔ z = p) ∧
      ∀ α β : K, α ≠ 0 ∨ β ≠ 0 → α • a + β • b ≠ 0 := by
  classical
  let x := closedRelativePoint p hp
  let v : Fin 3 → K := fun i => x.val.eval (PSpace.relX (Sp K) i)
  have hv : PSpace.Rep (PSpace.relPt x) v := (PSpace.hasCoords_relX (Sp K)).rep x.val
  obtain ⟨i, hi⟩ := hv.unimod.exists_isUnit
  have hi' : v i ≠ 0 := hi.ne_zero
  let j := i.succAbove (0 : Fin 2)
  let k := i.succAbove (1 : Fin 2)
  have hj : j ≠ i := Fin.succAbove_ne _ _
  have hk : k ≠ i := Fin.succAbove_ne _ _
  have hjk : j ≠ k := fun h => (by decide : (0 : Fin 2) ≠ 1)
    (Fin.succAbove_right_injective h)
  let a := row v i j
  let b := row v i k
  have hvi (m : Fin 3) : ∑ n, row v i m n * v n = 0 := by
    rw [row_sum]
    field_simp
    ring
  have hclosed (z : space K) (hz : IsClosed {z}) :
      (¬ IsUnit (linearSection a z) ∧ ¬ IsUnit (linearSection b z)) ↔ z = p := by
    rw [nonunit_section_iff z hz a, nonunit_section_iff z hz b]
    let y := closedRelativePoint z hz
    let w : Fin 3 → K := fun n => y.val.eval (PSpace.relX (Sp K) n)
    have hw : PSpace.Rep (PSpace.relPt y) w := (PSpace.hasCoords_relX (Sp K)).rep y.val
    change ((∑ n, a n * w n = 0) ∧ (∑ n, b n * w n = 0)) ↔ z = p
    constructor
    · rintro ⟨ha, hb⟩
      have ha' : w j = v j / v i * w i := sub_eq_zero.mp ((row_sum v w i j).symm.trans ha)
      have hb' : w k = v k / v i * w i := sub_eq_zero.mp ((row_sum v w i k).symm.trans hb)
      have hprop (m : Fin 3) : w m = v m / v i * w i := by
        rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨n, rfl⟩
        · rw [div_self hi', one_mul]
        · fin_cases n
          · exact ha'
          · exact hb'
      have hcross (m n : Fin 3) : v m * w n = v n * w m := by
        rw [hprop n, hprop m]
        ring
      have hxy : x = y := PSpace.relPt_injective ((hv.eq_iff_cross hw).mpr hcross) |> fun h => h
      exact (closedRelativePoint_support z hz).symm.trans
        ((congrArg (fun t : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) =>
          t.val.support) hxy).symm.trans (closedRelativePoint_support p hp))
    · intro hz'
      subst z
      have hwv : w = v := by rfl
      rw [hwv]
      exact ⟨hvi j, hvi k⟩
  refine ⟨a, b, ?_, ?_⟩
  · have := LocallyOfFiniteType.jacobsonSpace (base K)
    let Z := ((space K).unitOpen (linearSection a) : Set (space K))ᶜ ∩
      ((space K).unitOpen (linearSection b) : Set (space K))ᶜ
    have hca : (hyperplane K).Reg (linearSection a) :=
      DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _
    have hcb : (hyperplane K).Reg (linearSection b) :=
      DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _
    have hcZ : IsClosed Z :=
      ((space K).unitOpen (linearSection a)).isOpen.isClosed_compl.inter
        ((space K).unitOpen (linearSection b)).isOpen.isClosed_compl
    have hm (z : space K) : z ∈ Z ↔
        ¬ IsUnit (linearSection a z) ∧ ¬ IsUnit (linearSection b z) :=
      and_congr (not_congr hca.mem_unitOpen) (not_congr hcb.mem_unitOpen)
    have heq : Z ∩ closedPoints (space K) = {p} ∩ closedPoints (space K) := by
      ext z
      exact ⟨fun h => ⟨(hclosed z h.2).mp ((hm z).mp h.1), h.2⟩,
        fun h => ⟨(hm z).mpr ((hclosed z h.2).mpr h.1), h.2⟩⟩
    have heq' : Z = {p} := by
      have hh := congrArg closure heq
      rwa [JacobsonSpace.closure_inter_closedPoints_eq_closure hcZ.isLocallyClosed,
        JacobsonSpace.closure_inter_closedPoints_eq_closure hp.isLocallyClosed,
        hcZ.closure_eq, hp.closure_eq] at hh
    intro z
    exact (hm z).symm.trans (by rw [heq']; exact Set.mem_singleton_iff)
  · intro α β hn hab
    have hα := congrFun hab j
    have hβ := congrFun hab k
    have hα' : α = 0 := by
      simpa [a, b, row, Pi.single_apply, hj, hk, hjk, hjk.symm, smul_eq_mul] using hα
    have hβ' : β = 0 := by
      simpa [a, b, row, Pi.single_apply, hj, hk, hjk, hjk.symm, smul_eq_mul] using hβ
    exact hn.elim (fun h => h hα') (fun h => h hβ')

end DML.ProjectivePlane
