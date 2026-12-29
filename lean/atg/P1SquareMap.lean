import RelativeCanonicalFibre
import DirectionMap
import CurveMapCanonical
import CurveRamificationOrder

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification IsLocalRing
attribute [local instance] Line.integral_source

def squareP1 (K : Type) [Field K] : source K ⟶ source K :=
  directionMap (lineBase K) (fun i : Fin 2 => PSpace.relX (Sp K) i ^ 2)
    ((PSpace.generates_relX (Sp K) (Fin 2)).pow 2)

theorem squareP1_over (K : Type) [Field K] : squareP1 K ≫ lineBase K = lineBase K :=
  prod.lift_fst ..

theorem squareP1_pull (K : Type) [Field K] :
    ((squareP1 K).lineMap (lineBundle K)).Isomorphic ((lineBundle K)^2) :=
  directionMap_pull (lineBase K) ((PSpace.generates_relX (Sp K) (Fin 2)).pow 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem squareP1_finite_dominant (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    IsFinite (squareP1 K) ∧ IsDominant (squareP1 K) := by
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  have hA : (lineBundle K).IsAmple :=
    (PSpace.isVeryAmple_relO1 (Fin 2) (Sp K)).isAmple
  have hn : ∃ a b : source K, squareP1 K a ≠ squareP1 K b := by
    by_contra! h
    have hh := DML.Numeric.degree_zero_of_constant (lineBase K) (Line.source_dim K)
      (squareP1 K) hA h
    rw [degree_congr (lineBase K) (Line.source_dim K) (squareP1_pull K),
      DML.Numeric.power_degree (lineBase K) (Line.source_dim K), lineBundle,
      degree_relO1_line] at hh
    norm_num at hh
  exact DML.Ramification.curve_map_nonconstant (lineBase K) (Line.source_smooth K)
    (lineBase K) (Line.source_smooth K) (squareP1 K) (squareP1_over K) hn

attribute [local instance] Line.integral_source

local instance squareP1_isFinite (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    IsFinite (squareP1 K) := (squareP1_finite_dominant K).1

local instance squareP1_isDominant (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    IsDominant (squareP1 K) := (squareP1_finite_dominant K).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem squareP1_degree (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    coverDegree (squareP1 K) = 2 := by
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstance
  have := (squareP1_finite_dominant K).1
  have := (squareP1_finite_dominant K).2
  have : Flat (squareP1 K) := (squareP1 K).flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (squareP1 K x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have hh := DML.Ramification.flat_projection (lineBase K) (Line.source_dim K)
    (lineBase K) (Line.source_dim K) (squareP1 K) (squareP1_over K) (lineBundle K)
  rw [degree_congr (lineBase K) (Line.source_dim K) (squareP1_pull K),
    DML.Numeric.power_degree (lineBase K) (Line.source_dim K), lineBundle,
    degree_relO1_line] at hh
  exact_mod_cast (show (coverDegree (squareP1 K) : ℤ) = 2 by simpa using hh.symm)

set_option backward.isDefEq.respectTransparency false in
theorem squareP1_chart (K : Type) [Field K] (i : Fin 2) (z : source K) :
    squareP1 K z ∈ ProjectiveLine.chart (Sp K) i ↔ z ∈ ProjectiveLine.chart (Sp K) i := by
  let h := (PSpace.generates_relX (Sp K) (Fin 2)).pow 2
  have he : squareP1 K ≫ (prod.snd : source K ⟶ PSpace (Fin 2)) = h.hom := prod.lift_snd ..
  rw [ProjectiveLine.chart_def]
  change (prod.snd : source K ⟶ PSpace (Fin 2)) (squareP1 K z) ∈ PSpace.chart i ↔
    z ∈ PSpace.relChart (Sp K) i
  rw [← Scheme.Hom.comp_apply, he, h.hasCoords.mem_chart, Pi.pow_apply,
    isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0), PSpace.isUnit_relX]

theorem squareP1_center (K : Type) [Field K] (i : Fin 2) :
    (⇑(squareP1 K)) ⁻¹' {ProjectiveLine.center (Sp K) i (IsLocalRing.closedPoint K)} =
      {ProjectiveLine.center (Sp K) i (IsLocalRing.closedPoint K)} := by
  classical
  let y := ProjectiveLine.center (Sp K) i (IsLocalRing.closedPoint K)
  obtain ⟨j,hij⟩ : ∃ j : Fin 2, i ≠ j := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hr : range (⇑(ProjectiveLine.center (Sp K) i)) = {y} := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact mem_singleton_iff.mpr (congrArg (ProjectiveLine.center (Sp K) i)
        (Subsingleton.elim w (IsLocalRing.closedPoint K)))
    · intro hz
      exact ⟨IsLocalRing.closedPoint K, (mem_singleton_iff.mp hz).symm⟩
  have hc : {y} = (ProjectiveLine.chart (Sp K) j : Set (source K))ᶜ :=
    hr.symm.trans (ProjectiveLine.range_center _ hij)
  change (⇑(squareP1 K)) ⁻¹' {y} = {y}
  ext z
  rw [hc]
  exact not_congr (squareP1_chart K j z)

theorem squareP1_center_closed (K : Type) [Field K] (i : Fin 2) :
    IsClosed {(ProjectiveLine.center (Sp K) i) (IsLocalRing.closedPoint K)} := by
  classical
  obtain ⟨j,hij⟩ : ∃ j : Fin 2, i ≠ j := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hr : range (⇑(ProjectiveLine.center (Sp K) i)) =
      {(ProjectiveLine.center (Sp K) i) (IsLocalRing.closedPoint K)} := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact mem_singleton_iff.mpr (congrArg (ProjectiveLine.center (Sp K) i)
        (Subsingleton.elim w (IsLocalRing.closedPoint K)))
    · intro hz
      exact ⟨IsLocalRing.closedPoint K, (mem_singleton_iff.mp hz).symm⟩
  rw [← hr, ProjectiveLine.range_center _ hij]
  exact (ProjectiveLine.chart (Sp K) j).isOpen.isClosed_compl

theorem squareP1_centers_ne (K : Type) [Field K] :
    (ProjectiveLine.center (Sp K) 0) (IsLocalRing.closedPoint K) ≠
      (ProjectiveLine.center (Sp K) 1) (IsLocalRing.closedPoint K) := by
  intro he
  have h0 := (ProjectiveLine.lands_center (Sp K) 0).mem (IsLocalRing.closedPoint K)
  have h1 : (ProjectiveLine.center (Sp K) 1) (IsLocalRing.closedPoint K) ∉
      ProjectiveLine.chart (Sp K) 0 := by
    have hh := ProjectiveLine.range_center (Sp K) (one_ne_zero : (1 : Fin 2) ≠ 0)
    exact (hh.le (mem_range_self (IsLocalRing.closedPoint K)))
  exact h1 (he ▸ h0)

end DML.ProjectivePlane
