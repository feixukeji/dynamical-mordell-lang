import LinePowerForm
import PlanePointDescent
import PlaneTowerMap

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter IsLocalRing
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 1800000 in
theorem descend_linear_failure {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) (bad : ¬ SchemeDML f)
    (a : Triple K) :
    ∃ L : IntermediateField ℚ K, L.FG ∧ (∀ i, a i ∈ L) ∧
      ∃ g : space L ⟶ space L, g ≫ base L = base L ∧
        f ≫ dropPlane (Sp.map (algebraMap L K)) = dropPlane (Sp.map (algebraMap L K)) ≫ g ∧
        ¬ SchemeDML g := by
  classical
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  unfold SchemeDML at bad
  push Not at bad
  obtain ⟨x,Y,hY,hbad⟩ := bad
  obtain ⟨n,hx,hb⟩ := DML.closed_tail (surface K).le f hY hbad
  let y := (⇑f)^[n] x
  have bad : ¬ Visits f y Y := hb
  classical
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range a)
  have hE : E.FG := IntermediateField.fg_adjoin_of_finite (Set.finite_range a)
  obtain ⟨s,hs,he⟩ := IntermediateField.fg_def.mp hE
  let S := (RingTower.alg ℚ K).spec
  let f' : (planes S).obj ⊤ ⟶ (planes S).obj ⊤ := f
  let Y' : Set ((planes S).obj ⊤) := Y
  have hf' : f' ≫ forget S ⊤ = forget S ⊤ := hf
  have hY' : IsClosed Y' := hY
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp K))
  have := IsProjective.isProper (base K)
  have : LocallyOfFiniteType (base K) := inferInstance
  let pt := pointOfClosedPoint (base K) y hx
  let a' : S.obj ⊤ ⟶ (planes S).obj ⊤ := pt
  have ha' : a' ≫ forget S ⊤ = 𝟙 _ := by
    change pt ≫ base K = 𝟙 _
    exact pointOfClosedPoint_comp (base K) y hx
  have hc := plane_cartesian S
  have hfp (i : WithTop (Finset K)) : IsFP (forget S i) := by
    have : Smooth (forget S i) := inferInstanceAs (Smooth
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    have : IsProper (forget S i) := inferInstanceAs (IsProper
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    exact ⟨⟩
  have hpt := hc.descends (fun i => (hfp i).toLocallyOfFinitePresentation)
    (Tower.cartesian_id S).natural a' ha'
  have hs' := eventually_ge_stages (show (↑hs.toFinset : WithTop (Finset K)) ≠ ⊤ from
    WithTop.coe_ne_top)
  obtain ⟨i,hi0,hi'⟩ := ((plane_descends S f' hf' (Y := Y') hY').and (hpt.and hs')).exists_stage
  obtain ⟨hi, hp', hsi⟩ := hi'
  lift i to Finset K using hi0
  obtain ⟨g,Z,hg,heg,hZ,hz⟩ := hi
  obtain ⟨v,hv,hev⟩ := hp'
  let L := IntermediateField.adjoin ℚ (i : Set K)
  have hEL : E ≤ L := by
    rw [← he]
    apply IntermediateField.adjoin_le_iff.mpr
    intro k hk
    exact IntermediateField.subset_adjoin _ _ (show k ∈ (i : Set K) from
      (show hs.toFinset ⊆ i from WithTop.coe_le_coe.mp hsi) (by simpa using hk))
  have hmem (j : Fin 3) : a j ∈ L := hEL (IntermediateField.subset_adjoin _ _ (mem_range_self j))
  have hfg : L.FG := IntermediateField.fg_adjoin_of_finite i.finite_toSet
  let j : space K ⟶ space L := prod.map (Sp.map (algebraMap L K)) (𝟙 _)
  have hj : f ≫ j = j ≫ g := heg.symm
  have hjz : j ⁻¹' Z = Y := hz
  have hv' : v ≫ base L = 𝟙 _ := hv
  have hev' : Sp.map (algebraMap L K) ≫ v = pt ≫ j := hev
  let z := (⟨v⟩ : (space L).pt L).support
  have hz' : j y = z := by
    have heval := congrArg (fun h : Sp K ⟶ space L => h (show Sp K from closedPoint K)) hev'
    change v ((Sp.map (algebraMap L K)) (show Sp K from closedPoint K)) =
      j (pt (show Sp K from closedPoint K)) at heval
    have hsp : Sp.map (algebraMap L K) (show Sp K from closedPoint K) =
        (show Sp L from closedPoint L) := Subsingleton.elim _ _
    rw [hsp,show pt (show Sp K from closedPoint K) = y from pointOfClosedPoint_apply ..] at heval
    exact heval.symm
  refine ⟨L,hfg,hmem,g,hg,?_,?_⟩
  · exact hj
  intro h
  have hv' : ¬ Visits g z Z := by
    intro hh
    apply bad
    rw [← hz'] at hh
    rw [← hjz]
    exact (DML.lift_visits j hj y Z).mpr hh
  exact hv' (h z Z hZ)

end DML.ProjectivePlane
