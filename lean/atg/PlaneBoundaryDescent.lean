module

public import PlaneTower
public import PlaneTowerMap

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter IsLocalRing
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 1800000 in
theorem descend_boundary_failure {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (E : IntermediateField ℚ K) (hE : E.FG) [Algebra.IsAlgebraic E K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (x : space K) (hx : IsClosed {x}) (Y : Set (space K)) (hY : IsClosed Y)
    (bad : ¬ Visits f x Y)
    (D : Set (space K)) (hD : IsClosed D) (hinv : (⇑f) ⁻¹' D = D) (off : x ∉ D) :
    ∃ L : IntermediateField ℚ K, L.FG ∧ Algebra.trdeg ℚ L = Algebra.trdeg ℚ K ∧
      ∃ (g : space L ⟶ space L), g ≫ base L = base L ∧
        f ≫ dropPlane (Sp.map (algebraMap L K)) = dropPlane (Sp.map (algebraMap L K)) ≫ g ∧
        ∃ z ∈ DML.Graph.rational (base L), ∃ Z : Set (space L), IsClosed Z ∧ ¬ Visits g z Z ∧
        ∃ T : Set (space L), IsClosed T ∧ (⇑g) ⁻¹' T = T ∧ z ∉ T ∧
          (⇑(dropPlane (Sp.map (algebraMap L K)))) ⁻¹' T = D := by
  classical
  obtain ⟨s,hs,he⟩ := IntermediateField.fg_def.mp hE
  let S := (RingTower.alg ℚ K).spec
  let f' : (planes S).obj ⊤ ⟶ (planes S).obj ⊤ := f
  let Y' : Set ((planes S).obj ⊤) := Y
  have hf' : f' ≫ forget S ⊤ = forget S ⊤ := hf
  have hY' : IsClosed Y' := hY
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp K))
  have := IsProjective.isProper (base K)
  have : LocallyOfFiniteType (base K) := inferInstance
  let a := pointOfClosedPoint (base K) x hx
  let a' : S.obj ⊤ ⟶ (planes S).obj ⊤ := a
  have ha' : a' ≫ forget S ⊤ = 𝟙 _ := by
    change a ≫ base K = 𝟙 _
    exact pointOfClosedPoint_comp (base K) x hx
  have hc := plane_cartesian S
  have hfp (i : WithTop (Finset K)) : IsFP (forget S i) := by
    have : Smooth (forget S i) := inferInstanceAs (Smooth
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    have : IsProper (forget S i) := inferInstanceAs (IsProper
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    exact ⟨⟩
  have hfp (i : WithTop (Finset K)) : IsFP (forget S i) := by
    have : Smooth (forget S i) := inferInstanceAs (Smooth
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    have : IsProper (forget S i) := inferInstanceAs (IsProper
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    exact ⟨⟩
  have := hc.good hfp
  have : IsLocallyNoetherian ((planes S).obj ⊤) := by
    have := (hfp ⊤).toLocallyOfFinitePresentation
    exact LocallyOfFiniteType.isLocallyNoetherian (forget S ⊤)
  let D' : Set ((planes S).obj ⊤) := D
  have hD' : IsClosed D' := hD
  have hpt := hc.descends (fun i => (hfp i).toLocallyOfFinitePresentation)
    (Tower.cartesian_id S).natural a' ha'
  have hs' := eventually_ge_stages (show (↑hs.toFinset : WithTop (Finset K)) ≠ ⊤ from
    WithTop.coe_ne_top)
  obtain ⟨i,hi0,hi'⟩ := ((plane_descends S f' hf' (Y := Y') hY').and
    ((Critical.descend_closed (Z := planes S) hD').and (hpt.and hs'))).exists_stage
  obtain ⟨hi, hiD, hp', hsi⟩ := hi'
  obtain ⟨T,hT,ht⟩ := hiD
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
  have hfg : L.FG := IntermediateField.fg_adjoin_of_finite i.finite_toSet
  let _ : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower E L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := ↥E) (A := K) (↥L)
  have htr : Algebra.trdeg ℚ L = Algebra.trdeg ℚ K := by
    have := trdeg_add_eq ℚ L (A := K)
    rw [show Algebra.trdeg (↥L) K = 0 from trdeg_eq_zero, add_zero] at this
    exact this
  let j : space K ⟶ space L := prod.map (Sp.map (algebraMap L K)) (𝟙 _)
  have hj : f ≫ j = j ≫ g := heg.symm
  have hjz : j ⁻¹' Z = Y := hz
  have hv' : v ≫ base L = 𝟙 _ := hv
  have hev' : Sp.map (algebraMap L K) ≫ v = a ≫ j := hev
  let z := (⟨v⟩ : (space L).pt L).support
  have hz' : j x = z := by
    have heval := congrArg (fun h : Sp K ⟶ space L => h (show Sp K from closedPoint K)) hev'
    change v ((Sp.map (algebraMap L K)) (show Sp K from closedPoint K)) =
      j (a (show Sp K from closedPoint K)) at heval
    have hsp : Sp.map (algebraMap L K) (show Sp K from closedPoint K) =
        (show Sp L from closedPoint L) := Subsingleton.elim _ _
    rw [hsp,show a (show Sp K from closedPoint K) = x from pointOfClosedPoint_apply ..] at heval
    exact heval.symm
  have hjt : (⇑j) ⁻¹' T = D := ht
  have hsur : Function.Surjective (⇑j) := by
    have hs : Function.Surjective (⇑(Sp.map (algebraMap L K))) := by
      intro y
      exact ⟨(show Sp K from closedPoint K), Subsingleton.elim _ _⟩
    have : Surjective (Sp.map (algebraMap L K)) := (surjective_iff _).mpr hs
    have sq : IsPullback j (base K) (base L) (Sp.map (algebraMap L K)) :=
      plane_square _
    have : Surjective j := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
    exact j.surjective
  have htinv : (⇑g) ⁻¹' T = T := by
    apply (Function.Surjective.preimage_injective hsur)
    ext q
    change g (j q) ∈ T ↔ j q ∈ T
    have hh : j (f q) = g (j q) := congrArg (fun t : space K ⟶ space L => t q) hj
    rw [← hh]
    exact Set.ext_iff.mp hinv q |> fun hh => by
      change f q ∈ D ↔ q ∈ D at hh
      rw [← hjt] at hh
      exact hh
  have hzt : z ∉ T := by
    rw [← hz']
    intro h
    apply off
    rw [← hjt]
    exact h
  refine ⟨L,hfg,htr,g,hg,hj,z,⟨⟨v⟩,hv',rfl⟩,Z,hZ,?_,T,hT,htinv,hzt,hjt⟩
  intro h
  apply bad
  rw [← hz', ← hjz] at *
  exact (DML.lift_visits j hj x Z).mpr h

end DML.ProjectivePlane
