module

public import PlaneMultiplier

/-! Descend the map and target on a fixed projective plane. The chosen
tower has a genuine coordinate plane at every stage. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

variable {I : Type} [Preorder I]

abbrev planes (S : Tower I) : Tower I where
  obj i := S.obj i ⨯ PSpace (Fin 3)
  map h := prod.map (S.map h) (𝟙 _)
  map_refl i := by rw [S.map_refl,prod.map_id_id]
  map_comp h k := by rw [prod.map_map,S.map_comp,Category.id_comp]

abbrev forget (S : Tower I) (i : I) : (planes S).obj i ⟶ S.obj i := prod.fst

theorem plane_square {S T : Scheme.{0}} (e : S ⟶ T) :
    IsPullback (prod.map e (𝟙 (PSpace (Fin 3)))) prod.fst prod.fst e := by
  apply IsPullback.of_right _ (prod.map_fst ..)
    (IsPullback.of_hasBinaryProduct' T (PSpace (Fin 3))).flip
  rw [prod.map_snd,Category.comp_id,terminal.comp_from]
  exact (IsPullback.of_hasBinaryProduct' S (PSpace (Fin 3))).flip

theorem plane_cartesian (S : Tower I) : (planes S).Cartesian S (forget S) :=
  fun _ _ h => plane_square (S.map h)

theorem plane_descends [OrderTop I] [Stages I] (S : Tower I) [S.Good]
    [IsLocallyNoetherian (S.obj ⊤)]
    (f : (planes S).obj ⊤ ⟶ (planes S).obj ⊤) (hf : f ≫ forget S ⊤ = forget S ⊤)
    {Y : Set ((planes S).obj ⊤)} (hy : IsClosed Y) :
    ∀ᶠ i in stages I, ∃ (g : (planes S).obj i ⟶ (planes S).obj i)
      (Z : Set ((planes S).obj i)), g ≫ forget S i = forget S i ∧
      (planes S).map le_top ≫ g = f ≫ (planes S).map le_top ∧
      IsClosed Z ∧ (planes S).map le_top ⁻¹' Z = Y := by
  have hc := plane_cartesian S
  have hfp (i : I) : IsFP (forget S i) := by
    have : Smooth (forget S i) := inferInstanceAs (Smooth
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    have : IsProper (forget S i) := inferInstanceAs (IsProper
      (prod.fst : S.obj i ⨯ PSpace (Fin 3) ⟶ S.obj i))
    exact ⟨⟩
  have := hc.good hfp
  have : IsLocallyNoetherian ((planes S).obj ⊤) :=
    LocallyOfFiniteType.isLocallyNoetherian (forget S ⊤)
  filter_upwards [hc.descends (fun i => (hfp i).toLocallyOfFinitePresentation)
    hc.natural f hf,Critical.descend_closed (Z := planes S) hy] with i hi hz
  obtain ⟨g,hg,he⟩ := hi
  obtain ⟨Z,hZ,eq⟩ := hz
  exact ⟨g,Z,hg,he,hZ,eq⟩

set_option maxHeartbeats 800000 in
theorem descend_failure {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K)
    (hf : f ≫ base K = base K) (bad : ¬ SchemeDML f) :
    ∃ (E : IntermediateField ℚ K) (_ : E.FG) (g : space E ⟶ space E),
      g ≫ base E = base E ∧ ¬ SchemeDML g ∧
      f ≫ prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 3))) =
        prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 3))) ≫ g := by
  classical
  unfold SchemeDML at bad
  push Not at bad
  obtain ⟨x,Y,hY,hbad⟩ := bad
  let S := (RingTower.alg ℚ K).spec
  let f' : (planes S).obj ⊤ ⟶ (planes S).obj ⊤ := by
    change space K ⟶ space K
    exact f
  let Y' : Set ((planes S).obj ⊤) := by
    change Set (space K)
    exact Y
  have hf' : f' ≫ forget S ⊤ = forget S ⊤ := by
    change f ≫ base K = base K
    exact hf
  have hY' : IsClosed Y' := by change IsClosed Y; exact hY
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp K))
  obtain ⟨i,hi,g,Z,hg,he,hZ,hz⟩ := (plane_descends S f' hf' (Y := Y') hY').exists_stage
  lift i to Finset K using hi
  let E := IntermediateField.adjoin ℚ (i : Set K)
  let j : space K ⟶ space E := prod.map (Sp.map (algebraMap E K)) (𝟙 _)
  refine ⟨E,IntermediateField.fg_adjoin_of_finite i.finite_toSet,g,hg,?_,he.symm⟩
  intro hd
  apply hbad
  have hj : f ≫ j = j ≫ g := he.symm
  have hy : j ⁻¹' Z = Y := hz
  rw [← hy]
  exact (lift_visits j hj x Z).mpr (hd _ Z hZ)

end DML.ProjectivePlane
