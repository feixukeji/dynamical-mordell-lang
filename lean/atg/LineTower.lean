module

public import PlaneTower
public import LinearPencil

/-! Fixed projective-line coordinates at every stage of a field tower. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence.Spread

variable {I : Type} [Preorder I]

abbrev lineTower (S : Tower I) : Tower I where
  obj i := S.obj i ⨯ PSpace (Fin 2)
  map h := prod.map (S.map h) (𝟙 (PSpace (Fin 2)))
  map_refl i := by rw [S.map_refl, prod.map_id_id]
  map_comp h k := by rw [prod.map_map, S.map_comp, Category.id_comp]

abbrev lineForget (S : Tower I) (i : I) : (lineTower S).obj i ⟶ S.obj i := prod.fst

theorem lineSquare {S T : Scheme.{0}} (e : S ⟶ T) :
    IsPullback (prod.map e (𝟙 (PSpace (Fin 2)))) prod.fst prod.fst e := by
  apply IsPullback.of_right _ (prod.map_fst ..)
    (IsPullback.of_hasBinaryProduct' T (PSpace (Fin 2))).flip
  rw [prod.map_snd, Category.comp_id, terminal.comp_from]
  exact (IsPullback.of_hasBinaryProduct' S (PSpace (Fin 2))).flip

theorem lineCartesian (S : Tower I) : (lineTower S).Cartesian S (lineForget S) :=
  fun _ _ h => lineSquare (S.map h)

theorem line_descends [OrderTop I] [Stages I] (S : Tower I) [S.Good]
    [IsLocallyNoetherian (S.obj ⊤)]
    (f : (lineTower S).obj ⊤ ⟶ (lineTower S).obj ⊤)
    (hf : f ≫ lineForget S ⊤ = lineForget S ⊤) :
    ∀ᶠ i in stages I, ∃ g : (lineTower S).obj i ⟶ (lineTower S).obj i,
      g ≫ lineForget S i = lineForget S i ∧
      (lineTower S).map le_top ≫ g = f ≫ (lineTower S).map le_top := by
  have hc := lineCartesian S
  have hfp (i : I) : IsFP (lineForget S i) := by
    have : Smooth (lineForget S i) := inferInstanceAs
      (Smooth (prod.fst : S.obj i ⨯ PSpace (Fin 2) ⟶ S.obj i))
    have : IsProper (lineForget S i) := inferInstanceAs
      (IsProper (prod.fst : S.obj i ⨯ PSpace (Fin 2) ⟶ S.obj i))
    exact ⟨⟩
  have := hc.good hfp
  exact hc.descends (fun i => (hfp i).toLocallyOfFinitePresentation) hc.natural f hf

theorem descend_line {K : Type} [Field K] [CharZero K]
    (f : source K ⟶ source K) (hf : f ≫ lineBase K = lineBase K) :
    ∃ (E : IntermediateField ℚ K) (_ : E.FG) (g : source E ⟶ source E),
      g ≫ lineBase E = lineBase E ∧
      f ≫ prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 2))) =
        prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 2))) ≫ g := by
  classical
  let S := (RingTower.alg ℚ K).spec
  let f' : (lineTower S).obj ⊤ ⟶ (lineTower S).obj ⊤ := f
  have hf' : f' ≫ lineForget S ⊤ = lineForget S ⊤ := hf
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp K))
  obtain ⟨i,hi,g,hg,he⟩ := (line_descends S f' hf').exists_stage
  lift i to Finset K using hi
  let E := IntermediateField.adjoin ℚ (i : Set K)
  exact ⟨E, IntermediateField.fg_adjoin_of_finite i.finite_toSet, g, hg, he.symm⟩

end DML.ProjectivePlane
