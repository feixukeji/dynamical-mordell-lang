import LineTowerFinitelyGenerated
import P1SquareMap
import P1CyclicChart

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

attribute [local instance] Line.integral_source

abbrev dropLine {E K : Type} [Field E] [Field K] (a : Sp K ⟶ Sp E) :
    source K ⟶ source E := prod.map a (𝟙 (PSpace (Fin 2)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem line_polarization_descends {E K : Type} [Field E] [Field K] [CharZero K]
    [IsAlgClosed K] (a : Sp K ⟶ Sp E)
    (f : source K ⟶ source K) [IsFinite f] [IsDominant f]
    (_hf : f ≫ lineBase K = lineBase K)
    (g : source E ⟶ source E) (hg : g ≫ lineBase E = lineBase E)
    (he : f ≫ dropLine a = dropLine a ≫ g)
    {d : ℕ} (hpol : (f.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d)) :
    IsFinite g ∧ IsDominant g ∧
      (g.lineMap (lineBundle E)).Isomorphic (lineBundle E ^ d) := by
  classical
  let j := dropLine a
  have hsq : IsPullback j (lineBase K) (lineBase E) a := lineSquare a
  have : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : AlgebraicGeometry.Surjective j :=
    MorphismProperty.of_isPullback hsq.flip inferInstance
  have : IsDominant j := ⟨j.surjective.denseRange⟩
  have : IsDominant (j ≫ g) := by rw [← he]; infer_instance
  have : IsDominant g := IsDominant.of_comp j g
  have : IsProjective (lineBase E) := inferInstance
  have : IsProper (g ≫ lineBase E) := by rw [hg]; exact IsProjective.isProper _
  have : IsProper g := IsProper.of_comp g (lineBase E)
  have hsur : Function.Surjective g := range_eq_univ.mp
    (g.isClosedMap.isClosed_range.closure_eq.symm.trans g.denseRange.closure_range)
  have nc : ∃ x y : source E, g x ≠ g y := by
    obtain ⟨x,hx⟩ := hsur (ProjectiveLine.center (Sp E) 0 (IsLocalRing.closedPoint E))
    obtain ⟨y,hy⟩ := hsur (ProjectiveLine.center (Sp E) 1 (IsLocalRing.closedPoint E))
    exact ⟨x,y,fun h => squareP1_centers_ne E (hx.symm.trans (h.trans hy))⟩
  have : SmoothOfRelativeDimension 1 (lineBase E) :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
      ⟨(Line.source_smooth E).smooth, (Line.source_smooth E).rdim⟩
  have : IsFinite g := Lang.curve_finMap (lineBase E) g nc
  have hj₂ : j ≫ (prod.snd : source E ⟶ PSpace (Fin 2)) = prod.snd := by
    dsimp [j,dropLine]
    rw [prod.map_snd, Category.comp_id]
  have hjO : j.lineMap (lineBundle E) = lineBundle K := by
    change j.lineMap (PSpace.relO1 (Sp E) (Fin 2)) = _
    rw [PSpace.lineMap_relO1, hj₂]
  have heO : j.lineMap (g.lineMap (lineBundle E)) = f.lineMap (lineBundle K) := by
    change (j.lineMap.comp g.lineMap) _ = _
    rw [← Scheme.Hom.comp_lineMap, ← he, Scheme.Hom.comp_lineMap,
      MonoidHom.comp_apply, hjO]
  obtain ⟨n,hn⟩ := p1_cyclic E (g.lineMap (lineBundle E))
  change (lineBundle E ^ n).Isomorphic (g.lineMap (lineBundle E)) at hn
  have hnK := hn.pull j
  rw [map_zpow, hjO, heO] at hnK
  have hdeg : degree (lineBundle K) = 1 := degree_relO1_line K
  have hfdeg : degree (f.lineMap (lineBundle K)) = (d : ℤ) := by
    rw [degree_congr (lineBase K) (Line.source_dim K) hpol,
      DML.Numeric.power_degree (lineBase K) (Line.source_dim K), hdeg, mul_one]
  have hn' : n = (d : ℤ) := by
    have hh := degree_congr (lineBase K) (Line.source_dim K) hnK
    rw [DML.Numeric.curve_degree_zpow (lineBase K) (Line.source_dim K), hdeg,
      mul_one, hfdeg] at hh
    exact hh
  rw [hn', zpow_natCast] at hn
  exact ⟨inferInstance,inferInstance,hn.symm⟩

end DML.ProjectivePlane
