import SectionBaseChangeSquare
import CurveDegreeFieldChange
import SectionAdjunctionIntersection
import ThreeSectionsMap

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
theorem section_prime_ker {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (s : B ⟶ X) [IsClosedImmersion s] {x : X}
    (hr : range (⇑s) = closure {x}) : s.ker = (incl x).ker := by
  obtain ⟨u,_,hu⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have sq : IsPullback u s (incl x) (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by simpa using hu⟩
  simpa using ker_of_closed_pullback sq.flip

set_option backward.isDefEq.respectTransparency false in
theorem section_self_field_change {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {X Y B D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (τ : Y ⟶ Sp L) [IsProjective τ] [Smooth τ] (dim' : topologicalKrullDim Y = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (δ : D ⟶ Sp L) [IsProjective δ] (w' : SmoothN δ 1)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ π = ρ)
    (t : D ⟶ Y) [IsClosedImmersion t] (ht : t ≫ τ = δ)
    (a : Sp L ⟶ Sp K) (k : D ⟶ B) (j : Y ⟶ X) [Flat j]
    (sq : IsPullback k δ ρ a) (st : IsPullback t k j s) :
    weight (primeLine (t (genericPoint D))) (t (genericPoint D)) =
      weight (primeLine (s (genericPoint B))) (s (genericPoint B)) := by
  let x := s (genericPoint B)
  let y := t (genericPoint D)
  obtain ⟨hx,hrx⟩ := section_prime_data ρ w s
  obtain ⟨hy,hry⟩ := section_prime_data δ w' t
  have hsK := section_prime_ker s hrx
  have htK := section_prime_ker t hry
  have hcut : Cut s (primeLine x) (primeEquation x) := by
    have hh := prime_curve_cut π dim x hx
    refine ⟨?_,hh.regular⟩
    rw [hsK]
    exact hh.toCuts
  have hcut' := flat_cut_pullback j s t k st hcut
  have hiso : (j.lineMap (primeLine x)).Isomorphic (primeLine y) := by
    have hc : Cuts (incl y).ker (j.lineMap (primeLine x)) (j.rawMap (primeEquation x)) := by
      rw [← htK]
      exact hcut'.toCuts
    exact hc.isomorphic (cuts_cartier (prime_cartier (rank_two τ dim') y hy))
      (prime_cartier (rank_two τ dim') y hy)
  have hw := section_weight_restrict π ρ (dim_curve w) s hs hx hrx (primeLine x)
  have hw' := section_weight_restrict τ δ (dim_curve w') t ht hy hry (primeLine y)
  have hcomm := st.w
  change t ≫ j = k ≫ s at hcomm
  rw [hw,hw',← degree_congr δ (dim_curve w') (hiso.pull t)]
  have hh : t.lineMap (j.lineMap (primeLine x)) = k.lineMap (s.lineMap (primeLine x)) := by
    change (t.lineMap.comp j.lineMap) _ = _
    rw [← Scheme.Hom.comp_lineMap,hcomm,Scheme.Hom.comp_lineMap]
    rfl
  rw [hh,degree_field_change ρ (dim_curve w) δ (dim_curve w') a k sq]

end DML.Ramification
