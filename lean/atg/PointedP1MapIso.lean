import P1DegreeOneIso
import SectionP1Comparison
import PointedProjectiveLine

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem pointed_p1_map_iso {K : Type} [Field K] [CharZero K] {D : Scheme.{0}}
    (q : D ⟶ Sp K) (k : Sp K ⟶ D) (hk : k ≫ q = 𝟙 _)
    (e : D ≅ source K) (he : e.hom ≫ lineBase K = q)
    (a : D ⟶ source K) (ha : a ≫ lineBase K = q)
    {t : D.Raw} (ht : Cuts k.ker (a.lineMap (lineBundle K)) t) :
    IsIso a := by
  have hk' : (k ≫ e.hom) ≫ ProjectiveLine.π (Sp K) = 𝟙 _ := by
    change (k ≫ e.hom) ≫ lineBase K = _
    rw [Category.assoc, he, hk]
  let S := Sp K
  let sk : S.pt K := ⟨𝟙 _⟩
  let x : (PSpace.rel (Fin 2) S).pt sk := ⟨⟨k ≫ e.hom⟩, Scheme.pt.ext hk'⟩
  let y : (PSpace.rel (Fin 2) S).pt sk :=
    ⟨⟨ProjectiveLine.center S 1⟩, Scheme.pt.ext (ProjectiveLine.center_π S 1)⟩
  obtain ⟨A,hA,hi,hxy⟩ := projective_point_transitive x y
  have := hi
  let d : ProjectiveLine S ≅ ProjectiveLine S := asIso (PSpace.relMat A hA).hom
  have hd : (k ≫ e.hom) ≫ d.hom = ProjectiveLine.center S 1 :=
    congrArg (fun z : (PSpace.rel (Fin 2) S).pt sk => z.val.hom) hxy
  have hd' : d.hom ≫ lineBase K = lineBase K := (PSpace.relMat A hA).over
  let e' := e.trans d
  have he' : k ≫ e'.hom = ProjectiveLine.center (Sp K) 1 := by
    change k ≫ (e.hom ≫ d.hom) = _
    rw [← Category.assoc, hd]
  have heq : e'.hom ≫ lineBase K = q := by
    change (e.hom ≫ d.hom) ≫ lineBase K = q
    rw [Category.assoc]
    rw [hd', he]
  have hL := DML.Picard.section_p1_comparison e' k he' ht
  let v := e'.inv ≫ a
  have hv : v ≫ lineBase K = lineBase K := by
    dsimp [v]
    rw [Category.assoc, ha, ← heq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hvO : (v.lineMap (lineBundle K)).Isomorphic (lineBundle K) := by
    have hh := hL.pull e'.inv
    change (e'.inv.lineMap (a.lineMap (lineBundle K))).Isomorphic
      (e'.inv.lineMap (e'.hom.lineMap (lineBundle K))) at hh
    have heinv : e'.inv.lineMap (e'.hom.lineMap (lineBundle K)) = lineBundle K := by
      change ((e'.inv.lineMap).comp e'.hom.lineMap) _ = _
      rw [← Scheme.Hom.comp_lineMap, Iso.inv_hom_id, Scheme.Hom.id_lineMap]
      rfl
    rw [heinv] at hh
    change ((e'.inv ≫ a).lineMap (lineBundle K)).Isomorphic _
    rw [Scheme.Hom.comp_lineMap]
    exact hh
  have : IsIso v := p1_iso_of_line_iso v hv hvO
  exact IsIso.of_isIso_comp_left e'.inv a

end DML.ProjectivePlane
