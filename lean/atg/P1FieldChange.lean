import P1DegreeOneIso

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K L : Type} [Field K] [Field L]

def p1Projection (a : Sp L ⟶ Sp K) : source L ⟶ source K :=
  prod.lift (lineBase L ≫ a) prod.snd

@[simp] theorem p1Projection_base (a : Sp L ⟶ Sp K) :
    p1Projection a ≫ lineBase K = lineBase L ≫ a := prod.lift_fst ..
@[simp] theorem p1Projection_snd (a : Sp L ⟶ Sp K) :
    p1Projection a ≫ (prod.snd : source K ⟶ PSpace (Fin 2)) = prod.snd := prod.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
theorem p1_square (a : Sp L ⟶ Sp K) :
    IsPullback (p1Projection a) (lineBase L) (lineBase K) a := by
  refine .mk' (p1Projection_base a) ?_ ?_
  · intro T f g hf hg
    apply prod.hom_ext
    · exact hg
    · have hh := congrArg (· ≫ (prod.snd : source K ⟶ PSpace (Fin 2))) hf
      simpa only [Category.assoc,p1Projection_snd] using hh
  · intro T f g h
    let t : T ⟶ source L := prod.lift g (f ≫ prod.snd)
    have ht : t ≫ p1Projection a = f := by
      apply prod.hom_ext
      · rw [Category.assoc,p1Projection_base,← Category.assoc]
        change (t ≫ prod.fst) ≫ a = f ≫ lineBase K
        rw [show t ≫ lineBase L = g from prod.lift_fst ..]
        exact h.symm
      · simp only [Category.assoc,p1Projection_snd]
        exact prod.lift_snd ..
    exact ⟨t,ht,prod.lift_fst ..⟩

set_option backward.isDefEq.respectTransparency false in
theorem p1Projection_line (a : Sp L ⟶ Sp K) :
    (p1Projection a).lineMap (lineBundle K) = lineBundle L := by
  change (p1Projection a).lineMap (PSpace.relO1 (Sp K) (Fin 2)) = _
  rw [PSpace.lineMap_relO1,p1Projection_snd]

def p1BaseMap (a : Sp L ⟶ Sp K) (v : source K ⟶ source K) : source L ⟶ source L :=
  prod.lift (lineBase L) (p1Projection a ≫ v ≫ prod.snd)

@[simp] theorem p1BaseMap_over (a : Sp L ⟶ Sp K) (v : source K ⟶ source K) :
    p1BaseMap a v ≫ lineBase L = lineBase L := prod.lift_fst ..

set_option backward.isDefEq.respectTransparency false in
theorem p1BaseMap_comm (a : Sp L ⟶ Sp K) (v : source K ⟶ source K)
    (hv : v ≫ lineBase K = lineBase K) :
    p1BaseMap a v ≫ p1Projection a = p1Projection a ≫ v := by
  apply prod.hom_ext
  · rw [Category.assoc,p1Projection_base,← Category.assoc,p1BaseMap_over,
      Category.assoc,hv,p1Projection_base]
  · rw [Category.assoc,p1Projection_snd,Category.assoc]
    exact prod.lift_snd ..

theorem p1BaseMap_square (a : Sp L ⟶ Sp K) (v : source K ⟶ source K)
    (hv : v ≫ lineBase K = lineBase K) :
    IsPullback (p1Projection a) (p1BaseMap a v) v (p1Projection a) :=
  IsPullback.of_bot (by rw [p1BaseMap_over,hv]; exact p1_square a)
    (p1BaseMap_comm a v hv).symm (p1_square a)

end DML.ProjectivePlane
