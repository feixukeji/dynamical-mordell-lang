import P1GeometricIntegral
import ProductModelSquare
import CurveDegreeBaseMap
import ProductCoverDegree

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Product

variable {K L : Type} [Field K] [Field L] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (a : Sp L ⟶ Sp K)

def p1ProductProjection :
    (pullback (pullback.snd π a) (lineBase L) : Scheme) ⟶
      (pullback π (lineBase K) : Scheme) :=
  pairModelMap (pullback.snd π a) (lineBase L) π (lineBase K) a
    (pullback.fst π a) (p1Projection a) (.of_hasPullback ..) (p1_square a)

@[simp] theorem p1ProductProjection_fst :
    p1ProductProjection π a ≫ pullback.fst π (lineBase K) =
      pullback.fst (pullback.snd π a) (lineBase L) ≫ pullback.fst π a :=
  pairModelMap_fst ..
@[simp] theorem p1ProductProjection_snd :
    p1ProductProjection π a ≫ pullback.snd π (lineBase K) =
      pullback.snd (pullback.snd π a) (lineBase L) ≫ p1Projection a :=
  pairModelMap_snd ..

theorem p1_product_base_change :
    IsPullback (p1ProductProjection π a)
      (pullback.fst (pullback.snd π a) (lineBase L) ≫ pullback.snd π a)
      (pullback.fst π (lineBase K) ≫ π) a :=
  pairModelSquare (pullback.snd π a) (lineBase L) π (lineBase K) a
    (pullback.fst π a) (p1Projection a) (.of_hasPullback ..) (p1_square a)

variable (u : X ⟶ X) (v : source K ⟶ source K)
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem p1_product_base_change_comm :
    productMap (pullback.snd π a) (lineBase L)
        (DML.Extension.baseMap π u hu a) (p1BaseMap a v)
        (DML.Extension.over ..) (p1BaseMap_over a v) ≫ p1ProductProjection π a =
      p1ProductProjection π a ≫ productMap π (lineBase K) u v hu hv := by
  let U := DML.Extension.baseMap π u hu a
  let V := p1BaseMap a v
  let m := p1ProductProjection π a
  let F := productMap π (lineBase K) u v hu hv
  let G := productMap (pullback.snd π a) (lineBase L) U V
    (DML.Extension.over ..) (p1BaseMap_over a v)
  have f₁ : F ≫ pullback.fst π (lineBase K) = pullback.fst π (lineBase K) ≫ u := by
    dsimp [F,productMap]; rw [Category.assoc,right_fst,left_fst]
  have f₂ : F ≫ pullback.snd π (lineBase K) = pullback.snd π (lineBase K) ≫ v := by
    dsimp [F,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have g₁ : G ≫ pullback.fst (pullback.snd π a) (lineBase L) =
      pullback.fst (pullback.snd π a) (lineBase L) ≫ U := by
    dsimp [G,productMap]; rw [Category.assoc,right_fst,left_fst]
  have g₂ : G ≫ pullback.snd (pullback.snd π a) (lineBase L) =
      pullback.snd (pullback.snd π a) (lineBase L) ≫ V := by
    dsimp [G,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have m₁ : m ≫ pullback.fst π (lineBase K) =
      pullback.fst (pullback.snd π a) (lineBase L) ≫ pullback.fst π a :=
    p1ProductProjection_fst ..
  have m₂ : m ≫ pullback.snd π (lineBase K) =
      pullback.snd (pullback.snd π a) (lineBase L) ≫ p1Projection a :=
    p1ProductProjection_snd ..
  have hU : U ≫ pullback.fst π a = pullback.fst π a ≫ u :=
    (DML.Extension.square π u hu a).w.symm
  have hV : V ≫ p1Projection a = p1Projection a ≫ v := p1BaseMap_comm a v hv
  change G ≫ m = m ≫ F
  apply pullback.hom_ext
  · calc
      (G ≫ m) ≫ pullback.fst π (lineBase K) =
          (G ≫ pullback.fst (pullback.snd π a) (lineBase L)) ≫ pullback.fst π a := by
            rw [Category.assoc,m₁,← Category.assoc]
      _ = (pullback.fst (pullback.snd π a) (lineBase L) ≫ pullback.fst π a) ≫ u := by
        rw [g₁,Category.assoc,hU,← Category.assoc]
      _ = (m ≫ F) ≫ pullback.fst π (lineBase K) := by
        rw [← m₁,Category.assoc,← f₁,← Category.assoc]
  · calc
      (G ≫ m) ≫ pullback.snd π (lineBase K) =
          (G ≫ pullback.snd (pullback.snd π a) (lineBase L)) ≫ p1Projection a := by
            rw [Category.assoc,m₂,← Category.assoc]
      _ = (pullback.snd (pullback.snd π a) (lineBase L) ≫ p1Projection a) ≫ v := by
        rw [g₂,Category.assoc,hV,← Category.assoc]
      _ = (m ≫ F) ≫ pullback.snd π (lineBase K) := by
        rw [← m₂,Category.assoc,← f₂,← Category.assoc]

end DML.ProjectivePlane
