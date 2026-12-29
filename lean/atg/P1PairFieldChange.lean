import P1ProductFieldLine
import P1ProductFieldDegree
import ProductModelDynamics

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Product

def p1PairProjection {K L : Type} [Field K] [Field L] (a : Sp L ⟶ Sp K) :
    (pullback (lineBase L) (lineBase L) : Scheme) ⟶
      (pullback (lineBase K) (lineBase K) : Scheme) :=
  pairModelMap (lineBase L) (lineBase L) (lineBase K) (lineBase K) a
    (p1Projection a) (p1Projection a) (p1_square a) (p1_square a)

theorem p1Pair_square {K L : Type} [Field K] [Field L] (a : Sp L ⟶ Sp K) :
    IsPullback (p1PairProjection a) (pullback.fst (lineBase L) (lineBase L) ≫ lineBase L)
      (pullback.fst (lineBase K) (lineBase K) ≫ lineBase K) a :=
  pairModelSquare (lineBase L) (lineBase L) (lineBase K) (lineBase K) a
    (p1Projection a) (p1Projection a) (p1_square a) (p1_square a)

theorem p1Pair_comm {K L : Type} [Field K] [Field L] (a : Sp L ⟶ Sp K)
    (u v : source K ⟶ source K)
    (hu : u ≫ lineBase K = lineBase K) (hv : v ≫ lineBase K = lineBase K) :
    productMap (lineBase L) (lineBase L) (p1BaseMap a u) (p1BaseMap a v)
        (p1BaseMap_over a u) (p1BaseMap_over a v) ≫ p1PairProjection a =
      p1PairProjection a ≫ productMap (lineBase K) (lineBase K) u v hu hv :=
  pairModelMap_comm (lineBase L) (lineBase L) (lineBase K) (lineBase K) a
    (p1Projection a) (p1Projection a) (p1_square a) (p1_square a)
    (p1BaseMap a u) (p1BaseMap a v) u v (p1BaseMap_over a u) (p1BaseMap_over a v)
    hu hv (p1BaseMap_comm a u hu) (p1BaseMap_comm a v hv)

end DML.ProjectivePlane
