import EtaleP1ProductField
import ProductModelDynamics

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.ProjectivePlane

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem equal_etale_p1_product_field_dml_of_model {K F : Type}
    [Field K] [Field F] [CharZero F] (fg : (⊤ : IntermediateField ℚ F).FG)
    {X Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (π : X ⟶ Sp K) (q : Z ⟶ Sp F) [IsProjective q] [Smooth q] [GeometricallyIntegral q]
    (w : SmoothN q 1) (a : Sp K ⟶ Sp F) (j : X ⟶ Z) (sq : IsPullback j π q a)
    (u : X ⟶ X) (v : source K ⟶ source K) (U : Z ⟶ Z) [IsFinite U] [IsDominant U] [Etale U]
    (V : source F ⟶ source F) [IsFinite V] [IsDominant V]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K)
    (hU : U ≫ q = q) (hV : V ≫ lineBase F = lineBase F)
    (huj : u ≫ j = j ≫ U) (hvk : v ≫ p1Projection a = p1Projection a ≫ V)
    (hdeg : coverDegree U = coverDegree V) :
    DML.FieldDML (pullback.fst π (lineBase K) ≫ π) (productMap π (lineBase K) u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc, ← Category.assoc (rightMap π (lineBase K) v hv), right_fst,
          ← Category.assoc, left_fst, Category.assoc, hu]) := by
  have pb := pairModelSquare π (lineBase K) q (lineBase F) a j (p1Projection a) sq (p1_square a)
  have hJ := pairModelMap_comm π (lineBase K) q (lineBase F) a j (p1Projection a) sq (p1_square a)
    u v U V hu hv hU hV huj hvk
  exact DML.FieldDML.ascend pb _ hJ (equal_etale_p1_product_field_dml_fg fg q w U V hU hV hdeg)

end DML.Product
