import ProductModelSquare
import GeomSourceIso
import UnequalDegreeProductTower

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem product_geometric_integral {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective ρ]
    [GeometricallyIntegral π] [GeometricallyIntegral ρ] :
    GeometricallyIntegral (pullback.fst π ρ ≫ π) := by
  constructor
  intro L _ a Z j q sq
  let π' := pullback.snd π a
  let ρ' := pullback.snd ρ a
  have : GeometricallyIntegral π' := inferInstanceAs (GeometricallyIntegral (pullback.snd π a))
  have : GeometricallyIntegral ρ' := inferInstanceAs (GeometricallyIntegral (pullback.snd ρ a))
  have : AlgebraicGeometry.IsIntegral (pullback π a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton π'
  have : AlgebraicGeometry.IsIntegral (pullback ρ a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton ρ'
  have : IsProjective ρ' := IsProjective.of_isPullback (.of_hasPullback ρ a) inferInstance
  have := IsProjective.isProper ρ'
  have := LocallyOfFiniteType.isLocallyNoetherian ρ'
  have : AlgebraicGeometry.IsIntegral (pullback π' ρ' : Scheme) := inferInstance
  let s := degreeProductChange_pullback a π ρ
  let e := s.isoPullback ≪≫ sq.isoPullback.symm
  have : Nonempty Z := ⟨e.hom (genericPoint _)⟩
  exact isIntegral_of_isOpenImmersion e.inv

end DML.Product
