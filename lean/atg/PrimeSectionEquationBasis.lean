import SectionEquationBasis

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem prime_section_equation_basis {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B] (π : X ⟶ Sp K) (hπ : SmoothN π 2)
    (p : X ⟶ B) (hp : SmoothN p 1) (s : B ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ p = 𝟙 B) {x : X} (hx : Order.height x = 1)
    (hr : range (⇑s) = closure {x}) (y : B) :
    ∃ b : Module.Basis (Fin 1) (X.Os (s y)) ((cotangent p).stalk (s y)),
      b 0 = cotangent.dx p (s y) (primeEquation x (s y)) := by
  classical
  obtain ⟨u,hu,he⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have sq : IsPullback u s (incl x) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hk : s.ker = (incl x).ker := by
    simpa using ker_of_closed_pullback sq.flip
  have hc := cuts_cartier (prime_cartier hπ x hx)
  have hq : Ideal.span {primeEquation x (s y)} = RingHom.ker (s.mapOs y) := by
    rw [← s.stalk_ker, hk]
    exact (hc.stalk (s y)).symm
  exact section_equation_basis p hp s hs y _ hq

end DML.Ramification
