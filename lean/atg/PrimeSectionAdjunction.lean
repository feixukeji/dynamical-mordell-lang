import RelativeSectionGluing

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem prime_section_adjunction {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) (hπ : SmoothN π 2)
    (p : X ⟶ B) (hp : SmoothN p 1) (s : B ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ p = 𝟙 B) {x : X} (hx : Order.height x = 1)
    (hr : range (⇑s) = closure {x}) :
    (s.lineMap (canonical p * primeLine x)).Isomorphic 1 := by
  classical
  obtain ⟨u,hu,he⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have sq : IsPullback u s (incl x) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hk : s.ker = (incl x).ker := by
    simpa using ker_of_closed_pullback sq.flip
  have hc := cuts_cartier (prime_cartier hπ x hx)
  apply section_line_trivial_of_derivatives p hp s hc.reg
  · intro y
    apply RingHom.mem_ker.mp
    rw [← s.stalk_ker, hk]
    rw [hc.stalk]
    exact Ideal.subset_span (mem_singleton _)
  · intro y
    exact prime_section_equation_basis π hπ p hp s hs hx hr y

end DML.Ramification
