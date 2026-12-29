import EffectivePrimePresentation
import FlatCut
import Mathlib.RingTheory.Nilpotent.Lemmas

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

set_option backward.isDefEq.respectTransparency false in
theorem reduced_cut_associated {K : Type} [Field K] {X C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsReduced C]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (i : C ⟶ X) [IsClosedImmersion i]
    {L : X.Line} {s : X.Raw} (hs : Cut i L s) {x : X}
    (hx : Order.height x = 1) (hn : ¬ IsUnit (s x)) :
    Associated (s x) (primeEquation x x) := by
  have hw := rank_two π dim
  have := dvr_prime hw x hx
  have hxrange : x ∈ range (⇑i) := by
    rw [← i.mem_support_ker]
    exact of_not_not (fun h => hn (hs.toCuts.isUnit_iff.mpr h))
  obtain ⟨y,rfl⟩ := hxrange
  have hrad : (Ideal.span {s (i y)}).IsRadical := by
    rw [← hs.toCuts.stalk, i.stalk_ker]
    exact (RingHom.ker_isRadical_iff_reduced_of_surjective (i.stalkMap_surjective y)).mpr inferInstance
  obtain ⟨n,hn'⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (hs.regular (i y)).ne_zero (prime_parameter π dim hx)
  have hmem : (primeEquation (i y) (i y))^n ∈ Ideal.span {s (i y)} :=
    Ideal.mem_span_singleton.mpr hn'.dvd
  have hmem' : primeEquation (i y) (i y) ∈ Ideal.span {s (i y)} := hrad ⟨n,hmem⟩
  exact associated_of_dvd_dvd (Ideal.mem_span_singleton.mp hmem')
    (prime_equation_dvd hw hx _ hn)

end DML.Ramification
