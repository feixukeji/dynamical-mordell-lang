import FibreNumericalClass
import GenericSectionGenerator
import P1Polarization
import P1CyclicChart

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) {y : B} (hy : IsClosed {y})

include π w hy

omit [AlgebraicGeometry.IsIntegral X] in
theorem pulled_degree_multiple (N : B.Line) {z : X} (hz : Order.height z = 1) :
    weight (p.lineMap N) z =
      degree N * weight (p.lineMap (cartierLine (incl y).ker)) z := by
  have hd := closed_point_degree ρ w (dim_curve w) y hy
  let Q := cartierLine (incl y).ker
  have he : degree N = degree (Q^(degree N)) := by
    rw [DML.Numeric.curve_degree_zpow ρ (dim_curve w),hd,mul_one]
  have h := pull_curve_degree_numeric π ρ w p he hz
  rw [map_zpow,weight_zpow_prime π hz] at h
  exact h

omit [AlgebraicGeometry.IsIntegral X] in
theorem relative_numerical_span {S L : X.Line} (m : ℤ) (N : B.Line)
    (hL : (S^m * p.lineMap N).Isomorphic L)
    {z : X} (hz : Order.height z = 1) :
    weight L z = m * weight S z +
      degree N * weight (p.lineMap (cartierLine (incl y).ker)) z := by
  rw [← weight_congr_prime π hz hL, weight_mul_prime π hz,
    weight_zpow_prime π hz,pulled_degree_multiple π ρ w p hy N hz]

end DML.Ramification

namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

attribute [local instance] Line.integral_source

theorem p1_relative_polarization {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} (p : X ⟶ source K) (f : X ⟶ X) (g : source K ⟶ source K)
    [IsFinite g] [IsDominant g] (hc : f ≫ p = p ≫ g) (hg : g ≫ lineBase K = lineBase K)
    {a : ℕ} (ha : coverDegree g = a) {S L : X.Line}
    (hS : (f.lineMap S).Isomorphic (S^a)) (m : ℤ) (N : (source K).Line)
    (hL : (S^m * p.lineMap N).Isomorphic L) :
    (f.lineMap L).Isomorphic (L^a) := by
  obtain ⟨n,hn⟩ := p1_cyclic K N
  have hgN : (g.lineMap N).Isomorphic (N^a) := by
    have hh := hn.pull g
    rw [map_zpow] at hh
    have hp := p1_polarized_of_degree g hg ha
    refine hh.symm.trans ((hp.zpow n).trans ?_)
    rw [← zpow_natCast,← zpow_mul, mul_comm (a:ℤ) n,zpow_mul,zpow_natCast]
    exact hn.pow a
  have hP : f.lineMap (p.lineMap N) = p.lineMap (g.lineMap N) := by
    change ((f.lineMap).comp p.lineMap) N = (p.lineMap.comp g.lineMap) N
    rw [← Scheme.Hom.comp_lineMap,← Scheme.Hom.comp_lineMap,hc]
  have h' := hL.pull f
  rw [map_mul,map_zpow,hP] at h'
  have h'' := (hS.zpow m).mul (hgN.pull p)
  rw [map_pow,← zpow_natCast S a,← zpow_mul,mul_comm (a:ℤ) m,
    zpow_mul,zpow_natCast,← mul_pow] at h''
  exact h'.symm.trans (h''.trans (hL.pow a))

end DML.ProjectivePlane
