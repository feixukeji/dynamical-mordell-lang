import NegativeSectionP1
import RelativeCanonicalAction

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Picard DML.ProjectivePlane

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem p1_all_lines_polarized {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) {d : ℕ} (hd : coverDegree g = d)
    (N : (source K).Line) : (g.lineMap N).Isomorphic (N^d) := by
  obtain ⟨n,hn⟩ := p1_cyclic K N
  change ((lineBundle K)^n).Isomorphic N at hn
  have hp : (g.lineMap (lineBundle K)).Isomorphic ((lineBundle K)^d) :=
    p1_polarized_of_degree g hg hd
  have hh := hn.pull g
  rw [map_zpow] at hh
  refine hh.symm.trans ((hp.zpow n).trans ?_)
  rw [← zpow_natCast, ← zpow_mul, mul_comm (d:ℤ) n, zpow_mul, zpow_natCast]
  exact hn.pow d

end DML.Ramification
