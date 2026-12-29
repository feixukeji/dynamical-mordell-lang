import IntersectionSectionFormula
import FlatProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (j : Y ⟶ X) [IsClosedImmersion j] (i : Z ⟶ Y) [IsClosedImmersion i]
    {L M : X.Line} {s : X.Raw} {t : Y.Raw} (hj : Cut j L s) (hi : Cut i (j.lineMap M) t)
    [IsFinite (i ≫ j ≫ π)]

include hj hi

theorem complete_intersection_length (z : Sp K) :
    intersection π dim L M = ((i ≫ j ≫ π).finrank z : ℤ) := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have := IsProjective.isProper π
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  let h := intersection_section_formula π ha dim L M 1
  have haj := ha.pull_immersion j
  obtain ⟨n,hn,h₀,h₁,h₂⟩ := (h.and ((hj.eventually ha L).and
    ((hj.eventually ha (L*M)).and (hi.eventually haj (j.lineMap L * j.lineMap M))))).exists
  have he : A^n * (L*M) / L = A^n * M := by
    rw [mul_div_assoc,mul_comm L M,mul_div_cancel_right]
  rw [he,← mul_assoc,map_mul,map_mul,map_zpow] at h₁
  rw [mul_div_cancel_right,map_mul,map_zpow] at h₀
  rw [← mul_assoc,mul_div_cancel_right] at h₂
  rw [finite_hd (i ≫ j ≫ π) z] at h₂
  simp only [sectionDifference,mul_one] at hn
  linarith

end DML.Ramification
