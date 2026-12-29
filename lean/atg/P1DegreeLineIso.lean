import P1Polarization
import P1CyclicChart
import RelativePicard
import NumericFinitePull

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

attribute [local instance] Line.integral_source

theorem p1_line_iso_of_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {L M : (source K).Line} (h : degree L = degree M) : L.Isomorphic M := by
  obtain ⟨n,hn⟩ := p1_cyclic K L
  obtain ⟨m,hm⟩ := p1_cyclic K M
  have h₁ := degree_congr (lineBase K) (Line.source_dim K) hn
  have h₂ := degree_congr (lineBase K) (Line.source_dim K) hm
  rw [DML.Numeric.curve_degree_zpow (lineBase K) (Line.source_dim K),degree_relO1_line,mul_one] at h₁ h₂
  have he : n = m := h₁.trans (h.trans h₂.symm)
  rw [he] at hn
  exact hn.symm.trans hm

end DML.ProjectivePlane
