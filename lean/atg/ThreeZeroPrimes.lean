import ZeroCanonicalCover

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem infinite_has_three {α : Type} {S : Set α} (h : S.Infinite) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a,ha⟩ := h.nonempty
  obtain ⟨b,hb,hba⟩ := h.exists_notMem_finset ({a} : Finset α)
  obtain ⟨c,hc,hc'⟩ := h.exists_notMem_finset ({a,b} : Finset α)
  have hba' : b ≠ a := by simpa using hba
  have hcc : c ≠ a ∧ c ≠ b := by simpa using hc'
  exact ⟨a,ha,b,hb,c,hc,hba'.symm,hcc.1.symm,hcc.2.symm⟩

end DML.Ramification
