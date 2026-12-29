import LineDynamicSquare

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry

theorem descend_line_polarized_over_fg {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] [IsAlgClosed K] [Algebra F K] (hF : (⊤ : IntermediateField ℚ F).FG)
    (f : source K ⟶ source K) [IsFinite f] [IsDominant f]
    (hf : f ≫ lineBase K = lineBase K)
    {d : ℕ} (hpol : (f.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d)) :
    ∃ (E : IntermediateField F K) (_ : (⊤ : IntermediateField ℚ E).FG)
      (g : source E ⟶ source E) (hg : g ≫ lineBase E = lineBase E),
      IsFinite g ∧ IsDominant g ∧
      (g.lineMap (lineBundle E)).Isomorphic (lineBundle E ^ d) ∧
      (f ≫ dropLine (Sp.map (algebraMap E K)) =
        dropLine (Sp.map (algebraMap E K)) ≫ g) ∧
      (DML.FieldDML (lineBase K) f hf ↔ DML.FieldDML (lineBase E) g hg) := by
  obtain ⟨E,hE,g,hg,he⟩ := descend_line_over_fg hF f hf
  obtain ⟨hfin,hdom,hgpol⟩ := line_polarization_descends
    (Sp.map (algebraMap E K)) f hf g hg he hpol
  exact ⟨E,hE,g,hg,hfin,hdom,hgpol,he,
    line_field_dml_change_iff (Sp.map (algebraMap E K)) f g hf hg he⟩

end DML.ProjectivePlane
