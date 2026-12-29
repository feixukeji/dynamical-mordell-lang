import PlaneChange
import UnitWeight
import InvariantProjection
import ExceptionalObstruction

/-! A bad orbit on the projective plane forces geometric exceptional
points. The ground field may have arbitrary transcendence degree. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Picard DML.Ramification DML.Extension

variable {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K)

abbrev geometricMap := baseMap (base K) f hf (geomBase K)

theorem failure_expands (bad : ¬ FieldDML (base K) f hf) :
    IsFinite f ∧ IsDominant f ∧ ∃ d : ℕ, 1 < d ∧
      (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d) := by
  have := integral K
  have := geometric K
  have : IsDominant f := of_not_not fun h =>
    bad (nondominant_field_dml (base K) (surface K).le f hf h)
  have := projective_finite (base K) (surface K).le f hf
  obtain ⟨d,hpos,h⟩ := positive_degree f hf
  refine ⟨inferInstance,inferInstance,d,?_,h _⟩
  by_contra! hle
  have he : d = 1 := by omega
  have hh := h (hyperplane K)
  rw [he,pow_one] at hh
  have := unit_weight_iso (base K) (surface K) f hf (ample K) hh
  exact bad (projective_branch_dml (base K) (surface K) f hf
    (fun x hx => (hx.2 (f.etaleAt x)).elim))

theorem generated_obstruction (fg : (⊤ : IntermediateField ℚ K).FG) (bad : ¬ SchemeDML f) :
    HasFiniteSet (geometricMap f hf) := by
  have := geometric K
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands f hf (fun h => bad (FieldDML.to_scheme _ _ _ h))
  obtain ⟨hne,hfin,he,_⟩ := exceptional_obstruction (base K) (surface K) f hf (ample K) hd hp
    (geometric_rank K) fg (fun h => bad (scheme_down (base K) f hf _ h))
  exact ⟨_,hfin,hne,fun _ hz => hz.1,he⟩

theorem scheme_obstruction (bad : ¬ SchemeDML f) : HasFiniteSet (geometricMap f hf) := by
  obtain ⟨E,hE,g,hg,hbad,he⟩ := descend_failure f hf bad
  have fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hE)
  let e := Sp.map (algebraMap E K)
  exact geometric_finite_ascent (base E) (base K) _ e (plane_square e) g hg f hf he
    (generated_obstruction g hg fg hbad)

theorem scheme_no_finite (hn : ¬ HasFiniteSet (geometricMap f hf)) : SchemeDML f :=
  of_not_not fun h => hn (scheme_obstruction f hf h)

end DML.ProjectivePlane
