import PlaneObstruction

/-! The no-exception case of the plane theorem. No condition on the
base-field generators, the algebraic degree, or the critical curves. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Picard DML.Ramification DML.Extension

variable {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K)

theorem field_obstruction (bad : ¬ FieldDML (base K) f hf) :
    HasFiniteSet (geometricMap f hf) := by
  have := geometric K
  obtain ⟨hfin,hdom,d,hd,hp⟩ := failure_expands f hf bad
  have : AlgebraicGeometry.Surjective f := inferInstance
  let j := geomProj (base K)
  let q := geomπ (base K)
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have : AlgebraicGeometry.Surjective (geometricMap f hf) := MorphismProperty.of_isPullback
    (Extension.square (base K) f hf (geomBase K)) (inferInstance : AlgebraicGeometry.Surjective f)
  have hdim := (Extension.dimension (base K) (geomBase K) j q sq).trans (surface K)
  have hp' := pull_polarization j (Extension.square (base K) f hf (geomBase K)).w.symm hp
  obtain ⟨y,hy⟩ := plane_change_height (geomBase K) _ _ sq
  by_contra hn
  apply bad
  apply FieldDML.of_extension
  intro F _ e
  have : CharZero F := charZero_of_injective_ringHom (Sp.pre e).injective
  obtain ⟨g,hg,he,hdown⟩ := plane_change_map e f hf
  apply hdown
  apply scheme_no_finite g hg
  intro hbad
  obtain ⟨a,b,p,he'⟩ := geometric_square (base K) (base F) _ e (plane_square e) f hf g hg he
  exact hn (finite_projection q (geomπ (base F)) a b p _ (Extension.over (base K) f hf _)
    _ (Extension.over (base F) g hg _) he' hdim ((ample K).pull_affine j) hd hp' y hy hbad)

theorem no_finite_set
    (hn : ∀ S : Set (geom (base K)), S.Finite → (∀ z ∈ S, IsClosed {z}) →
      (⇑(geometricMap f hf)) ⁻¹' S = S → S = ∅) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨S,hS,hne,hcl,he⟩ := field_obstruction f hf bad
  exact hne.ne_empty (hn S hS hcl he)

theorem exceptional_cycle (bad : ¬ FieldDML (base K) f hf) :
    ∃ z : geom (base K), IsClosed {z} ∧ ∃ n : ℕ, 0 < n ∧
      (⇑(geometricMap f hf))^[n] z = z ∧
      ∀ w, (⇑(geometricMap f hf))^[n] w = z → w = z := by
  obtain ⟨hfin,hdom,_⟩ := failure_expands f hf bad
  have : AlgebraicGeometry.Surjective (geometricMap f hf) := MorphismProperty.of_isPullback
    (Extension.square (base K) f hf (geomBase K)) (inferInstance : AlgebraicGeometry.Surjective f)
  obtain ⟨S,hS,⟨z,hz⟩,hcl,he⟩ := field_obstruction f hf bad
  exact ⟨z,hcl z hz,finite_invariant_cycle (geometricMap f hf)
    (geometricMap f hf).surjective hS (fun _ => Set.ext_iff.mp he _) hz⟩

theorem no_exceptional_points (hn : exceptionalPoints (geometricMap f hf) = ∅) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨z,hz⟩ := exceptional_cycle f hf bad
  exact Set.notMem_empty z (hn ▸ (show z ∈ exceptionalPoints (geometricMap f hf) from hz))

end DML.ProjectivePlane
