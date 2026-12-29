import PlaneReduction

/-! Pass to a common iterate while retaining a bad orbit over a finitely generated field. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension

theorem baseMap_iterate {K F : Type} [Field K] [Field F] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) (e : Sp F ⟶ Sp K) (n : ℕ) :
    baseMap π (morphismIterate f n) (iterate_over f π hf n) e =
      morphismIterate (baseMap π f hf e) n := by
  apply pullback.hom_ext
  · rw [show baseMap π (morphismIterate f n) (iterate_over f π hf n) e ≫
        pullback.fst π e = pullback.fst π e ≫ morphismIterate f n from
        (square π (morphismIterate f n) (iterate_over f π hf n) e).w.symm]
    exact (iterate_compatible (pullback.fst π e) (square π f hf e).w.symm n).symm
  · rw [DML.Extension.over, iterate_over _ _ (DML.Extension.over π f hf e)]

theorem fixed_ground_failure {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (bad : ¬ FieldDML (base K) f hf) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG)
      (g : space E ⟶ space E) (hg : g ≫ base E = base E), ¬ SchemeDML g ∧
      ∀ z ∈ exceptionalPoints (geometricMap g hg), (⇑(geometricMap g hg)) ⁻¹' {z} = {z} := by
  classical
  by_contra hn
  apply bad
  apply FieldDML.of_extension
  intro F _ e
  have : CharZero F := charZero_of_injective_ringHom (Sp.pre e).injective
  obtain ⟨v,hv,_,hdown⟩ := plane_change_map e f hf
  apply hdown
  by_contra hbad
  obtain ⟨E,hE,u,hu,hU,_⟩ := descend_failure v hv hbad
  have fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hE)
  have hb : ¬ FieldDML (base E) u hu := fun h => hU (FieldDML.to_scheme _ _ _ h)
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands u hu hb
  have := geometric E
  obtain ⟨_,hfin,_,_⟩ := exceptional_obstruction (base E) (surface E) u hu
    (ample E) hd hp (geometric_rank E) fg
    (fun h => hU (scheme_down (base E) u hu _ h))
  obtain ⟨n,hn',hfix⟩ := common_return (geometricMap u hu) hfin
  let g := morphismIterate u n
  have hg : g ≫ base E = base E := iterate_over u _ hu n
  have hg' : geometricMap g hg = morphismIterate (geometricMap u hu) n :=
    baseMap_iterate (base E) u hu _ n
  exact hn ⟨E,inferInstance,inferInstance,fg,g,hg,failure_power u hU hn',
    by rw [hg']; exact hfix⟩

end DML.ProjectivePlane
