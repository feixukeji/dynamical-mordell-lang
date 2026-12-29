import PlaneClosed

/-! A putative plane counterexample may be taken over the algebraic
closure of a finitely generated field, with a closed initial point and a
nonempty finite exceptional set fixed pointwise by the map. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Extension

variable {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)

theorem finite_stage_failure (bad : ¬ FieldDML (base K) f hf) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG)
      (g : space (AlgebraicClosure E) ⟶ space (AlgebraicClosure E)),
      g ≫ base (AlgebraicClosure E) = base (AlgebraicClosure E) ∧ ¬ SchemeDML g := by
  by_contra hn
  apply bad
  apply FieldDML.of_extension
  intro F _ e
  have : CharZero F := charZero_of_injective_ringHom (Sp.pre e).injective
  obtain ⟨g,hg,_,hdown⟩ := plane_change_map e f hf
  apply hdown
  by_contra hbad
  obtain ⟨E,hE,u,hu,hU,_⟩ := descend_failure g hg hbad
  have fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hE)
  obtain ⟨v,hv,_,hvd⟩ := plane_change_map (geomBase E) u hu
  exact hn ⟨E,inferInstance,inferInstance,fg,v,hv,
    fun h => hU (scheme_down (base E) u hu _ (hvd h))⟩

theorem fixed_exception_failure (bad : ¬ FieldDML (base K) f hf) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ g : space F ⟶ space F, g ≫ base F = base F ∧
        IsFinite g ∧ IsDominant g ∧
        (∃ d : ℕ, 1 < d ∧ (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d)) ∧
        (exceptionalPoints g).Nonempty ∧ (exceptionalPoints g).Finite ∧
        (∀ z ∈ exceptionalPoints g, (⇑g) ⁻¹' {z} = {z}) ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          (closure {x} ∩ exceptionalPoints g).Nonempty) ∧
        ∃ (x : space F) (Y : Set (space F)), IsClosed {x} ∧ IsClosed Y ∧
          Function.Injective (fun n : ℕ => (⇑g)^[n] x) ∧ ¬ Visits g x Y := by
  obtain ⟨E,_,_,fg,u,hu,hbad⟩ := finite_stage_failure f hf bad
  let F := AlgebraicClosure E
  obtain ⟨_,hfin,_⟩ := closed_obstruction u hu (fun h => hbad (FieldDML.to_scheme _ _ _ h))
  obtain ⟨n,hn,hfix⟩ := common_return u hfin
  let g := morphismIterate u n
  have hg : g ≫ base F = base F := iterate_over u _ hu n
  have hb : ¬ SchemeDML g := failure_power u hbad hn
  have hb' : ¬ FieldDML (base F) g hg := fun h => hb (FieldDML.to_scheme _ _ _ h)
  obtain ⟨hne,hs,_,hw,ha⟩ := closed_obstruction g hg hb'
  obtain ⟨h₁,h₂,hpol⟩ := failure_expands g hg hb'
  refine ⟨E,inferInstance,inferInstance,fg,g,hg,h₁,h₂,hpol,hne,hs,hfix,hw,ha,?_⟩
  have := IsProjective.isProper (base F)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base F)
  unfold SchemeDML at hb
  push Not at hb
  obtain ⟨x,Y,hY,hv⟩ := hb
  obtain ⟨m,hc,hm⟩ := closed_tail (surface F).le g hY hv
  exact ⟨_,Y,hc,hY,Visits.injective_of_not hm,hm⟩

end DML.ProjectivePlane
