module

public import Main
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! General type on a dense chart. The endomorphism need not extend to
the compactification or map the chosen chart to itself. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory Set Filter OAI.NumberTheory.Vojta.Geometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X U W : Scheme.{0}} {π : X ⟶ Sp K} {ρ : W ⟶ Sp K}

/-- Finitely many admissible L-points on W give finitely many possible
underlying points of X in the open chart outside the exceptional locus. -/
theorem avoid_good_chart (j : U ⟶ X) [IsOpenImmersion j]
    (p : U ⟶ W) [LocallyQuasiFinite p] [QuasiCompact p] (hp : p ≫ ρ = j ≫ π)
    (f : X ⟶ X) (hf : f ≫ π = π)
    (u : Sp L ⟶ X) (hu : u ≫ π = Sp.map (algebraMap K L)) (z : Sp L)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] (u z))) (E : Set W)
    (hfin : {a : Sp L ⟶ W | a ≫ ρ = Sp.map (algebraMap K L) ∧ Set.range a ⊆ Eᶜ}.Finite) :
    ∀ᶠ n in atTop, (⇑f)^[n] (u z) ∉ j '' (p ⁻¹' Eᶜ) := by
  let S := {a : Sp L ⟶ W | a ≫ ρ = Sp.map (algebraMap K L) ∧ Set.range a ⊆ Eᶜ}
  let F := (fun a : Sp L ⟶ W => a z) '' S
  have hF : F.Finite := hfin.image _
  have hT := ((p.finite_preimage hF).image j).preimage hi.injOn
  have hev := hT.eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at hev
  filter_upwards [hev] with n hn
  rintro ⟨v,hv,he⟩
  apply hn
  have liftOrbit (m : ℕ) : ∃ a : Sp L ⟶ X, a ≫ π = Sp.map (algebraMap K L) ∧
      a z = (⇑f)^[m] (u z) := by
    induction m with
    | zero => exact ⟨u,hu,rfl⟩
    | succ m ih =>
      obtain ⟨a,ha,haz⟩ := ih
      exact ⟨a ≫ f,by rw [Category.assoc,hf,ha],
        by rw [Scheme.Hom.comp_apply,haz,Function.iterate_succ_apply']⟩
  obtain ⟨a,ha,haz⟩ := liftOrbit n
  have sub : range a ⊆ range j := by
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z,haz,← he]
    exact mem_range_self _
  let b := IsOpenImmersion.lift j a sub
  have bj : b ≫ j = a := IsOpenImmersion.lift_fac j a sub
  have hb : b z = v := by
    apply j.injective
    rw [← Scheme.Hom.comp_apply,bj,haz,he]
  refine ⟨v,?_,he⟩
  refine ⟨b ≫ p,⟨?_,?_⟩,?_⟩
  · rw [Category.assoc,hp,← Category.assoc,bj,ha]
  · rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z,Scheme.Hom.comp_apply,hb]
    exact hv
  · exact (Scheme.Hom.comp_apply b p z).trans (congrArg p hb)

/-- In particular applies to an arbitrary open surface birational over K
to an integral projective surface of general type, given a common chart. -/
theorem open_model_dml [CharZero K] (hK : (⊤ : IntermediateField ℚ K).FG)
    [GeometricallyIntegral ρ] [IsProjective ρ] (hg : GeomLogGeneral ρ ∅)
    [LocallyOfFiniteType π] [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (j : U ⟶ X) [IsOpenImmersion j]
    (p : U ⟶ W) [IsDominant p] [LocallyQuasiFinite p] [QuasiCompact p]
    (hp : p ≫ ρ = j ≫ π) (f : X ⟶ X) (hf : f ≫ π = π) : SchemeDML f := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
  have e := (exceptional_valid ρ isClosed_empty (Set.empty_ne_univ (α := W))).props hg
  let E := exceptional ρ ∅
  let A := j '' (p ⁻¹' Eᶜ)
  have ho : IsOpen A := j.isOpenEmbedding.isOpenMap _ (e.closed.isOpen_compl.preimage p.continuous)
  have hne : A.Nonempty := by
    by_contra h
    apply e.ne_univ
    apply eq_univ_of_univ_subset
    rw [← p.denseRange.closure_range]
    apply closure_minimal _ e.closed
    rintro _ ⟨v,rfl⟩
    by_contra hn
    exact h ⟨j v,v,hn,rfl⟩
  intro x Y hY
  apply points_of_fg (π := π) (fun y => Visits f y Y) _ x
  intro L _ _ hL u hu z
  by_contra hb
  have hfin := (integralFiniteness hK ρ ∅ isClosed_empty Set.empty_ne_univ hg hL).1 rfl
  have he := avoid_good_chart j p hp f hf u hu z (Visits.injective_of_not hb) E hfin
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  apply hb
  apply Visits.of_shift N
  apply nondense_dml hdim f.continuous _ hY
  intro hall
  obtain ⟨w,hw⟩ := hne
  have hsub : hull f ((⇑f)^[N] (u z)) ⊆ Aᶜ := by
    apply hull_subset ho.isClosed_compl
    intro n
    rw [← Function.iterate_add_apply]
    exact hN _ (by omega)
  exact hsub (hall.ge (mem_univ w)) hw

end DML
