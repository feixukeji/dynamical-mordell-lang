import WittBackward

/-! A direct DML theorem on normal quasi-projective surfaces with
non-dense forward critical values. The condition is imposed on the
original map, with no hypotheses on a reduction model. -/
noncomputable section
namespace DML
open OAI.NumberTheory.Vojta.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Function Filter

variable {X : Scheme.{0}}

/-- Positive forward images of the nonsmooth locus lie in a proper
closed subset. On a smooth surface and for a generically finite map,
these are the forward images of the critical locus. -/
def Confined (X : Scheme.{0}) (f : X ⟶ X) : Prop :=
  ∃ T : Set X, IsClosed T ∧ T ≠ univ ∧ MapsTo f T T ∧ ∀ x, f x ∉ T → f.SmoothAt x

theorem Confined.iterate {f : X ⟶ X} (h : Confined X f) (k : ℕ) :
    Confined X (morphismIterate f k) := by
  obtain ⟨T,ht,hn,hf,hs⟩ := h
  refine ⟨T,ht,hn,fun x hx => ?_,fun x hx => ?_⟩
  · rw [iterate_apply]
    exact hf.iterate k hx
  · apply Stalk.smooth_iterate
    intro i hi
    apply hs
    intro hmem
    apply hx
    rw [iterate_apply,← Nat.sub_add_cancel hi,iterate_add_apply,iterate_succ_apply']
    exact hf.iterate _ hmem

theorem ArithmeticCandidate.not_confined (t : ArithmeticCandidate) :
    ¬ Confined t.r.c.X t.r.c.f := by
  rintro ⟨T,ht,hn,hf,hs⟩
  obtain ⟨x,hx,ho⟩ := t.critical_outside ht hn hf
  exact hx (hs x ho)

/-- The forward images are dense already for one critical scheme point.
It can be the generic point of a curve and need not be rational. -/
theorem dense_critical_value [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (f : X ⟶ X) (hc : ¬ Confined X f) :
    ∃ x : X, ¬ f.SmoothAt x ∧ hull f (f x) = univ := by
  classical
  have hs : IsOpen {z | f.SmoothAt z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => Scheme.Hom.SmoothAt.eventually hz
  obtain ⟨C,hfin,hcl,hi,he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hs.isClosed_compl
  let g (c : C) := (hi c c.property).genericPoint
  have hg (c : C) : IsGenericPoint (g c) c.val :=
    (hi c c.property).isGenericPoint_genericPoint (hcl _ c.property)
  let H (c : C) := hull f (f (g c))
  let _ := hfin.to_subtype
  have hH : IsClosed (⋃ c, H c) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hh : (⋃ c, H c) = univ := by
    by_contra hn
    apply hc
    refine ⟨_,hH,hn,?_,?_⟩
    · intro x hx
      obtain ⟨c,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨c,hull_maps f.continuous _ hx⟩
    · intro x hx
      by_contra hb
      have hmem : x ∈ ⋃₀ C := he ▸ (show x ∈ {z | f.SmoothAt z}ᶜ from hb)
      obtain ⟨U,hu,hxU⟩ := hmem
      let c : C := ⟨U,hu⟩
      apply hx
      apply mem_iUnion.mpr
      exact ⟨c,(((hg c).specializes hxU).map f.continuous).mem_closed
        isClosed_closure (in_hull f (f (g c)) 0)⟩
  obtain ⟨c,hc'⟩ := mem_iUnion.mp (hh.ge (mem_univ (genericPoint X)))
  refine ⟨g c,?_,eq_univ_of_univ_subset fun x _ => ?_⟩
  · show g c ∈ {z | f.SmoothAt z}ᶜ
    rw [he]
    exact ⟨_,c.property,(hg c).mem⟩
  · exact ((genericPoint_spec X).specializes (mem_univ x)).mem_closed isClosed_closure hc'

theorem ArithmeticCandidate.dense_critical (t : ArithmeticCandidate) :
    ∃ x : t.r.c.X, ¬ t.r.c.f.SmoothAt x ∧ hull t.r.c.f (t.r.c.f x) = univ := by
  have := qp_noetherian t.r.c.π
  exact dense_critical_value _ t.not_confined

variable {K : Type} [Field K] [CharZero K]

/-- DML for all rational initial points and every closed target.
Dominance, density, a model, good reduction and local equations are
not assumptions of this result. -/
theorem postcritical_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hnorm : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π) (hc : Confined X f)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y := by
  have := qp_noetherian π
  by_cases hdom : IsDominant f
  · by_contra hbad
    obtain ⟨c,hx,hc'⟩ := candidate_of_normal_orbit_with π hd hnorm f hf _ Y hy hbad
      Confined (fun k _ => hc.iterate k)
    obtain ⟨v,w,he⟩ := hx ⟨u,z,rfl⟩
    let t : ArithmeticCandidate := ⟨K,fg,c,v,w,he⟩
    exact t.not_confined hc'
  · exact nondominant_surface f hd hdom _ Y hy

theorem dml_of_nondense_critical_values (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hnorm : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π)
    (h : ∀ x, ¬ f.SmoothAt x → hull f (f x) ≠ univ)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y := by
  have := qp_noetherian π
  refine postcritical_dml fg π hd hnorm f hf ?_ u z Y hy
  by_contra hn
  obtain ⟨x,hx,hdense⟩ := dense_critical_value _ hn
  exact h x hx hdense

theorem smooth_surface_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hnorm : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π) [Smooth f]
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y :=
  postcritical_dml fg π hd hnorm f hf
    ⟨∅,isClosed_empty,empty_ne_univ,mapsTo_empty _ _,fun x _ => f.smoothAt x⟩ u z Y hy

end DML
