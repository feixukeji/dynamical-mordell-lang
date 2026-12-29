import LogSurface
import InvariantOpen

/-! On one geometric compactification of any arithmetic candidate,
adjoining any finite set of wandering contractions to the boundary
never produces a logarithmic general-type pair. -/
noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open OAI.NumberTheory.Vojta.Geometry

variable (t : ArithmeticCandidate)

theorem geometric : GeometricallyIntegral t.r.c.π := by
  have := IsQuasiProjective.locallyOfFiniteType t.r.c.π
  apply geom_integral_of_dense
  apply dense_iff_closure_eq.mpr
  apply eq_univ_of_univ_subset
  rw [← t.r.c.full]
  apply hull_subset isClosed_closure
  intro n
  obtain ⟨a,ha⟩ := t.r.c.orbit_sections t.r.u t.r.z t.r.point n
  exact subset_closure ⟨a.val,a.property,t.r.z,ha⟩

theorem thin_contractions {S : Set t.r.c.X} (hs : S.Finite)
    (hz : S ⊆ contractedToDense t.r.c.f) :
    ThinBoundary t.r.c.f (⋃ z ∈ S, closure {z}) := by
  have hne : Nontrivial t.r.c.X :=
    ⟨t.r.c.x,t.r.c.f t.r.c.x,fun e => Nat.zero_ne_one (t.r.c.distinct
      (show (⇑t.r.c.f)^[0] t.r.c.x = (⇑t.r.c.f)^[1] t.r.c.x from e))⟩
  refine ⟨S,hs,Subset.rfl,fun z h => ?_⟩
  obtain ⟨a,hc,hd⟩ := (hz h).2
  exact ⟨a,hc,dense_closed_wanders t.r.c.π _ t.r.c.over _ hc hd hne⟩

theorem no_log_compactification {Y : Scheme.{0}} (ρ : Y ⟶ Sp t.K)
    [IsProjective ρ] [GeometricallyIntegral ρ] (j : t.r.c.X ⟶ Y)
    [IsOpenImmersion j] [IsDominant j] (hj : j ≫ ρ = t.r.c.π)
    {S : Set t.r.c.X} (hs : S.Finite) (hz : S ⊆ contractedToDense t.r.c.f) :
    ¬ GeomLogGeneral ρ ((range j)ᶜ ∪ ⋃ z ∈ S, closure {j z}) := by
  let D := (range j)ᶜ ∪ ⋃ z ∈ S, closure {j z}
  have cl : IsClosed D := j.isOpenMap.isOpen_range.isClosed_compl.union
    (hs.isClosed_biUnion fun _ _ => isClosed_closure)
  let U : t.r.c.X.Opens := ⟨(j ⁻¹' D)ᶜ,(cl.preimage j.continuous).isOpen_compl⟩
  have hthin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ := by
    have h := t.thin_contractions hs hz
    have he : (U : Set t.r.c.X)ᶜ = ⋃ z ∈ S, closure {z} := by
      change (j ⁻¹' D)ᶜᶜ = _
      rw [compl_compl]
      ext x
      simp only [D,mem_preimage,mem_union,mem_compl_iff,mem_range_self,not_true_eq_false,
        false_or,mem_iUnion,exists_prop,← specializes_iff_mem_closure,
        j.isEmbedding.isInducing.specializes_iff]
    rwa [he]
  have hsp := t.r.c.sparse_boundary hthin
  obtain ⟨x,hx⟩ : (U : Set t.r.c.X).Nonempty := by
    by_contra hn
    apply Sparse.not_all
    refine hsp.mono fun i _ hi => hn ?_
    exact (t.r.c.chain.layer i).minimal.irreducible.nonempty.mono hi
  have dom := Opens.isDominant_ι (U.isOpen.dense ⟨x,hx⟩)
  have : Nontrivial Y :=
    ⟨j t.r.c.x,j (t.r.c.f t.r.c.x),fun e => Nat.zero_ne_one
      (t.r.c.distinct (show (⇑t.r.c.f)^[0] t.r.c.x = (⇑t.r.c.f)^[1] t.r.c.x
        from j.isEmbedding.injective e))⟩
  have hne : D ≠ univ := fun h => hx (show j x ∈ D from h.ge (mem_univ _))
  intro hg
  exact t.no_dominant_log_target ρ (U.ι ≫ j) (by rw [Category.assoc,hj])
    cl hne hg (fun w => w.property) hsp

theorem infinite_nonbig_boundary (hb : Birat t.r.c.f) :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp t.K) (j : t.r.c.X ⟶ Y),
      IsProjective ρ ∧ GeometricallyIntegral ρ ∧ IsOpenImmersion j ∧ IsDominant j ∧
      j ≫ ρ = t.r.c.π ∧ topologicalKrullDim Y = 2 ∧
      (contractedToDense t.r.c.f).Infinite ∧
      ∀ S ⊆ contractedToDense t.r.c.f, S.Finite →
        ¬ GeomLogGeneral ρ ((range j)ᶜ ∪ ⋃ z ∈ S, closure {j z}) := by
  have := t.geometric
  obtain ⟨Y,ρ,j,hp,hg,ho,hd,hj,h2⟩ := projective_closure t.r.c.π
  exact ⟨Y,ρ,j,hp,hg,ho,hd,hj,h2.trans t.r.c.dim,t.infinite_contractions hb,
    fun _ hz hs => t.no_log_compactification ρ j hj hs hz⟩

end DML.ArithmeticCandidate
