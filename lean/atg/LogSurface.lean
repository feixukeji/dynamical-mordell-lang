module

public import ThinBoundary

/-! DML for surfaces mapping to logarithmic general-type pairs.
The map to the target need not intertwine the dynamics, and its domain
may omit curves contracted to wandering points. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X : Scheme.{0}}

def HasLogTarget (X : Scheme.{0}) (π : X ⟶ Sp K) (f : X ⟶ X) : Prop :=
  ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (D : Set Y)
    (U : X.Opens) (v : U.toScheme ⟶ Y),
    IsProjective ρ ∧ GeometricallyIntegral ρ ∧ IsClosed D ∧ D ≠ univ ∧
    GeomLogGeneral ρ D ∧ v ≫ ρ = U.ι ≫ π ∧ (∀ x, v x ∉ D) ∧
    ThinBoundary f (U : Set X)ᶜ ∧ ¬ Vertical v univ ∧ ¬ range v ⊆ exceptional ρ D

theorem HasLogTarget.iterate [JacobsonSpace X] {π : X ⟶ Sp K} {f : X ⟶ X}
    [LocallyOfFiniteType f] (h : HasLogTarget X π f) (k : ℕ) (hk : 0 < k) :
    HasLogTarget X π (morphismIterate f k) := by
  obtain ⟨Y,ρ,D,U,v,hp,hg,hD,hn,hl,hv,ha,hthin,hc,he⟩ := h
  exact ⟨Y,ρ,D,U,v,hp,hg,hD,hn,hl,hv,ha,hthin.iterate f hk,hc,he⟩

theorem ArithmeticCandidate.no_log_target (t : ArithmeticCandidate) :
    ¬ HasLogTarget t.r.c.X t.r.c.π t.r.c.f := by
  rintro ⟨Y,ρ,D,U,v,hp,hg,hD,hn,hl,hv,ha,hthin,hc,he⟩
  exact he (t.log_target ρ v hv hD hn hl ha (t.r.c.sparse_boundary hthin) hc)

variable [CharZero K]

theorem log_target_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) (hf : f ≫ π = π) (target : HasLogTarget X π f)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y := by
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun x =>
    Scheme.Hom.FPAt.of_comp (g := π) (by rw [hf]; exact π.fpAt _) (π.fpAt _)
  by_cases hdom : IsDominant f
  · by_contra hbad
    obtain ⟨c,hx,hc⟩ := candidate_of_normal_orbit_over π hd hn f hf _ Y hy hbad
      (HasLogTarget (K := K)) target.iterate
    obtain ⟨a,b,he⟩ := hx ⟨u,z,rfl⟩
    let t : ArithmeticCandidate := ⟨K,fg,c,a,b,he⟩
    exact t.no_log_target hc
  · exact nondominant_surface f hd hdom _ Y hy

theorem dominant_log_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) (hf : f ≫ π = π)
    {Y : Scheme.{0}} [Nontrivial Y] (ρ : Y ⟶ Sp K) [IsProjective ρ] [GeometricallyIntegral ρ]
    {D : Set Y} (hD : IsClosed D) (hne : D ≠ univ) (hg : GeomLogGeneral ρ D)
    {U : X.Opens} (v : U.toScheme ⟶ Y) [IsDominant v] (hv : v ≫ ρ = U.ι ≫ π)
    (avoid : ∀ x, v x ∉ D) (thin : ThinBoundary f (U : Set X)ᶜ)
    (u : sectionsOf π) (z : Sp K) (T : Set X) (ht : IsClosed T) :
    Visits f (u.val z) T := by
  have := IsProjective.isProper ρ
  have ep := (exceptional_valid ρ hD hne).props hg
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := qp_noetherian π
  apply log_target_dml fg π hd hn f hf _ u z T ht
  refine ⟨Y,ρ,D,U,v,inferInstance,inferInstance,hD,hne,hg,hv,avoid,thin,?_,?_⟩
  · intro hc
    have : Nonempty U.toScheme := v.denseRange.nonempty
    have := IsQuasiProjective.of_isImmersion U.ι
    have := qp_noetherian (U.ι ≫ π)
    obtain ⟨a,_,ha⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := U.toScheme))
    have := IsQuasiProjective.locallyOfFiniteType (U.ι ≫ π)
    have := LocallyOfFiniteType.jacobsonSpace ρ
    have : LocallyOfFinitePresentation ρ :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    have : LocallyOfFinitePresentation v := Scheme.Hom.fp_iff_forall_fpAt.mpr fun x =>
      Scheme.Hom.FPAt.of_comp (g := ρ) (by rw [hv]; exact (U.ι ≫ π).fpAt _) (ρ.fpAt _)
    have hcl : IsClosed {v a} := v.closePoints_subset_preimage_closedPoints
      (show a ∈ closedPoints U.toScheme from ha)
    have hs : range v ⊆ {v a} := by
      rintro _ ⟨b,rfl⟩
      exact hc b a trivial trivial
    obtain ⟨y,hy⟩ := exists_ne (v a)
    exact hy (closure_minimal hs hcl (v.denseRange y))
  · exact fun h => ep.ne_univ (eq_univ_of_univ_subset fun y _ =>
      closure_minimal h ep.closed (v.denseRange y))

end DML
