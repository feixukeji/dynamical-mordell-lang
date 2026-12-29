module

public import LogSurface

/-! On any candidate a dominant map to a fixed projective curve has
uniformly few closed fibres covered by wandering contractions. The
bound depends on the target curve, not on the map. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {K : Type} [Field K] [CharZero K]

theorem ThinBoundary.union {f : X ⟶ X} {E F : Set X}
    (he : ThinBoundary f E) (hf : ThinBoundary f F) : ThinBoundary f (E ∪ F) := by
  obtain ⟨S,hs,hsub,h⟩ := he
  obtain ⟨T,ht,htsub,h'⟩ := hf
  refine ⟨S ∪ T,hs.union ht,?_,fun z hz => hz.elim (h z) (h' z)⟩
  rw [biUnion_union]
  exact union_subset_union hsub htsub

def thinFibers (f : X ⟶ X) (v : X ⟶ Y) : Set Y :=
  {y | IsClosed {y} ∧ ThinBoundary f (v ⁻¹' {y})}

theorem thin_preimage {f : X ⟶ X} {v : X ⟶ Y}
    {D : Set Y} (hd : D.Finite) (hs : D ⊆ thinFibers f v) :
    IsClosed D ∧ ThinBoundary f (v ⁻¹' D) := by
  induction D,hd using Set.Finite.induction_on with
  | empty => exact ⟨isClosed_empty,ThinBoundary.empty f⟩
  | @insert a D _ _ ih =>
    obtain ⟨hc,ht⟩ := hs (mem_insert a D)
    obtain ⟨hD,hT⟩ := ih (fun _ h => hs (mem_insert_of_mem _ h))
    rw [← singleton_union,preimage_union]
    exact ⟨hc.union hD,ht.union hT⟩

theorem dominant_off_preimage [IrreducibleSpace X] (v : X ⟶ Y) [IsDominant v]
    {D : Set Y} (hc : IsClosed D) (hn : D ≠ univ) :
    IsDominant ((complement (hc.preimage v.continuous)).ι ≫ v) := by
  have h : (v ⁻¹' D)ᶜ.Nonempty := by
    obtain ⟨x,hx⟩ := v.denseRange.exists_mem_open hc.isOpen_compl (Set.nonempty_compl.mpr hn)
    exact ⟨x,hx⟩
  let U := complement (hc.preimage v.continuous)
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense h)
  exact inferInstanceAs (IsDominant (U.ι ≫ v))

theorem ArithmeticCandidate.thin_fiber_bound (t : ArithmeticCandidate)
    [Nontrivial Y] (ρ : Y ⟶ Sp t.K) [IsProjective ρ] [GeometricallyIntegral ρ]
    (hd : topologicalKrullDim Y = 1) :
    ∃ N : ℕ, ∀ (v : t.r.c.X ⟶ Y) [IsDominant v], v ≫ ρ = t.r.c.π →
      ∀ D ⊆ thinFibers t.r.c.f v, D.Finite → D.ncard < N := by
  obtain ⟨N,big⟩ := singular_marks ρ hd
  refine ⟨N,fun v _ hv D hs hfin => ?_⟩
  obtain ⟨hc,ht⟩ := thin_preimage hfin hs
  have hn : D ≠ univ := by
    intro h
    have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
    have he := (hs (h.ge (mem_univ (genericPoint Y)))).1
    obtain ⟨z,hz⟩ := exists_ne (genericPoint Y)
    exact hz ((genericPoint_specializes z).mem_closed he rfl)
  let U := complement (hc.preimage v.continuous)
  have : IsDominant (U.ι ≫ v) := dominant_off_preimage v hc hn
  have hthin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ := by
    change ThinBoundary _ (v ⁻¹' D)ᶜᶜ
    rwa [compl_compl]
  by_contra! hl
  exact t.no_dominant_log_target ρ (U.ι ≫ v) (by rw [Category.assoc,hv])
    hc hn (big _ hc hn hl) (fun x => x.property) (t.r.c.sparse_boundary hthin)

theorem curve_projection_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) (hf : f ≫ π = π)
    [Nontrivial Y] (ρ : Y ⟶ Sp K) [IsProjective ρ] [GeometricallyIntegral ρ]
    (hy : topologicalKrullDim Y = 1)
    (v : X ⟶ Y) [IsDominant v] (hv : v ≫ ρ = π)
    (many : (thinFibers f v).Infinite) (u : sectionsOf π) (z : Sp K)
    (T : Set X) (ht : IsClosed T) : Visits f (u.val z) T := by
  obtain ⟨N,big⟩ := singular_marks ρ hy
  obtain ⟨D,hs,hfin,hcard⟩ := many.exists_subset_ncard_eq N
  obtain ⟨hc,he⟩ := thin_preimage hfin hs
  have hne : D ≠ univ := fun h => many (hfin.subset (subset_univ _ |>.trans h.ge))
  let U := complement (hc.preimage v.continuous)
  have : IsDominant (U.ι ≫ v) := dominant_off_preimage v hc hne
  refine dominant_log_dml fg π hd hn f hf ρ hc hne (big _ hc hne hcard.ge)
    (U.ι ≫ v) (by rw [Category.assoc,hv]) (fun x => x.property) ?_ u z T ht
  change ThinBoundary _ (v ⁻¹' D)ᶜᶜ
  rwa [compl_compl]

end DML
