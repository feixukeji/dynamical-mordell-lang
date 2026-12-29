module

public import CriticalCycle
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! Chevalley and the generic-fibre stalk comparison transfer the
critical point back to the original surface. -/
@[expose] public noncomputable section
namespace DML.OrbitModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Set Filter Function
open OAI.NumberTheory.Vojta.Geometry
variable {t : ArithmeticCandidate} (M : OrbitModel t)

theorem constructible_generic {X : Type} [TopologicalSpace X] (z : X)
    (hz : ∀ U : Opens X, (U : Set X).Nonempty → z ∈ U) {A : Set X}
    (h : IsConstructible A) : ∀ᶠ x in 𝓝 z, (x ∈ A ↔ z ∈ A) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases he : U.Nonempty
    · have hu := hz ⟨U,ho⟩ he
      exact (eventually_mem_set.mpr (ho.mem_nhds hu)).mono fun _ h => iff_of_true h hu
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact Eventually.of_forall fun _ => Iff.rfl
  | union A _ B _ ha hb =>
    filter_upwards [ha,hb] with x h₁ h₂ using or_congr h₁ h₂
  | compl A _ ha => exact ha.mono fun _ hx => not_congr hx

theorem noetherian_base : AlgebraicGeometry.IsNoetherian M.V.toScheme := by
  have := Algebra.FiniteType.isNoetherianRing ℤ M.A
  exact { LocallyOfFiniteType.isLocallyNoetherian M.V.ι,
    QuasiCompact.compactSpace_of_compactSpace M.V.ι with }

theorem smooth_generic (x : t.r.c.X) (h : t.r.c.f.SmoothAt x) :
    M.F.SmoothAt (M.r x) := by
  have := M.noetherian_base
  have sq : IsPullback M.r t.r.c.f M.F M.r := IsPullback.of_bot
    (by rw [M.over,t.r.c.over]; exact M.square) M.compatible M.square
  apply Scheme.Hom.SmoothAt.of_baseChange_bijective sq _ _ h
  · apply Scheme.Hom.bijective_mapOs_baseChange M.square
    have hcomp : Bijective ((M.e ≫ M.V.ι).mapOs (t.r.c.π (t.r.c.f x))) := by
      rw [M.generic]
      exact Scheme.Hom.bijective_mapOs_localization (nonZeroDivisors M.A) _
    rw [Scheme.Hom.comp_mapOs] at hcomp
    have hi := M.V.ι.bijective_mapOs_flat (M.e (t.r.c.π (t.r.c.f x)))
    refine ⟨?_,fun a => by
      obtain ⟨b,hb⟩ := hcomp.surjective a
      exact ⟨_,hb⟩⟩
    intro a b hab
    obtain ⟨a,rfl⟩ := hi.surjective a
    obtain ⟨b,rfl⟩ := hi.surjective b
    exact congrArg _ (hcomp.injective hab)
  · apply Scheme.Hom.FPAt.of_comp (g := M.w)
    · rw [M.over]; exact M.w.fpAt _
    · exact M.w.fpAt _

theorem generic_bad {D : Set M.W} (hc : IsConstructible D)
    (hd : ∀ B : M.V.toScheme.Opens, (B : Set M.V.toScheme).Nonempty →
      ∃ z ∈ D, M.w z ∈ B) : ∃ x, M.r x ∈ D := by
  have := M.noetherian_base
  have hh := M.w.isConstructible_image hc
  have hg := constructible_generic _ M.generic_mem hh
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hg
  obtain ⟨z,hz,hb⟩ := hd ⟨U,ho⟩ ⟨_,hu⟩
  obtain ⟨w,hw,hwe⟩ := (hU hb).mp (mem_image_of_mem M.w hz)
  obtain ⟨x,hx,_⟩ := Scheme.exists_preimage_of_isPullback M.square w t.r.z hwe
  exact ⟨x,hx.symm ▸ hw⟩

theorem critical_generic {T : Set t.r.c.X}
    (hd : ∀ B : M.V.toScheme.Opens, (B : Set M.V.toScheme).Nonempty →
      ∃ z : M.W, M.w z ∈ B ∧ ¬ M.F.SmoothAt z ∧ M.F z ∉ closure (M.r '' T)) :
    ∃ x : t.r.c.X, ¬ t.r.c.f.SmoothAt x ∧ t.r.c.f x ∉ T := by
  have := M.noetherian_base
  have : AlgebraicGeometry.IsNoetherian M.W :=
    { M.locally_noetherian, QuasiCompact.compactSpace_of_compactSpace M.w with }
  have op {U : Set M.W} (hu : IsOpen U) : IsConstructible U :=
    IsRetrocompact.isConstructible hu fun _ _ _ => NoetherianSpace.isCompact _
  have hs : IsOpen {z | M.F.SmoothAt z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => Scheme.Hom.SmoothAt.eventually hz
  have he : IsOpen (M.F ⁻¹' (closure (M.r '' T))ᶜ) :=
    isClosed_closure.isOpen_compl.preimage M.F.continuous
  obtain ⟨x,hx,hy⟩ := M.generic_bad ((op hs).compl.inter (op he)) (fun B hB => by
    obtain ⟨z,hb,hn,hc⟩ := hd B hB
    exact ⟨z,⟨hn,hc⟩,hb⟩)
  refine ⟨x,fun h => hx (M.smooth_generic x h),fun h => hy ?_⟩
  rw [← Scheme.Hom.comp_apply,M.compatible,Scheme.Hom.comp_apply]
  exact subset_closure (mem_image_of_mem _ h)

end DML.OrbitModel
