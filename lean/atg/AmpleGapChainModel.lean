import AmpleGapSurfaceChain
import ChainExclusionModel

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Graph

set_option backward.isDefEq.respectTransparency false in
theorem ample_gap_chain_in_model {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L] (fg : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {k l : ℕ} (hk : k < l)
    (hgap : ((f.lineMap H)^k / H^l).IsAmple)
    (q : Y ⟶ Sp L) (j : Y ⟶ X) (σ : K →+* L) (sq : IsPullback j q π (Sp.map σ))
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)
    (Z : Set X) (hZ : IsClosed Z) (bad : ¬ Uniform f (rational π) Z) :
    GrowingPrimeChain q g (j.lineMap H) := by
  have ps : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback ps inferInstance
  have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback ps.flip
    (inferInstance : IsAffineHom (geomBase K))
  obtain ⟨v,hv,vi,vs,vl,vt⟩ := ample_gap_surface_chain fg π dim f hf ha hk hgap Z hZ bad
  obtain ⟨e,a,hei,hai,pb,haj⟩ := compare_generated fg ht sq
  have := hei
  have := hai
  let u := Extension.baseMap π f hf (geomBase K)
  have eq : g ≫ a = a ≫ u := by
    apply ps.hom_ext
    · have eu : u ≫ geomProj π = geomProj π ≫ f := (Extension.square π f hf _).w.symm
      change (g ≫ a) ≫ geomProj π = (a ≫ u) ≫ geomProj π
      rw [Category.assoc,Category.assoc,eu,← Category.assoc a (geomProj π),haj,he]
    · have eu : u ≫ geomπ π = geomπ π := Extension.over ..
      change (g ≫ a) ≫ geomπ π = (a ≫ u) ≫ geomπ π
      rw [Category.assoc,Category.assoc,eu,pb.w,← Category.assoc,hg]
  have hH : a.lineMap ((geomProj π).lineMap H) = j.lineMap H := by
    change (a.lineMap.comp (geomProj π).lineMap) H = _
    rw [← Scheme.Hom.comp_lineMap,haj]
  let y (i : ℕ) := inv a (v i)
  have ey (i : ℕ) : a (y i) = v i := by
    dsimp [y]
    rw [← Scheme.Hom.comp_apply,IsIso.inv_hom_id]
    rfl
  have ht' (i : ℕ) := transport_prime pb (y i) (by rw [ey]; exact hv i)
    (by rw [ey]; exact vl i) (ha.pull_affine (geomProj π))
  have hstep (i : ℕ) : g (y (i+1)) = y i := by
    apply a.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,eq,Scheme.Hom.comp_apply,ey,ey]
    exact vs i
  have yi : Function.Injective y := fun i l h =>
    vi ((ey i).symm.trans ((congrArg a h).trans (ey l)))
  refine ⟨y,fun i => (ht' i).1,yi,hstep,fun i => (ht' i).2.1,?_⟩
  apply tendsto_atTop_mono _ vt
  intro i
  have hh := (ht' i).2.2
  rw [ey,hH] at hh
  exact hh

variable {K L F : Type} [Field K] [Field L] [Field F] [IsAlgClosed L]
    {X Y W : Scheme.{0}}

def AmpleGapExclusionModel (L : Type) [Field L] (Y : Scheme.{0})
    (π : X ⟶ Sp K) (f : X ⟶ X) : Prop :=
  IsProjective π ∧ ∃ (H : X.Line) (k l : ℕ), H.IsAmple ∧ k < l ∧
    ((f.lineMap H)^k / H^l).IsAmple ∧
    ∃ (q : Y ⟶ Sp L) (j : Y ⟶ X) (σ : K →+* L) (g : Y ⟶ Y),
      IsPullback j q π (Sp.map σ) ∧ g ≫ j = j ≫ f ∧ g ≫ q = q ∧
      ¬ GrowingPrimeChain q g (j.lineMap H)

theorem AmpleGapExclusionModel.base_change {π : X ⟶ Sp K} {f : X ⟶ X}
    (h : AmpleGapExclusionModel L Y π f) {q : W ⟶ Sp F} {i : W ⟶ X} {a : Sp F ⟶ Sp K}
    (pb : IsPullback i q π a) (g : W ⟶ W) (hg : g ≫ q = q) (he : g ≫ i = i ≫ f)
    [IsFinite a] : AmpleGapExclusionModel L Y q g := by
  obtain ⟨hpr,H,k,l,ha,hkl,hgap,p,j,σ,u,sq,hu,hup,hn⟩ := h
  let _ := (Sp.pre a).toAlgebra
  let _ := σ.toAlgebra
  have : IsFinite (Sp.map (Sp.pre a)) := by rw [Sp.map_pre]; infer_instance
  have : Module.Finite K F := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map (Sp.pre a)))
  let τ : F →ₐ[K] L := IsAlgClosed.lift
  let e := Sp.map τ.toRingHom
  have eτ : e ≫ a = Sp.map σ := by
    unfold e
    rw [← Sp.map_pre a,← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext τ.commutes)
  have : IsFinite i := MorphismProperty.of_isPullback pb.flip (inferInstance : IsFinite a)
  have hg' : ((g.lineMap (i.lineMap H))^k / (i.lineMap H)^l).IsAmple := by
    have heq : g.lineMap (i.lineMap H) = i.lineMap (f.lineMap H) := by
      change (g.lineMap.comp i.lineMap) H = _
      rw [← Scheme.Hom.comp_lineMap,he,Scheme.Hom.comp_lineMap]
      rfl
    rw [heq]
    simpa only [map_div,map_pow] using hgap.pull_affine i
  let r := pb.lift j (p ≫ e) (by rw [Category.assoc,eτ,sq.w])
  have ri : r ≫ i = j := pb.lift_fst ..
  have rq : r ≫ q = p ≫ e := pb.lift_snd ..
  have sq' : IsPullback r p q e := IsPullback.of_right (by rw [ri,eτ]; exact sq) rq pb
  refine ⟨IsProjective.of_isPullback pb hpr,i.lineMap H,k,l,ha.pull_affine i,hkl,hg',p,r,τ.toRingHom,u,sq',?_,hup,?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc,Category.assoc,ri,he,← Category.assoc,ri,hu]
    · rw [Category.assoc,Category.assoc,rq,hg,← Category.assoc,hup,rq]
  · change ¬ GrowingPrimeChain p u ((r.lineMap.comp i.lineMap) H)
    rwa [← Scheme.Hom.comp_lineMap,ri]

theorem ample_gap_no_chain_uniform {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (fg : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) (hm : AmpleGapExclusionModel L Y π f)
    (Z : Set X) (hZ : IsClosed Z) : Uniform f (rational π) Z := by
  by_contra bad
  obtain ⟨_,H,k,l,ha,hkl,hgap,q,j,σ,g,sq,he,hg,hn⟩ := hm
  exact hn (ample_gap_chain_in_model fg ht π dim f hf ha hkl hgap q j σ sq g hg he Z hZ bad)

end DML.Ramification
