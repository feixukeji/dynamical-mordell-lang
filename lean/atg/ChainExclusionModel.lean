import SurfaceChainModel

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Graph

variable {K L F : Type} [Field K] [Field L] [Field F] [IsAlgClosed L]
    {X Y W : Scheme.{0}}

def ChainExclusionModel (L : Type) [Field L] (Y : Scheme.{0})
    (π : X ⟶ Sp K) (f : X ⟶ X) : Prop :=
  IsProjective π ∧ ∃ (H : X.Line) (d : ℕ), H.IsAmple ∧ 1 < d ∧
    (f.lineMap H).Isomorphic (H^d) ∧
    ∃ (q : Y ⟶ Sp L) (j : Y ⟶ X) (σ : K →+* L) (g : Y ⟶ Y),
      IsPullback j q π (Sp.map σ) ∧ g ≫ j = j ≫ f ∧ g ≫ q = q ∧
      ¬ GrowingPrimeChain q g (j.lineMap H)

theorem ChainExclusionModel.base_change {π : X ⟶ Sp K} {f : X ⟶ X}
    (h : ChainExclusionModel L Y π f) {q : W ⟶ Sp F} {i : W ⟶ X} {a : Sp F ⟶ Sp K}
    (pb : IsPullback i q π a) (g : W ⟶ W) (hg : g ≫ q = q) (he : g ≫ i = i ≫ f)
    [IsFinite a] : ChainExclusionModel L Y q g := by
  obtain ⟨hpr,H,d,ha,hd,hp,p,j,σ,u,sq,hu,hup,hn⟩ := h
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
  let r := pb.lift j (p ≫ e) (by rw [Category.assoc,eτ,sq.w])
  have ri : r ≫ i = j := pb.lift_fst ..
  have rq : r ≫ q = p ≫ e := pb.lift_snd ..
  have sq' : IsPullback r p q e := IsPullback.of_right (by rw [ri,eτ]; exact sq) rq pb
  refine ⟨IsProjective.of_isPullback pb hpr,i.lineMap H,d,ha.pull_affine i,hd,
    pull_polarization i he hp,p,r,τ.toRingHom,u,sq',?_,hup,?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc,Category.assoc,ri,he,← Category.assoc,ri,hu]
    · rw [Category.assoc,Category.assoc,rq,hg,← Category.assoc,hup,rq]
  · change ¬ GrowingPrimeChain p u ((r.lineMap.comp i.lineMap) H)
    rwa [← Scheme.Hom.comp_lineMap,ri]

theorem generated_no_chain_uniform {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (fg : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) (hm : ChainExclusionModel L Y π f)
    (Z : Set X) (hZ : IsClosed Z) : Uniform f (rational π) Z := by
  by_contra bad
  obtain ⟨_,H,d,ha,hd,hp,q,j,σ,g,sq,he,hg,hn⟩ := hm
  exact hn (surface_chain_in_model fg ht π dim f hf ha hd hp q j σ sq g hg he Z hZ bad)

end DML.Ramification
