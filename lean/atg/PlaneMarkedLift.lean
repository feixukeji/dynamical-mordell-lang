module

public import MarkedVertices
public import PlaneTowerMap

/-! Transfer the entire marked chain to the specified geometric
plane, including the location of the boundary. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML DML.Ramification DML.Graph


def GrowingMarked {F : Type} [Field F] (g : space F ⟶ space F) (B : Set (space F)) : Prop :=
  ∃ y : ℕ → space F, (∀ i, height (y i) = 1) ∧ Function.Injective y ∧
    (∀ i, g (y (i+1)) = y i) ∧ (∀ i, y i ∉ B) ∧
    (∀ i, ¬ LogGeneral (incl (y i) ≫ base F) ((⇑(incl (y i))) ⁻¹' B)) ∧
    Tendsto (fun i => weight (hyperplane F) (y i)) atTop atTop

set_option backward.isDefEq.respectTransparency false in
theorem plane_marked_lift {K F : Type} [Field K] [CharZero K]
    [Field F] [CharZero F] [IsAlgClosed F] (fg : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ F) (σ : K →+* F)
    (f : space K ⟶ space K) [IsFinite f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (g : space F ⟶ space F) (hg : g ≫ base F = base F)
    (he : g ≫ prod.map (Sp.map σ) (𝟙 (PSpace (Fin 3))) =
      prod.map (Sp.map σ) (𝟙 _) ≫ f)
    (D : Set (space K)) (hD : IsClosed D) (c : Candidate K)
    (hsec : HasSectionAt c.π c.x) (j : c.X ⟶ space K) [IsOpenImmersion j]
    (hj : j ≫ base K = c.π) (hr : range j = Dᶜ) (hc : c.f ≫ j = j ≫ f) :
    GrowingMarked g ((⇑(dropPlane (Sp.map σ))) ⁻¹' D) := by
  classical
  have := geometric K
  have := integral K
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ (base K))
  have sq : IsPullback (geomProj (base K)) (geomπ (base K)) (base K) (geomBase K) :=
    .of_hasPullback ..
  have : IsProjective (geomπ (base K)) := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom (geomProj (base K)) := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  obtain ⟨w,hw,wi,ws,hoff,wl,wt⟩ :=
    compactified_chain (base K) c j hj fg hsec hr (surface K) f hf hc (ample K) hd hp
  obtain ⟨e,a,hei,hai,pb,haj⟩ := compare_generated fg ht (plane_square (Sp.map σ))
  have := hei
  have := hai
  let u := Extension.baseMap (base K) f hf (geomBase K)
  have eq : g ≫ a = a ≫ u := by
    apply (IsPullback.of_hasPullback (base K) (geomBase K)).hom_ext
    · have eu : u ≫ geomProj (base K) = geomProj (base K) ≫ f := (Extension.square (base K) f hf _).w.symm
      change (g ≫ a) ≫ geomProj (base K) = (a ≫ u) ≫ geomProj (base K)
      rw [Category.assoc, Category.assoc, eu, ← Category.assoc a (geomProj (base K)), haj, he]
    · have eu : u ≫ geomπ (base K) = geomπ (base K) := Extension.over ..
      change (g ≫ a) ≫ geomπ (base K) = (a ≫ u) ≫ geomπ (base K)
      rw [Category.assoc, Category.assoc, eu, pb.w, ← Category.assoc, hg]
  have hH : a.lineMap ((geomProj (base K)).lineMap (hyperplane K)) = hyperplane F := by
    change (a.lineMap.comp (geomProj (base K)).lineMap) (hyperplane K) = _
    rw [← Scheme.Hom.comp_lineMap, haj]
    exact hyperplane_change (Sp.map σ)
  let y (i : ℕ) := inv a (w i)
  have ey (i) : a (y i) = w i := by
    dsimp [y]
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  let B := (⇑(geomProj (base K))) ⁻¹' D
  have hB : IsClosed B := hD.preimage (geomProj (base K)).continuous
  have hpre : (⇑a) ⁻¹' B = (⇑(dropPlane (Sp.map σ))) ⁻¹' D := by
    ext z
    simp only [B,mem_preimage,← Scheme.Hom.comp_apply,haj,dropPlane]
  have ht' (i) := transport_boundary pb (y i) (by rw [ey]; exact hw i) hB
    (by rw [ey]; exact hoff i) (by rw [ey]; exact wl i)
    ((ample K).pull_affine (geomProj (base K)))
  have hstep (i) : g (y (i+1)) = y i := by
    apply a.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, eq, Scheme.Hom.comp_apply, ey, ey]
    exact ws i
  have yi : Function.Injective y := fun i l h =>
    wi ((ey i).symm.trans ((congrArg a h).trans (ey l)))
  rw [← hpre]
  refine ⟨y,fun i => (ht' i).1,yi,hstep,?_,fun i => (ht' i).2.1,?_⟩
  · intro i
    rw [mem_preimage,ey]
    exact hoff i
  apply tendsto_atTop_mono _ wt
  intro i
  have hh := (ht' i).2.2
  rw [ey, hH] at hh
  exact hh

end DML.ProjectivePlane
