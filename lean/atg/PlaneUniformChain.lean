module

public import UniformPolarized
public import BranchModel
public import PlaneDegreeChange
public import PrimeTransport

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML DML.Ramification DML.Graph

set_option backward.isDefEq.respectTransparency false in
private theorem generated_failure_chain {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) (Y : Set X) (hy : IsClosed Y)
    (bad : ¬ Uniform f (rational π) Y) :
    ∃ w : ℕ → geom π, (∀ i, height (w i) = 1) ∧ Function.Injective w ∧
      (∀ i, Extension.baseMap π f hf (geomBase K) (w (i+1)) = w i) ∧
      (∀ i, ¬ LogGeneral (incl (w i) ≫ geomπ π) ∅) ∧
      Tendsto (fun i => weight ((geomProj π).lineMap H) (w i)) atTop atTop := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have : IsProjective (geomπ π) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback π (geomBase K)) inferInstance
  have hex : ∃ a : ℕ → X, (∀ i, a i ∈ vertices (rational π)) ∧
      (∀ i, f (a (i+1)) = a i) ∧ Function.Injective a := by
    by_contra! hn
    apply bad
    exact graph_criterion f _ (rational_map π f hf) dim.le
      (generated_ancestors fg π f hf ha hd hp)
      (fun a hva hs hi => hn a hva hs hi) Y hy
  obtain ⟨a,hva,step,inj⟩ := hex
  choose w hw hcl hlow using fun i => generated_vertex_lift π dim fg (hva i)
  have hinj : Function.Injective w := by
    intro i l e
    apply inj
    have hsur : Function.Surjective (geomProj π) := by
      have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback π (geomBase K)).flip
        (inferInstance : IsAffineHom (geomBase K))
      exact (geomProj π).surjective
    have ee := hsur.preimage_injective
      ((hcl i).symm.trans ((congrArg (fun z => closure {z}) e).trans (hcl l)))
    exact (show IsGenericPoint (a i) (closure {a l}) from ee).eq
      (show IsGenericPoint (a l) (closure {a l}) from rfl)
  have hstep (i) := vertex_step π f hf (hcl (i+1)) (hcl i) (step i)
  refine ⟨w,hw,hinj,hstep,hlow,?_⟩
  have eq (i : ℕ) : (⇑f)^[i] (a i) = a 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply,step,ih]
  apply tendsto_atTop.mpr
  intro B
  have small := generated_curves π fg dim f hf ha hd hp _ (hva 0) B.toNat
  filter_upwards [avoids_finite inj small] with l hl
  by_contra! hh
  exact hl ⟨⟨hva l,l,eq l⟩,w l,hw l,hcl l,hh.le.trans (by omega)⟩

set_option backward.isDefEq.respectTransparency false in
theorem plane_uniform_failure_chain {K F : Type} [Field K] [CharZero K]
    [Field F] [CharZero F] [IsAlgClosed F] (fg : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ F) (σ : K →+* F)
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (g : space F ⟶ space F) (hg : g ≫ base F = base F)
    (he : g ≫ prod.map (Sp.map σ) (𝟙 (PSpace (Fin 3))) =
      prod.map (Sp.map σ) (𝟙 _) ≫ f)
    (Y : Set (space K)) (hy : IsClosed Y) (bad : ¬ Uniform f (rational (base K)) Y) :
    ∃ y : ℕ → space F, (∀ i, height (y i) = 1) ∧ Function.Injective y ∧
      (∀ i, g (y (i+1)) = y i) ∧
      (∀ i, ¬ LogGeneral (incl (y i) ≫ base F) ∅) ∧
      Tendsto (fun i => weight (hyperplane F) (y i)) atTop atTop := by
  classical
  have := geometric K
  have := integral K
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ (base K))
  have sq : IsPullback (geomProj (base K)) (geomπ (base K)) (base K) (geomBase K) :=
    .of_hasPullback ..
  have : IsProjective (geomπ (base K)) := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom (geomProj (base K)) := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension (base K) _ _ _ sq).trans (surface K)
  obtain ⟨w,hw,wi,ws,wl,wt⟩ := generated_failure_chain fg (base K) (surface K)
    f hf (ample K) hd hp Y hy bad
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
  have ht' (i) := transport_prime pb (y i) (by rw [ey]; exact hw i)
    (by rw [ey]; exact wl i) ((ample K).pull_affine (geomProj (base K)))
  have hstep (i) : g (y (i+1)) = y i := by
    apply a.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, eq, Scheme.Hom.comp_apply, ey, ey]
    exact ws i
  have yi : Function.Injective y := fun i l h =>
    wi ((ey i).symm.trans ((congrArg a h).trans (ey l)))
  refine ⟨y,fun i => (ht' i).1,yi,hstep,fun i => (ht' i).2.1,?_⟩
  apply tendsto_atTop_mono _ wt
  intro i
  have hh := (ht' i).2.2
  rw [ey, hH] at hh
  exact hh

theorem plane_uniform_of_no_chain {K F : Type} [Field K] [CharZero K]
    [Field F] [CharZero F] [IsAlgClosed F] (fg : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ F) (σ : K →+* F)
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (g : space F ⟶ space F) (hg : g ≫ base F = base F)
    (he : g ≫ prod.map (Sp.map σ) (𝟙 (PSpace (Fin 3))) =
      prod.map (Sp.map σ) (𝟙 _) ≫ f)
    (hn : ¬ ∃ y : ℕ → space F, (∀ i, height (y i) = 1) ∧ Function.Injective y ∧
      (∀ i, g (y (i+1)) = y i) ∧
      (∀ i, ¬ LogGeneral (incl (y i) ≫ base F) ∅) ∧
      Tendsto (fun i => weight (hyperplane F) (y i)) atTop atTop) :
    ∀ Y : Set (space K), IsClosed Y → Uniform f (rational (base K)) Y := by
  intro Y hy
  by_contra bad
  exact hn (plane_uniform_failure_chain fg ht σ f hf hd hp g hg he Y hy bad)

end DML.ProjectivePlane
