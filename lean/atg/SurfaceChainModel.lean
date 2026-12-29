import GeneratedSurfaceChain
import BranchBaseChange

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Graph

def GrowingPrimeChain {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (H : X.Line) : Prop :=
    ∃ y : ℕ → X, (∀ i, height (y i) = 1) ∧ Function.Injective y ∧
      (∀ i, f (y (i+1)) = y i) ∧
      (∀ i, ¬ LogGeneral (incl (y i) ≫ π) ∅) ∧
      Tendsto (fun i => weight H (y i)) atTop atTop

set_option backward.isDefEq.respectTransparency false in
theorem surface_chain_in_model {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L] (fg : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (q : Y ⟶ Sp L) (j : Y ⟶ X) (σ : K →+* L) (sq : IsPullback j q π (Sp.map σ))
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)
    (Z : Set X) (hZ : IsClosed Z) (bad : ¬ Uniform f (rational π) Z) :
    GrowingPrimeChain q g (j.lineMap H) := by
  have ps : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback ps inferInstance
  have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback ps.flip
    (inferInstance : IsAffineHom (geomBase K))
  obtain ⟨v,hv,vi,vs,vl,vt⟩ := generated_surface_chain fg π dim f hf ha hd hp Z hZ bad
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

end DML.Ramification
