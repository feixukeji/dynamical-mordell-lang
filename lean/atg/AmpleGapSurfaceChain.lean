import AmpleGapCurves
import GeneratedSurfaceChain
import SurfaceChainModel

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML DML.Graph

set_option backward.isDefEq.respectTransparency false in
theorem ample_gap_surface_chain {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {k l : ℕ} (hk : k < l)
    (hgap : ((f.lineMap H)^k / H^l).IsAmple) (Y : Set X) (hy : IsClosed Y)
    (bad : ¬ Uniform f (rational π) Y) :
    GrowingPrimeChain (geomπ π) (Extension.baseMap π f hf (geomBase K)) ((geomProj π).lineMap H) := by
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
      (ample_gap_ancestors fg π f hf ha hk hgap)
      (fun a hva hs hi => hn a hva hs hi) Y hy
  obtain ⟨a,hva,step,inj⟩ := hex
  choose w hw hcl hlow using fun i => generated_vertex_lift π dim fg (hva i)
  have hinj : Function.Injective w := by
    intro i m e
    apply inj
    have hsur : Function.Surjective (geomProj π) := by
      have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback π (geomBase K)).flip (inferInstance : IsAffineHom (geomBase K))
      exact (geomProj π).surjective
    have ee := hsur.preimage_injective
      ((hcl i).symm.trans ((congrArg (fun z => closure {z}) e).trans (hcl m)))
    exact (show IsGenericPoint (a i) (closure {a m}) from ee).eq
      (show IsGenericPoint (a m) (closure {a m}) from rfl)
  have hstep (i : ℕ) := vertex_step π f hf (hcl (i+1)) (hcl i) (step i)
  refine ⟨w,hw,hinj,hstep,hlow,?_⟩
  have eq (i : ℕ) : (⇑f)^[i] (a i) = a 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply,step,ih]
  apply tendsto_atTop.mpr
  intro B
  have small := ample_gap_curves π fg dim f hf ha hk hgap _ (hva 0) B.toNat
  filter_upwards [avoids_finite inj small] with m hm
  by_contra! hh
  exact hm ⟨⟨hva m,m,eq m⟩,w m,hw m,hcl m,hh.le.trans (by omega)⟩

end DML.Ramification
