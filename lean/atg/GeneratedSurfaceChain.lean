module

public import UniformPolarized
public import BranchModel
public import PrimeTransport

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML DML.Ramification DML.Graph

set_option backward.isDefEq.respectTransparency false in
theorem generated_surface_chain {K : Type} [Field K] [CharZero K]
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

end DML.Ramification
