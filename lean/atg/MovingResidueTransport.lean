import MovingScale
import MovingFrames

/-! Comparing residue homomorphisms at a point and at its image
under a map over the same algebraically closed field. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} (hf : f ≫ base K = base K) {p : space K}

include hf in
omit [CharZero K] in
theorem map_residue (hc : IsClosed {f p})
    (σ : (space K).Os p →+* K) [IsLocalHom σ] (hσ : ∀ k, σ ((base K).spOs p k) = k)
    (τ : (space K).Os (f p) →+* K) [IsLocalHom τ] (hτ : ∀ k, τ ((base K).spOs (f p) k) = k)
    (a : (space K).Os (f p)) : σ (f.mapOs p a) = τ a := by
  have he : σ.comp (f.mapOs p) = τ := by
    apply residue_unique (base K) _ hc _ _ _ hτ
    intro k
    rw [RingHom.comp_apply,Scheme.Hom.spOs_apply,← Scheme.Hom.rawMap_apply,
      ← Scheme.Hom.comp_spCoord,hf]
    exact hσ k
  exact DFunLike.congr_fun he a

end DML.ProjectivePlane
