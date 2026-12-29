module

public import GeometricDescent

/-! Application of the algebraic multiplicity theorem. A geometric
wandering critical curve avoiding singleton return fibres suffices in
numerical rank one. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hr : Module.finrank ℝ (NOne (geom π)) = 1)
    {x : geom π} (hx : x ∈ primes (Extension.baseMap π f hf (geomBase K)))
    (hi : Function.Injective (fun n : ℕ => (⇑(Extension.baseMap π f hf (geomBase K)))^[n] x))
    (he : Disjoint (closure {x}) (exceptionalPoints (Extension.baseMap π f hf (geomBase K))))

include dim ha hd hp hx hi he

theorem geometric_avoidance (hpos : 0 < weight (primeLine x) x) :
    SmallBranch (Extension.baseMap π f hf (geomBase K)) d := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension π (geomBase K) _ _ sq).trans dim
  exact small_of_avoidance (geomπ π) hdim _ (Extension.over π f hf (geomBase K))
    (ha.pull_affine (geomProj π)) hd
    (pull_polarization _ (Extension.square π f hf _).w.symm hp) hi he hx hpos

include hr

theorem rank_one_branch : SmallBranch (Extension.baseMap π f hf (geomBase K)) d := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension π (geomBase K) _ _ sq).trans dim
  exact geometric_avoidance π dim f hf ha hd hp hx hi he
    (rank_one_positive (geomπ π) hdim (ha.pull_affine (geomProj π)) hx.1 hr)

variable (fg : (⊤ : IntermediateField ℚ K).FG)
include fg

theorem avoidance_scheme_dml : SchemeDML f :=
  generated_polarized_scheme_dml π dim f hf ha hd hp
    (rank_one_branch π dim f hf ha hd hp hr hx hi he) fg

theorem avoidance_algebraic_dml {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) :=
  generated_polarized_algebraic_dml π dim f hf ha hd hp
    (rank_one_branch π dim f hf ha hd hp hr hx hi he) fg

theorem avoidance_uniform {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    (Z : Set (pullback π (Sp.map (algebraMap K F)) : Scheme.{0})) (hz : IsClosed Z) :
    let e := Sp.map (algebraMap K F)
    let g := Extension.baseMap π f hf e
    ∃ a p : ℕ, 0 < p ∧ ∀ u : sectionsOf (pullback.snd π e), ∀ z : Sp F, ∀ n ≥ a,
      (⇑g)^[n+p] (u.val z) ∈ Z ↔ (⇑g)^[n] (u.val z) ∈ Z :=
  generated_uniform_extension fg π dim f hf ha hd hp
    (rank_one_branch π dim f hf ha hd hp hr hx hi he) Z hz

end DML
