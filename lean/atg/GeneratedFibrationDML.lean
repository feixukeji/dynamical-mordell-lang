import FibrationSmallBranch
import PolarizedDML

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Ramification

variable {K : Type} [Field K] [CharZero K] {X B : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (fg : (⊤ : IntermediateField ℚ K).FG)
    (p : geom π ⟶ B) [IsProper p] (b : B ⟶ B) [IsFinite b]
    (hc : Extension.baseMap π f hf (geomBase K) ≫ p = p ≫ b)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1)
    (hn : exceptionalPoints b = ∅)
    (hpos : ∀ x ∈ primes (Extension.baseMap π f hf (geomBase K)),
      hull (Extension.baseMap π f hf (geomBase K))
        (Extension.baseMap π f hf (geomBase K) x) = univ → 0 < weight (primeLine x) x)

include dim ha hd hp fg hc hirr hdim hn hpos

theorem generated_fibration_geometric_dml :
    SchemeDML (Extension.baseMap π f hf (geomBase K)) := by
  by_contra bad
  let q := geomπ π
  let g := Extension.baseMap π f hf (geomBase K)
  let j := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdimX := (Extension.dimension π _ j q sq).trans dim
  have hg : g ≫ q = q := Extension.over π f hf _
  have hp' := pull_polarization j (Extension.square π f hf _).w.symm hp
  have hbad : ¬ FieldDML q g hg := fun h => bad (FieldDML.to_scheme q g hg h)
  have hdom : IsDominant g := of_not_not fun h => hbad (nondominant_field_dml q hdimX.le g hg h)
  have : IsFinite g := projective_finite q hdimX.le g hg
  have hsmall := fibration_positive_branch q hdimX g hg (ha.pull_affine j) hd hp'
    p b hc hirr hdim hn hbad hpos
  exact bad (generated_polarized_algebraic_dml π dim f hf ha hd hp hsmall fg)

theorem generated_fibration_algebraic_dml {F : Type} [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) :=
  Extension.from_closure π f hf (generated_fibration_geometric_dml π dim f hf ha hd hp fg
    p b hc hirr hdim hn hpos)

theorem generated_fibration_scheme_dml : SchemeDML f :=
  Extension.scheme_down π f hf _ (generated_fibration_geometric_dml π dim f hf ha hd hp fg
    p b hc hirr hdim hn hpos)

end DML
