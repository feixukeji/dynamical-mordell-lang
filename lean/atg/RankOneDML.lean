import AvoidanceDML
import PolarizedCandidate

/-! The remaining obstruction in geometric numerical rank one. No
non-PCF hypothesis is needed to deduce DML when there is no exceptional
point. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Ramification

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hr : Module.finrank ℝ (NOne (geom π)) = 1)
    (fg : (⊤ : IntermediateField ℚ K).FG)

include dim hf ha hp hd hr fg

theorem rank_one_obstruction
    (bad : ¬ SchemeDML (Extension.baseMap π f hf (geomBase K))) :
    let g := Extension.baseMap π f hf (geomBase K)
    (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
    ∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
      (closure {x} ∩ exceptionalPoints g).Nonempty := by
  let g := Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension π (geomBase K) _ _ sq).trans dim
  have hg : g ≫ geomπ π = geomπ π := Extension.over π f hf (geomBase K)
  have hn : numClass (g.lineMap ((geomProj π).lineMap H)) =
      (d : ℤ) • numClass ((geomProj π).lineMap H) := by
    have e := pull_polarization (geomProj π) (Extension.square π f hf (geomBase K)).w.symm hp
    rw [numClass_congr (geomπ π) e,numClass_pow (geomπ π),natCast_zsmul]
  obtain ⟨x,hx,_,hi,_⟩ := late_from_failure (geomπ π) hdim g hg
    (ha.pull_affine (geomProj π)) hn (fun h => bad (FieldDML.to_scheme _ _ _ h))
  refine ⟨⟨x,hx,hi⟩,?_⟩
  intro y hy hj
  by_contra he
  have hdis : Disjoint (closure {y}) (exceptionalPoints g) :=
    Set.disjoint_left.mpr fun z h₁ h₂ => he ⟨z,h₁,h₂⟩
  exact bad (avoidance_algebraic_dml π dim f hf ha hd hp hr hy hj hdis fg
    (F := AlgebraicClosure K))

variable (he : exceptionalPoints (Extension.baseMap π f hf (geomBase K)) = ∅)
include he

theorem rank_one_geometric_dml : SchemeDML (Extension.baseMap π f hf (geomBase K)) := by
  by_contra bad
  obtain ⟨⟨x,hx,hi⟩,h⟩ := rank_one_obstruction π dim f hf ha hd hp hr fg bad
  obtain ⟨z,_,hz⟩ := h x hx hi
  exact Set.notMem_empty z (he ▸ hz)

theorem rank_one_scheme_dml : SchemeDML f :=
  Extension.scheme_down π f hf _ (rank_one_geometric_dml π dim f hf ha hd hp hr fg he)

theorem rank_one_algebraic_dml {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) :=
  Extension.from_closure π f hf (rank_one_geometric_dml π dim f hf ha hd hp hr fg he)

end DML
