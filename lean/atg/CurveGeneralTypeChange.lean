import GeneralTypeBaseDML
import CanonicalFloor
import OrderedThreshold

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K L : Type} [Field K] [Field L] {B C : Scheme.{0}}
    (ρ : B ⟶ Sp K) [IsProjective ρ] [Smooth ρ] [GeometricallyIntegral ρ]
    (w : SmoothN ρ 1) (hbig : Big (canonical ρ))

include w hbig

omit [IsProjective ρ] [GeometricallyIntegral ρ] in
theorem curve_big_base_change (q : C ⟶ Sp L) (j : C ⟶ B) (e : Sp L ⟶ Sp K)
    (sq : IsPullback j q ρ e) : Big (canonical q) := by
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip (inferInstance : IsAffineHom e)
  have : AlgebraicGeometry.Surjective e := ⟨Function.surjective_to_subsingleton _⟩
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
  exact (hbig.pull_affine j).of_isomorphic (canonical_baseChange sq ⟨1,w.rdim⟩).symm

theorem curve_geom_general : GeomLogGeneral ρ ∅ := by
  have sq : IsPullback (geomProj ρ) (geomπ ρ) ρ (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ ρ) := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ ρ)
  rw [GeomLogGeneral,preimage_empty]
  exact general_of_big _ (curve_big_base_change ρ w hbig _ _ _ sq)

end DML.Ramification
