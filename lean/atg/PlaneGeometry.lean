module

public import CyclicPicard
public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! The concrete relative projective plane and its geometric fibre. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable (K : Type) [Field K]

abbrev space := Sp K ⨯ PSpace (Fin 3)

abbrev base : space K ⟶ Sp K := prod.fst

abbrev hyperplane : (space K).Line := PSpace.relO1 (Sp K) (Fin 3)

theorem surface : topologicalKrullDim (space K) = 2 := by
  rw [space,PSpace.dim]
  simp

theorem ample : (hyperplane K).IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace (base K)
  exact (PSpace.isVeryAmple_relO1 (Fin 3) (Sp K)).isAmple

theorem geometric : GeometricallyIntegral (base K) := by
  constructor
  intro F _ p Y a b sq
  have : IrreducibleSpace Y :=
    GeometricallyIrreducible.geometrically_irreducibleSpace (f := base K) p _ _ sq
  have : Smooth b := MorphismProperty.of_isPullback sq (inferInstance : Smooth (base K))
  have := Smooth.isReduced b
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

theorem integral : AlgebraicGeometry.IsIntegral (space K) := by
  have := geometric K
  exact GeometricallyIntegral.isIntegral_of_subsingleton (base K)

def change {F : Type} [Field F] (a : Sp F ⟶ Sp K) :
    pullback (base K) a ≅ space F := by
  have h := (IsPullback.of_hasPullback (base K) a).paste_horiz
    (IsPullback.of_hasBinaryProduct' (Sp K) (PSpace (Fin 3))).flip
  rw [terminal.comp_from] at h
  exact h.flip.isoIsPullback _ _ (IsPullback.of_hasBinaryProduct' (Sp F) (PSpace (Fin 3)))

def geometricIso : geom (base K) ≅ space (AlgebraicClosure K) :=
  change K (geomBase K)

end DML.ProjectivePlane
