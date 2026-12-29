module

public import Residue
public import CanonicalBound
public import OAI.NumberTheory.Vojta.Geometry.HeightAndFiniteness

/-! Specializations using the upstream proofs, with no theorem-valued parameters. -/
@[expose] public section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
namespace DML

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]

/-- Section 2 in canonical-degree form. -/
theorem canonical_bound (hg : GeomLogGeneral π ∅)
    {H : X.Line} (ha : H.IsAmple) : UniformCanonicalBound π H :=
  canonical_bound_of_input exceptional_valid π hg ha

/-- Projective, geometrically integral surfaces of general type over a
finitely generated characteristic-zero field. Targets are closed on X. -/
theorem general_type_dml (hK : (⊤ : IntermediateField ℚ K).FG)
    (hg : GeomLogGeneral π ∅) (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) : SchemeDML f :=
  general_type_scheme_of_inputs exceptional_valid integralFiniteness hK hg hdim f hf

end DML
