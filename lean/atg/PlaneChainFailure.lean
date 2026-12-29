import PencilUniform
import PlanePointDescent
import PlaneObstruction

/-! A failure over an algebraically closed field algebraic over a
finitely generated subfield gives a growing backward chain on the
original plane, for the original endomorphism. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open DML.Graph

variable (E : IntermediateField ℚ K) (hE : E.FG) [Algebra.IsAlgebraic E K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)

include E hE hf

theorem plane_chain_failure (bad : ¬ SchemeDML f) : GrowingChain f := by
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  unfold SchemeDML at bad
  push Not at bad
  obtain ⟨x,Y,hY,hbad⟩ := bad
  obtain ⟨_,hx,hb⟩ := closed_tail (surface K).le f hY hbad
  obtain ⟨L,hL,ht,g,hg,he,z,hz,Z,hZ,hn⟩ :=
    descend_point_failure E hE f hf _ hx Y hY hb
  have fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hL)
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands g hg
    (fun h => hn (FieldDML.to_scheme _ _ _ h z Z hZ))
  apply plane_uniform_failure_chain fg ht (algebraMap L K) g hg hd hp f hf he Z hZ
  rintro ⟨a,p,hp',hs⟩
  exact hn ⟨p,hp',eventually_atTop.mpr ⟨a,hs z hz⟩⟩

theorem pencil_scheme_dml {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} {hc : IsClosed {p}} (h : Pencil f p d)
    (B : PencilBase f hc d) (hn : ¬ LinePCF B.b) : SchemeDML f := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf (fun u => bad (FieldDML.to_scheme _ _ _ u))
  exact hn ((plane_chain_failure E hE f hf bad).pcf hf hd hp h B)

theorem pencil_failure {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (h : Pencil f p d) (bad : ¬ SchemeDML f) :
    (⇑f) ⁻¹' {p} = {p} ∧ Nonempty (PencilBase f hc d) ∧
    ∀ B : PencilBase f hc d, LinePCF B.b := by
  obtain ⟨_,_,_⟩ := failure_expands f hf (fun u => bad (FieldDML.to_scheme _ _ _ u))
  exact ⟨pencil_singleton hc h, pencil_dynamics hc h hf (by omega) hp,
    (plane_chain_failure E hE f hf bad).pcf hf hd hp h⟩

end DML.ProjectivePlane
