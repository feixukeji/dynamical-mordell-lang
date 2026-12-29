import DirectOpen
import PlaneBoundaryDescent
import PlaneMarkedLift
import PlaneObstruction
import ClosedPrimeFailure
import StablePlaces
import LinePlaces

/-! A failure for a map with a totally invariant divisor gives
an unbounded-degree chain on the *original* projective plane for
the original map, marked at that same divisor. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

theorem direct_marked_failure (E : IntermediateField ℚ K) (hE : E.FG) [Algebra.IsAlgebraic E K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {D : Set (space K)} (hD : IsClosed D) (hn : D ≠ univ)
    (hi : (⇑f) ⁻¹' D = D) (hb : ¬ SchemeDML f) :
    GrowingMarked f D := by
  obtain ⟨x,y,hx,_,hbad⟩ := closed_prime_failure f hb
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  have hoff : x ∉ D := by
    intro h
    have hm : MapsTo f D D := fun _ hz => hi.ge hz
    have hsub := hull_subset (f := ⇑f) (x := x) hD (fun n => hm.iterate n h)
    exact hbad (nondense_dml (surface K).le f.continuous
      (fun e => hn (eq_univ_of_univ_subset (e.ge.trans hsub))) isClosed_closure)
  obtain ⟨L,hL,ht,g,hg,he,z,hz,Z,hZ,hb',T,hT,hTg,hz',hTD⟩ :=
    descend_boundary_failure E hE f hf x hx _ isClosed_closure hbad D hD hi hoff
  have hfg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hL)
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands g hg
    (fun h => hb' (FieldDML.to_scheme _ _ _ h z Z hZ))
  obtain ⟨c,hs,j,hj,hπ,hr,he',_⟩ := direct_open_candidate g hg hz hZ hb' hT hTg hz'
  rw [← hTD]
  exact plane_marked_lift hfg ht (algebraMap L K) g hg hd hp f hf he T hT c hs j hπ hr he'

end DML.ProjectivePlane
