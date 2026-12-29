import OpenCandidate
import PlaneBoundaryDescent
import PlaneMarkedLift
import PlaneObstruction
import ClosedPrimeFailure
import StablePlaces
import LinePlaces

/-! A failure for a map with a totally invariant divisor gives
an unbounded-degree chain on the *original* projective plane for
one iterate, marked at that same divisor. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

theorem marked_failure (E : IntermediateField ℚ K) (hE : E.FG) [Algebra.IsAlgebraic E K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {D : Set (space K)} (hD : IsClosed D) (hn : D ≠ univ)
    (hi : (⇑f) ⁻¹' D = D) (hb : ¬ SchemeDML f) :
    ∃ n : ℕ, 0 < n ∧ GrowingMarked (morphismIterate f n) D := by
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
  obtain ⟨c,hs,j,n,hj,hn,hπ,hr,he'⟩ := open_candidate g hg hz hZ hb' hT hTg hz'
  have := integral L
  have hdim := rank_two (base L) (surface L)
  have : Flat g := g.flat_of_smooth_lqf (base L) (base L) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate g n).1
  refine ⟨n,hn,?_⟩
  rw [← hTD]
  exact plane_marked_lift hfg ht (algebraMap L K) _ (iterate_over g _ hg n)
    (one_lt_pow₀ hd hn.ne') (polarized_iterate g hp n) _ (iterate_over f _ hf n)
    (iterate_compatible _ he n) T hT c hs j hπ hr he'

theorem GrowingMarked.normalize {f : space K ⟶ space K} [IsFinite f]
    {D : Set (space K)} (h : GrowingMarked f D) (hD : IsClosed D) :
    ∃ c : NormalizedChain (base K) f, (∀ i, c.x i ∉ D) ∧ c.MarkedLow D ∧
      Tendsto (c.deg (hyperplane K)) atTop atTop := by
  classical
  obtain ⟨y,hy,hi,hs,ho,hl,ht⟩ := h
  let u (i) := (CurveModel.exists_model (base K) (y i) (hy i)).some
  choose v hfin hdom hcomm using fun i => (u (i+1)).next (u i) f (hs i)
  let c : NormalizedChain (base K) f := ⟨y,hy,hi,u,v,hcomm⟩
  exact ⟨c,ho,c.marked_low D hD ho hl,
    tendsto_atTop_mono (fun i => (u i).degree_ge (hy i) (ample K)) ht⟩

end DML.ProjectivePlane
