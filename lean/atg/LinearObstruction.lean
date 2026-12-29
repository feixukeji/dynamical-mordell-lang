import LinearTransport
import FullPlaneCriterion
import PlaneOrderUniform

/-! An arbitrary-extension failure in the absence of invariant curves
requires a primitive linear vector field whenever an eigenchart is
available. The same alternatives apply to uniform return times. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open DML.Graph

theorem no_lines_of_no_curve (f : space K ⟶ space K) (h : ¬ InvariantCurve f) :
    NoInvariantLines f := by
  intro I hI hne he
  obtain ⟨l,hl⟩ := hne
  have := Line.integral_source K
  let y := genericPoint (source K)
  have hy : Order.height y = 1 := by
    have hd := Scheme.dim_eq_height (x := y) (fun w => genericPoint_specializes w)
    exact WithBot.coe_eq_coe.mp (hd.symm.trans (Line.source_dim K))
  have := l.closed_immersion
  apply h
  refine ⟨_,hI.isClosed_biUnion (fun m _ => m.closed),?_,he,l.incl y,
    mem_iUnion₂.mpr ⟨l,hl,y,rfl⟩,(l.incl.height_of_isClosedImmersion _).trans hy⟩
  intro hall
  obtain ⟨m,_,hm⟩ := mem_iUnion₂.mp (hall.ge (mem_univ (genericPoint (space K))))
  exact m.proper (eq_univ_of_univ_subset fun z _ =>
    (genericPoint_specializes z).mem_closed m.closed hm)

variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}

def MatrixObstruction (g : PlaneForms f d) : Prop :=
  ∃ (M : Mat K) (c : K), M ≠ 0 ∧ c ≠ 0 ∧ Acts M c g.F ∧
    ∃ T : Preserved g, dir (rowField M) T.w.A = 0 ∧ dir (rowField M) T.w.B = 0 ∧
      PrimitiveTriple (rowField M)

variable [IsAlgClosed K] [CharZero K] [IsFinite f] (g : PlaneForms f d)
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} {u : Axes K} (hc : u.Centered p)
    (hfix : f p = p) (hv : EigenInput f u d) (hn : ¬ InvariantCurve f)

include hf hd hp hc hfix hv hn

theorem linear_obstruction (bad : ¬ FieldDML (base K) f hf) : MatrixObstruction g := by
  rcases (directions_of_eigen g hf hd hp hc hfix hv).resolve_left hn with ⟨q,hq,h⟩|h
  · exact (bad (preserved_pencil_field f hf hd hp hq h (no_lines_of_no_curve f hn))).elim
  exact matrix_of_linear h

theorem chain_linear_obstruction (chain : GrowingChain f)
    {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x)) :
    MatrixObstruction g := by
  rcases (directions_of_eigen g hf hd hp hc hfix hv).resolve_left hn with ⟨q,hq,h⟩|h
  · exact (exclude_preserved_pencil hf hd hp hq h (no_lines_of_no_curve f hn) hx hi chain).elim
  exact matrix_of_linear h

end DML.ProjectivePlane
