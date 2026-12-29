module

public import PencilSeparate
public import HorizontalMap

/-! The rational projection case of Proposition base. The extension
to each normalized curve, the horizontal degree growth and the
separation of the two directions are all constructed here. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d) (c : NormalizedChain (base K) f)

variable (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (h : Pencil f p d)

theorem pencil_trace (hf : f ≫ base K = base K)
    (hg : Tendsto (fun i => weight (hyperplane K) (c.x i)) atTop atTop) :
    ∃ a : BaseTrace c B.b, ∀ i, AlongPencil B c i (a.v i) := by
  choose v ho hv using curve_projection_exists B c
  have he (i) := curve_projection_commutes B c hf i (ho (i+1)) (ho i) (hv _) (hv _)
  have hh : ∀ᶠ i in atTop, IsFinite (v i) ∧ IsDominant (v i) := by
    filter_upwards [eventually_outside_lines c hg] with i hi
    exact horizontal_finite_dominant B.toProjection (c.base i) (c.curves i).smooth
      (c.ν i) (v i) (ho i) (hv i) (prime_off_vertex c hc i)
      (by rw [show c.ν i (genericPoint (c.E i)) = c.x i from (c.curves i).generic]; exact hi)
  exact ⟨⟨v,ho,he,hh⟩,hv⟩

include hf hd hp h

theorem exclude_pencil_normalized (hn : ¬ LinePCF B.b) (hk : LowCanonical c) :
    ¬ Tendsto (fun i => weight (hyperplane K) (c.x i)) atTop atTop := by
  intro hg
  have := IsProjective.isProper (base K)
  have := sep_of_sep (base K)
  obtain ⟨a,hv⟩ := pencil_trace B c hf hg
  apply a.exclude hf (ample K) hd hp B.polar B.base_over hn hk
    (Eventually.of_forall (pencil_separates B c h a hv))
  exact tendsto_atTop_mono (fun i => (c.curves i).degree_ge (c.prime i) (ample K)) hg

theorem exclude_pencil_chain [IsFinite f] (hn : ¬ LinePCF B.b)
    (y : ℕ → space K) (hy : ∀ i, Order.height (y i) = 1) (hinj : Function.Injective y)
    (hstep : ∀ i, f (y (i+1)) = y i)
    (hlow : ∀ i, ¬ LogGeneral (incl (y i) ≫ base K) ∅) :
    ¬ Tendsto (fun i => weight (hyperplane K) (y i)) atTop atTop := by
  classical
  let e (i) := (CurveModel.exists_model (base K) (y i) (hy i)).some
  choose u hfin hdom hcomm using fun i => (e (i+1)).next (e i) f (hstep i)
  let seq : NormalizedChain (base K) f := ⟨y,hy,hinj,e,u,hcomm⟩
  exact exclude_pencil_normalized B seq hf hd hp h hn (fun i => (e i).low (hlow i))

end DML.ProjectivePlane
