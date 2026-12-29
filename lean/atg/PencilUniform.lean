module

public import PencilExclusion
public import PencilSingleton
public import PlaneUniformChain

/-! Uniform DML for rational orbits: the non-PCF test can be made
on the coordinate plane over any algebraically closed algebraic
extension of the finitely generated field. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open DML.Graph

def GrowingChain (f : space K ⟶ space K) : Prop :=
  ∃ y : ℕ → space K, (∀ i, Order.height (y i) = 1) ∧ Function.Injective y ∧
    (∀ i, f (y (i+1)) = y i) ∧
    (∀ i, ¬ LogGeneral (incl (y i) ≫ base K) ∅) ∧
    Tendsto (fun i => weight (hyperplane K) (y i)) atTop atTop

theorem GrowingChain.pcf {f : space K ⟶ space K} [IsFinite f]
    (chain : GrowingChain f) (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} {hc : IsClosed {p}} (h : Pencil f p d) (B : PencilBase f hc d) :
    LinePCF B.b := by
  obtain ⟨y,hy,hi,hs,hl,hg⟩ := chain
  by_contra hn
  exact exclude_pencil_chain B hf hd hp h hn y hy hi hs hl hg

theorem pencil_uniform {E : Type} [Field E] [CharZero E] (fg : (⊤ : IntermediateField ℚ E).FG)
    [Algebra E K] [Algebra.IsAlgebraic E K]
    (f : space E ⟶ space E) [IsFinite f] [IsDominant f] (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (g : space K ⟶ space K) [IsFinite g] (hg : g ≫ base K = base K)
    (he : g ≫ prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 3))) =
      prod.map (Sp.map (algebraMap E K)) (𝟙 _) ≫ f)
    {p : space K} {hc : IsClosed {p}} (h : Pencil g p d) (B : PencilBase g hc d)
    (hn : ¬ LinePCF B.b) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  apply plane_uniform_of_no_chain fg (algebraic_trdeg E K).symm (algebraMap E K)
    f hf hd hp g hg he
  intro chain
  exact hn (GrowingChain.pcf chain hg hd (change_weight f hp _ g he) h B)

end DML.ProjectivePlane
