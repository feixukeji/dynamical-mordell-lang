module

public import ConstantDirection

/-! Alternative in the presence of a valuation at the fixed point.
The linear case retains both equations of the pencil as first
integrals as well as the polynomial transport law. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}

def LinearDirection (g : PlaneForms f d) : Prop :=
  ∃ (T : Preserved g) (v : Direction T), v.m = 1 ∧
    ∃ c : K, c ≠ 0 ∧ ∀ i, dir v.D (g.F i) = C c * g.subst (v.D i)

variable [IsAlgClosed K] [CharZero K] [IsFinite f]
    (g : PlaneForms f d) (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hf hd hp

theorem preserved_directions (T : Preserved g) :
    (∃ p : space K, IsClosed {p} ∧ Pencil f p d) ∨ LinearDirection g := by
  obtain ⟨v⟩ := T.direction
  have h := v.degree_le_one hf hd
  by_cases hz : v.m = 0
  · exact Or.inl (v.constant hf hd hp hz)
  have ho : v.m = 1 := by omega
  exact Or.inr ⟨T,v,ho,v.linear_multiplier hf hd ho⟩

theorem directions_of_eigen {p : space K} {u : Axes K}
    (hc : u.Centered p) (hfix : f p = p) (hv : EigenInput f u d) :
    InvariantCurve f ∨ (∃ q : space K, IsClosed {q} ∧ Pencil f q d) ∨ LinearDirection g := by
  by_cases h : InvariantCurve f
  · exact Or.inl h
  obtain ⟨T⟩ := preserved_of_eigen g hf hc hfix hd hp hv h
  exact Or.inr (preserved_directions g hf hd hp T)

end DML.ProjectivePlane
