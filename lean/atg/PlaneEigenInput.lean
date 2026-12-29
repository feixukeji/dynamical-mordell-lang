module

public import AxisGeneration
public import PowerSupport
public import ExceptionalSeed

/-! The actual plane map supplies its own polynomials and degree
bounds. The remaining valuation input concerns its function field
and the changes of coordinates over the fixed point. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ}
    {p : space K} {u : Axes K}

/-- The two valuation charts from Lemma 8.2. -/
def EigenInput (f : space K ⟶ space K) [IsDominant f] (u : Axes K) (d : ℕ) : Prop :=
  (∃ (W : AddValuation (space K).Fn (WithTop ℤ)) (x y : (space K).Fn),
    W y = 1 ∧ (∀ P : Polynomial K, P ≠ 0 → W (Polynomial.aeval (x/y) P) = 0) ∧
    ChartPath K x y (u.coords 0) (u.coords 1) ∧
    ∀ r, W (f.mapFn r) = d • W r) ∨
  ∃ (v : AddValuation (space K).Fn (WithTop ℝ)) (z : Fin 2 → (space K).Fn) (α γ : ℝ),
    ChartPath K (z 0) (z 1) (u.coords 0) (u.coords 1) ∧
    TrivialOn K v ∧ 0 < α ∧ 0 < γ ∧ Irrational (α/γ) ∧
    v (z 0) = ↑α ∧ v (z 1) = ↑γ ∧
    ∀ i, v (f.mapFn (z i)) = d • v (z i)

structure Parameter (f : space K ⟶ space K) [IsDominant f] where
  r : (space K).Fn
  transcendental : Transcendental K r
  closed : ∀ t : (space K).Fn, IsAlgebraic (IntermediateField.adjoin K {r}) t →
    t ∈ IntermediateField.adjoin K {r}
  stable : f.mapFn r ∈ IntermediateField.adjoin K {r}

variable [IsAlgClosed K] [CharZero K]
    (hc : u.Centered p) (hf : f ≫ base K = base K) (hfix : f p = p)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hv : EigenInput f u d)

include hc hf hfix hd hp hv

theorem invariant_alternative : InvariantCurve f ∨ Nonempty (Parameter f) := by
  obtain ⟨G⟩ := forms_of_polarization hc f hp
  have hφ (i) : f.mapFn (![u.coords 0,u.coords 1] i) =
      aeval ![u.coords 0,u.coords 1] (G.numerator u i) /
        aeval ![u.coords 0,u.coords 1] (G.denominator u) := by
    rw [show ![u.coords 0,u.coords 1] = u.coords from by funext j; fin_cases j <;> rfl]
    exact G.coordinate_action hc hf i
  have h : CurveOrPencil K (fieldPull f hf) u.coords (G.denominator u) d := by
    rw [← show ![u.coords 0,u.coords 1] = u.coords from by funext j; fin_cases j <;> rfl]
    apply pullback_alternative (base K) f hf hd (G.numerator u) (G.denominator u)
      (G.numerator_degree u) (G.denominator_degree u) (G.denominator_origin hc hfix) hφ
    rcases hv with ⟨W,x,y,hy,hr,hpath,he⟩|⟨v,z,α,γ,hpath,H⟩
    · exact Or.inl ⟨W,x,y,⟨adjoin_along_path hpath u.coords_adjoin,hy,hr⟩,hpath,he⟩
    · exact Or.inr ⟨v,z,α,γ,adjoin_along_path hpath u.coords_adjoin,hpath,H⟩
  rcases h with ⟨P,c,hP,hc',he⟩|⟨r,_,_,A,B,hr,_,_,hcl,_,he⟩
  · exact Or.inl (G.invariant_of_affine_power hc hf (by omega) hP hc' he)
  · exact Or.inr ⟨⟨r,hr,hcl,(IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨A,B,he⟩⟩⟩

end DML.ProjectivePlane
