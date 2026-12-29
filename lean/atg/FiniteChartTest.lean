module

public import ExceptionalInjection
public import ExceptionalConstruction

/-! The test is expressed entirely in rational functions and
polynomials. It does not quantify over valuations. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K}

theorem exists_chart_divisor {x y : (space K).Fn}
    (path : ChartPath K x y (u.coords 0) (u.coords 1)) :
    ∃ W : AddValuation (space K).Fn (WithTop ℤ), DivisorChart K W x y := by
  obtain ⟨hy,hi⟩ := exceptional_injection path
  exact divisor_of_injection hy (adjoin_along_path path u.coords_adjoin) hi

def FiniteChartTest (f : space K ⟶ space K) [IsDominant f] (u : Axes K) (d : ℕ) : Prop :=
  ∃ x y : (space K).Fn, ChartPath K x y (u.coords 0) (u.coords 1) ∧
    FractionTest K x y (f.mapFn x) d ∧ FractionTest K x y (f.mapFn y) d

variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ}

theorem chart_test_iff : ChartTest f u d ↔ FiniteChartTest f u d := by
  constructor
  · rintro ⟨W,x,y,E,path,hx,hy⟩
    have hnx : x ≠ 0 := W.ne_top_iff.mp (by rw [E.first]; exact WithTop.coe_ne_top)
    exact ⟨x,y,path,(E.fraction_iff ((map_ne_zero f.mapFn).mpr hnx) d).mpr hx,
      (E.fraction_iff ((map_ne_zero f.mapFn).mpr E.parameter_ne) d).mpr hy⟩
  rintro ⟨x,y,path,hx,hy⟩
  obtain ⟨W,E⟩ := exists_chart_divisor path
  have hnx : x ≠ 0 := W.ne_top_iff.mp (by rw [E.first]; exact WithTop.coe_ne_top)
  exact ⟨W,x,y,E,path,(E.fraction_iff ((map_ne_zero f.mapFn).mpr hnx) d).mp hx,
    (E.fraction_iff ((map_ne_zero f.mapFn).mpr E.parameter_ne) d).mp hy⟩

theorem eigen_iff_finite_test [IsFinite f] (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hc : u.Centered p) (hcl : IsClosed {p}) (hfix : f p = p) :
    EigenInput f u d ↔ FiniteChartTest f u d :=
  (eigen_iff_chart hf hd hp hc hcl hfix).trans chart_test_iff

end DML.ProjectivePlane
