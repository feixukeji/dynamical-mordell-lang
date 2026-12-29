module

public import ChartDominance

/-! The two branches of the valuation input are equivalent to two
weak inequalities in a single translated divisorial chart. -/
@[expose] public noncomputable section
namespace DML.Eigen
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ChartPath.concat {x y a b s t : F}
    (p : ChartPath K x y a b) (q : ChartPath K a b s t) : ChartPath K x y s t := by
  induction q with
  | start => exact p
  | left c _ ih => exact .left c ih
  | right c _ ih => exact .right c ih

theorem BlowPath.to_chart {V : AddValuation F (WithTop ℤ)} {a b : F × F}
    (h : BlowPath V a b) : ChartPath K b.1 b.2 a.1 a.2 := by
  induction h with
  | refl => exact .start
  | tail _ h ih =>
    refine ChartPath.concat ?_ ih
    cases h with
    | first x y _ h =>
      have hn : x ≠ 0 := V.ne_top_iff.mp (ne_top_of_lt h)
      simpa [hn,mul_div_cancel₀] using (ChartPath.left (0:K) (ChartPath.start (r := x) (t := y/x)))
    | second x y _ h =>
      have hn : y ≠ 0 := V.ne_top_iff.mp (ne_top_of_lt h)
      simpa [hn] using (ChartPath.right (0:K) (ChartPath.start (r := x/y) (t := y)))

end DML.Eigen

namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K}
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ}

def ChartTest (f : space K ⟶ space K) [IsDominant f] (u : Axes K) (d : ℕ) : Prop :=
  ∃ (W : AddValuation (space K).Fn (WithTop ℤ)) (x y : (space K).Fn),
    DivisorChart K W x y ∧ ChartPath K x y (u.coords 0) (u.coords 1) ∧
    ↑(d:ℤ) ≤ W (f.mapFn x) ∧ ↑(d:ℤ) ≤ W (f.mapFn y)

omit [CharZero K] in
theorem chart_of_eigen (hf : f ≫ base K = base K) (hd : 0 < d)
    (hv : EigenInput f u d) : ChartTest f u d := by
  rcases hv with ⟨W,x,y,hy,hr,path,he⟩|⟨v,z,a,b,path,ht,ha,hb,hi,h₀,h₁,hs⟩
  · have E : DivisorChart K W x y := ⟨adjoin_along_path path u.coords_adjoin,hy,hr⟩
    have hx : W x = 1 := by
      have h : W (x/y * y) = 1 := by rw [W.map_mul,E.parameter_value,hy,zero_add]
      rwa [div_mul_cancel₀ _ E.parameter_ne] at h
    exact ⟨W,x,y,E,path,by simp [he,hx],by simp [he,hy]⟩
  obtain ⟨M⟩ := irrational_eigen z (adjoin_along_path path u.coords_adjoin)
    (fieldPull f hf) hd v ht ha hb hi h₀ h₁ hs
  refine ⟨M.W,M.x,M.y,⟨M.gen,M.hy,M.direction⟩,
    ChartPath.concat (BlowPath.to_chart M.path) path,?_,?_⟩
  · change _ ≤ M.W (fieldPull f hf M.x)
    simp [M.eigen,M.hx]
  · change _ ≤ M.W (fieldPull f hf M.y)
    simp [M.eigen,M.hy]

theorem eigen_iff_chart [IsFinite f] (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hc : u.Centered p) (hcl : IsClosed {p}) (hfix : f p = p) :
    EigenInput f u d ↔ ChartTest f u d := by
  refine ⟨chart_of_eigen hf (by omega),?_⟩
  rintro ⟨W,x,y,E,path,hx,hy⟩
  exact Or.inl ⟨W,x,y,E.hy,E.direction,path,two_coordinate_eigen hf hc hcl hfix E path hx hy hd hp⟩

end DML.ProjectivePlane
