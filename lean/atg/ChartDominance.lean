module

public import TerminalJet
public import DivisorialRigidity

/-! Testing the two rational coordinates on a finite sequence of
translated charts suffices. No eigenrelation on other functions is
assumed. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

theorem ChartPath.polynomial {K F : Type} [Field K] [Field F] [Algebra K F]
    {x y a b : F} (path : ChartPath K x y a b) (P : Poly K) :
    ∃ Q : Poly K, aeval ![a,b] P = aeval ![x,y] Q := by
  induction path generalizing P with
  | start => exact ⟨P,rfl⟩
  | @left u w c _ ih =>
    let g : Fin 2 → Poly K := ![X 0,X 0 * (X 1 + C c)]
    have he : (fun i => aeval ![u,w] (g i)) = ![u,u*(w+algebraMap K F c)] := by
      funext i; fin_cases i <;> simp [g]
    obtain ⟨Q,hQ⟩ := ih (aeval g P)
    exact ⟨Q,by rw [← hQ,aeval_eq_bind₁ g,aeval_bind₁,he]⟩
  | @right u w c _ ih =>
    let g : Fin 2 → Poly K := ![(X 0 + C c) * X 1,X 1]
    have he : (fun i => aeval ![u,w] (g i)) = ![(u+algebraMap K F c)*w,w] := by
      funext i; fin_cases i <;> simp [g]
    obtain ⟨Q,hQ⟩ := ih (aeval g P)
    exact ⟨Q,by rw [← hQ,aeval_eq_bind₁ g,aeval_bind₁,he]⟩

end DML.Eigen

namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K} {W : AddValuation (space K).Fn (WithTop ℤ)}
    {x y : (space K).Fn}
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K)
    (hc : u.Centered p) (hcl : IsClosed {p}) (hfix : f p = p)
    (E : DivisorChart K W x y) (path : ChartPath K x y (u.coords 0) (u.coords 1))
    (hx : ↑(d:ℤ) ≤ W (f.mapFn x)) (hy : ↑(d:ℤ) ≤ W (f.mapFn y))
include hf hc hcl hfix E path hx hy

theorem dominates_stalk (a : (space K).Os p) :
    d • W ((space K).toFn p a) ≤ W (f.mapFn ((space K).toFn p a)) := by
  obtain ⟨P,Q,hQ,he,_⟩ := Axes.stalk_fraction hc hcl a
  have hg : W (aeval u.coords Q) = 0 :=
    constant_value E.trivial (chart_cost E path).1 Q hQ
  have hfg : W (f.mapFn (aeval u.coords Q)) = 0 := by
    let _ := ((base K).spOs p).toAlgebra
    obtain ⟨z,hz,_⟩ := Axes.stalk_coordinates hc
    have e (A : Poly K) : (space K).toFn p (aeval z A) = aeval u.coords A := by
      induction A using MvPolynomial.induction_on with
      | C c => rw [aeval_C,aeval_C]; exact (base K).toFn_spOs p c
      | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
      | mul_X a i ha => rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,ha,hz]
    rw [← e,← fixedStalk_toFn f hfix,← (value_germ hc hcl E path _).2]
    exact ((Axes.germ_polynomial_unit hc hcl _ _ (e Q)).mpr hQ).map _
  rw [he,map_div₀ f.mapFn,W.map_div,W.map_div,hg,hfg,sub_zero,sub_zero]
  obtain ⟨A,hA⟩ := path.polynomial P
  rw [show ![u.coords 0,u.coords 1] = u.coords by funext i; fin_cases i <;> rfl] at hA
  rw [hA]
  exact E.jet_dominates (fieldPull f hf) hx hy A

theorem two_coordinate_eigen [IsFinite f] (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    ∀ r : (space K).Fn, W (f.mapFn r) = d • W r :=
  divisorial_rigidity hf hd hp hc hcl hfix E path
    (dominates_stalk hf hc hcl hfix E path hx hy)

end DML.ProjectivePlane
