import InvariantLineChart
import QuadraticUniform

/-! The discrete valuation in Lemma 8.2 for quadratic maps and
for arbitrary degrees with an invariant line through the centre.
The eigenidentity holds on the whole function field. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Eigen
variable [IsDominant f] {W : AddValuation (space K).Fn (WithTop ℤ)}
    {x y : (space K).Fn}
variable [IsFinite f] (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    {u : Axes K} (hu : u.Centered p)

def DivisorialInput (f : space K ⟶ space K) [IsDominant f] (u : Axes K) (d : ℕ) : Prop :=
  ∃ (V : AddValuation (space K).Fn (WithTop ℤ)) (a b : (space K).Fn),
    DivisorChart K V a b ∧ ChartPath K a b (u.coords 0) (u.coords 1) ∧
    ∀ r : (space K).Fn, V (f.mapFn r) = d • V r

omit [IsFinite f] [IsAlgClosed K] [CharZero K] in
theorem DivisorialInput.to_eigen (h : DivisorialInput f u d) : EigenInput f u d := by
  obtain ⟨V,a,b,E,hp,he⟩ := h
  exact Or.inl ⟨V,a,b,E.hy,E.direction,hp,he⟩

include hf hd hp hc hs hu

theorem chart_divisorial (h : ChartTest f u d) : DivisorialInput f u d := by
  obtain ⟨V,a,b,E,hp',ha,hb⟩ := h
  exact ⟨V,a,b,E,hp',two_coordinate_eigen hf hu hc (hs.ge (mem_singleton _))
    E hp' ha hb hd hp⟩

theorem invariant_line_eigenvaluation (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hpl : p ∈ l.carrier) : DivisorialInput f u d :=
  chart_divisorial hf hd hp hc hs hu (invariant_line_chart hf hd hp hl hpl hc hs hu)

omit hd hp in
theorem quadratic_eigenvaluation
    (hp₂ : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (hm : MaximalAttraction f p 2) : DivisorialInput f u 2 := by
  have hfix : f p = p := hs.ge (mem_singleton _)
  have hd' := (by decide : 1 < (2:ℕ))
  rcases quadratic_maximal f hf hc hs hp₂ hm with hpen | ⟨m,hpm,hmi⟩
  · exact chart_divisorial hf hd' hp₂ hc hs hu
      (chart_of_full hu hc hfix ((pencil_iff_full f hf hd' hp₂ hc).mp hpen).2)
  exact invariant_line_eigenvaluation hf hd' hp₂ hc hs hu m hmi hpm

omit hd hp in
theorem quadratic_divisor
    (hp₂ : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (hm : MaximalAttraction f p 2) :
    ∃ (V : AddValuation (space K).Fn (WithTop ℤ)) (a b : (space K).Fn),
      DivisorChart K V a b ∧ ChartPath K a b (u.coords 0) (u.coords 1) ∧
      ∀ r : (space K).Fn, V (f.mapFn r) = 2 • V r :=
  quadratic_eigenvaluation hf hc hs hu hp₂ hm

end DML.ProjectivePlane
