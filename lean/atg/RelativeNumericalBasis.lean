import RelativeNumericalSpan
import PointedRelativePicardCyclic
import IntersectionProjectionFormula
import NumericFinitePull

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Numeric

variable {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1) (p : X ⟶ B)

omit [AlgebraicGeometry.IsIntegral X] [Smooth π] dim in
include π ρ hρ p in
theorem relative_weight_coordinates {S : X.Line} (y : B) (hy : IsClosed {y})
    (L : X.Line) {m : ℤ} {N : B.Line} (hL : (S^m * p.lineMap N).Isomorphic L) :
    ∀ z : X, Order.height z = 1 →
      weight L z = m * weight S z + degree N *
        weight (p.lineMap (cartierLine (incl y).ker)) z := by
  intro z hz
  exact relative_numerical_span π ρ hρ p hy m N hL hz

theorem intersection_mul_left (L M N : X.Line) :
    intersection π dim (L*M) N = intersection π dim L N + intersection π dim M N := by
  rw [intersection_comm π dim (L*M) N, intersection_mul,
    intersection_comm π dim N L, intersection_comm π dim N M]

theorem intersection_zpow_left (L M : X.Line) (n : ℤ) :
    intersection π dim (L^n) M = n * intersection π dim L M := by
  rw [intersection_comm π dim (L^n) M, intersection_zpow, intersection_comm π dim M L]

theorem intersection_square_coordinates (S F : X.Line) (hSF : intersection π dim S F = 1)
    (hFF : intersection π dim F F = 0) (m n : ℤ) :
    intersection π dim (S^m * F^n) (S^m * F^n) =
      m^2 * intersection π dim S S + 2*m*n := by
  rw [intersection_mul_left, intersection_mul, intersection_mul,
    intersection_zpow_left, intersection_zpow_left, intersection_zpow,
    intersection_zpow, intersection_zpow, intersection_zpow,
    intersection_zpow_left, intersection_zpow_left,
    intersection_comm π dim F S, hSF, hFF]
  ring

set_option backward.isDefEq.respectTransparency false in
include π ρ hρ in
theorem intersection_pulled_degree (y : B) (hy : IsClosed {y}) (N : B.Line) (T : X.Line) :
    intersection π dim (p.lineMap N) T = degree N *
      intersection π dim (p.lineMap (cartierLine (incl y).ker)) T := by
  let F := p.lineMap (cartierLine (incl y).ker)
  calc
    _ = intersection π dim T (p.lineMap N) := intersection_comm π dim _ _
    _ = intersection π dim T (F^(degree N)) := by
      apply intersection_numeric π dim
      intro x hx
      rw [weight_zpow_prime π hx, pulled_degree_multiple π ρ hρ p hy N hx]
    _ = degree N * intersection π dim T F := intersection_zpow π dim T F _
    _ = _ := by rw [intersection_comm π dim T F]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
include dim hρ in
theorem relative_intersection_coordinates [IsDominant p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (y : B) (hy : IsClosed {y})
    [AlgebraicGeometry.IsIntegral (Limits.pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (Limits.pullback p (incl y) : Scheme) = 1)
    {z : X} (hz : Order.height z = 1) (hz' : p z = y)
    {L : X.Line} (m : ℤ) (N : B.Line)
    (hL : ((primeLine x)^m * p.lineMap N).Isomorphic L) :
    let S := primeLine x
    let F := p.lineMap (cartierLine (incl y).ker)
    intersection π dim L L = m^2 * intersection π dim S S + 2*m*degree N ∧
    intersection π dim L F = m ∧
    intersection π dim L S = m * intersection π dim S S + degree N := by
  classical
  dsimp only
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  change intersection π dim L L = _ ∧ _
  have hSF : intersection π dim S F = 1 :=
    fibre_section_intersection π dim ρ hρ (dim_curve hρ) p
      hp s hs hx hr y hy
  have hF : F.Isomorphic (primeLine z) :=
    vertical_prime_over_point π ρ hρ (dim_curve hρ) (rank_two π dim) dim
      p y hy dy hz hz'
  have hFF : intersection π dim F F = 0 := by
    rw [intersection_iso_left π dim hF]
    exact fibre_fibre_intersection π dim ρ p hz y (vertical_constant p hy hz') _
  have hA (T : X.Line) : intersection π dim L T =
      m * intersection π dim S T + degree N * intersection π dim F T := by
    rw [← intersection_iso_left π dim hL, intersection_mul_left,
      intersection_zpow_left, intersection_pulled_degree π dim ρ hρ p y hy N T]
  have hLS : intersection π dim L S =
      m * intersection π dim S S + degree N := by
    rw [hA S, intersection_comm π dim F S, hSF, mul_one]
  have hLF : intersection π dim L F = m := by
    rw [hA F, hSF, hFF, mul_one, mul_zero, add_zero]
  refine ⟨?_,hLF,hLS⟩
  rw [hA L, intersection_comm π dim S L, intersection_comm π dim F L, hLS, hLF]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
omit [AlgebraicGeometry.IsIntegral X] [Smooth π] in
include π ρ hρ in
theorem relative_prime_coordinates {S : X.Line} (y : B) (hy : IsClosed {y})
    (hgen : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line), (S^m * p.lineMap N).Isomorphic L)
    (v : PrimeNOne X) :
    ∃ a b : ℝ, v.val = a • primeDegree S + b • primeDegree (p.lineMap (cartierLine (incl y).ker)) := by
  classical
  let F := p.lineMap (cartierLine (incl y).ker)
  have hspan : PrimeNOne X ≤ Submodule.span ℝ {primeDegree S, primeDegree F} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨L,rfl⟩
    obtain ⟨m,N,hL⟩ := hgen L
    apply Submodule.mem_span_pair.mpr
    refine ⟨(m : ℝ), (degree N : ℝ), ?_⟩
    funext x
    have hh := relative_numerical_span π ρ hρ p hy m N hL x.property
    change (m : ℝ) * (weight S x.val : ℝ) + (degree N : ℝ) * (weight F x.val : ℝ) =
      (weight L x.val : ℝ)
    exact_mod_cast hh.symm
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (hspan v.property)
  exact ⟨a,b,hab.symm⟩

theorem prime_coordinates_unique {X : Scheme.{0}} (S F : X.Line)
    (x z : PrimePoint X)
    (hzS : weight S z.val = 1) (hzF : weight F z.val = 0) (hxF : weight F x.val = 1)
    {a b c d : ℝ}
    (h : a • primeDegree S + b • primeDegree F = c • primeDegree S + d • primeDegree F) :
    a = c ∧ b = d := by
  have hz := congrFun h z
  change a * (weight S z.val : ℝ) + b * (weight F z.val : ℝ) =
    c * (weight S z.val : ℝ) + d * (weight F z.val : ℝ) at hz
  rw [hzS, hzF, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
    mul_one, mul_zero, add_zero] at hz
  refine ⟨hz,?_⟩
  subst c
  have hx := congrFun h x
  change a * (weight S x.val : ℝ) + b * (weight F x.val : ℝ) =
    a * (weight S x.val : ℝ) + d * (weight F x.val : ℝ) at hx
  rw [hxF, Int.cast_one, mul_one, mul_one] at hx
  linarith

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
include dim hρ in
theorem relative_prime_basis [IsDominant p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (y : B) (hy : IsClosed {y})
    [AlgebraicGeometry.IsIntegral (Limits.pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (Limits.pullback p (incl y) : Scheme) = 1)
    {z : X} (hz : Order.height z = 1) (hz' : p z = y)
    (hgen : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L) (v : PrimeNOne X) :
    let S := primeLine x
    let F := p.lineMap (cartierLine (incl y).ker)
    ∃! ab : ℝ × ℝ, v.val = ab.1 • primeDegree S + ab.2 • primeDegree F := by
  classical
  dsimp only
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  have hSF : intersection π dim S F = 1 :=
    fibre_section_intersection π dim ρ hρ (dim_curve hρ) p hp s hs hx hr y hy
  have hF : F.Isomorphic (primeLine z) :=
    vertical_prime_over_point π ρ hρ (dim_curve hρ) (rank_two π dim) dim p y hy dy hz hz'
  have hFF : intersection π dim F F = 0 := by
    rw [intersection_iso_left π dim hF]
    exact fibre_fibre_intersection π dim ρ p hz y (vertical_constant p hy hz') _
  have hzs : weight S z = 1 := by
    rw [← intersection_prime π dim hz S, ← intersection_iso_left π dim hF,
      intersection_comm π dim F S, hSF]
  have hzf : weight F z = 0 := by
    rw [← intersection_prime π dim hz F, ← intersection_iso_left π dim hF, hFF]
  have hxf : weight F x = 1 := by
    rw [← intersection_prime π dim hx F]
    exact hSF
  obtain ⟨a,b,hab⟩ := relative_prime_coordinates π ρ hρ p y hy hgen v
  refine ⟨(a,b),hab,?_⟩
  intro q hq
  obtain ⟨ha,hb⟩ := prime_coordinates_unique S F ⟨x,hx⟩ ⟨z,hz⟩ hzs hzf hxf
    (hq.symm.trans hab)
  exact Prod.ext ha hb

end DML.Ramification
