import ValuationTreeOrbit
import DivisorialRigidity
import DivisorialEigen
import FiniteChartTest
import ChartCriterion
import PlaneUniformityDML

/-!
# Eigenvaluation Rigidity and Sharp Reduction of `DML.ProjectivePlane.EigenValuationExistence` (§8.2)

This module proves the unconditional rigidity half of §8.2 (`lem:eigen`, `main.tex`, lines
1383–1471) and reduces `DML.ProjectivePlane.EigenValuationExistence` (`PlaneUniformityDML.lean`,
lines 215–226) to the single remaining Favre–Jonsson [FJ07, Theorem 4.2] fixed-point existence
statement `ExistsQuasimonomialEigenvaluation`:

1. `push_fixed_apply_smul`: when `m_z.map φ ≤ m_z^2`, a fixed point `v ∈ V₁` of `pushProper φ`
   with `attractionReal φ v = d` satisfies `v (φ r) = d • v r` for all `r ∈ (space K).Os z`.
2. `finiteChartTest_of_divisorial_eigen`, `finiteChartTest_of_divisorial_fixed`,
   `finiteChartTest_of_quasimonomial_eigen`, `finiteChartTest_of_quasimonomial_fixed`:
   unconditional rigidity for both divisorial and irrational monomial eigenvaluations (with and
   without the stalk superattraction hypothesis `m_z.map φ ≤ m_z^2`).
3. `ExistsQuasimonomialEigenvaluation`: isolates the single remaining Favre–Jonsson [FJ07,
   Theorem 4.2] existence hypothesis of a quasimonomial eigenvaluation `v ∈ V₁` of `g_•` with
   `v ∘ φ = d • v` (under the exact hypotheses of `EigenValuationExistence`, without requiring the
   stronger superattraction condition `localIdeal g z 1 ≤ m_z^2`).
4. `eigenValuationExistence_of_quasimonomial_fixed`: discharges
   `DML.ProjectivePlane.EigenValuationExistence` unconditionally (with `n = 1`) from
   `ExistsQuasimonomialEigenvaluation`.
-/

noncomputable section

namespace DML.ValuationTree

open AlgebraicGeometry CategoryTheory Set IsLocalRing Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.ProjectivePlane DML.Ramification DML.Eigen
open scoped ENat

attribute [local instance] integral

/-! ## Part 1: Quasimonomial eigenvaluation implies `FiniteChartTest g u d` -/

section QuasimonomialFixedPoint

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

/-- A proper centered valuation `v ∈ V₁` is **divisorial** on a finite `ChartPath` if it agrees
on `(space K).Os z` with a positive real scalar multiple of some `DivisorChart K W a b`
connected to `u.coords` by a `ChartPath`. -/
def IsDivisorialVal (u : Axes K) (z : space K) {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁) : Prop :=
  ∃ (W : AddValuation (space K).Fn (WithTop ℤ)) (a b : (space K).Fn) (s : ℝ),
    ∃ hs : 0 < s,
    DivisorChart K W a b ∧
    ChartPath K a b (u.coords 0) (u.coords 1) ∧
    ∀ r : (space K).Os z,
      v.1 r = intScaleTop s hs (W ((space K).toFn z r))

/-- A proper centered valuation `v ∈ V₁` is **irrational quasimonomial** on a finite `ChartPath`
if there exist `a₀, a₁ : (space K).Os z` connected to `u.coords` by a `ChartPath` with positive
irrational-ratio values `v a₀ = α`, `v a₁ = γ`. -/
def IsIrrationalVal (u : Axes K) (z : space K) {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁) : Prop :=
  ∃ (a₀ a₁ : (space K).Os z) (α γ : ℝ),
    0 < α ∧ 0 < γ ∧
    Irrational (α / γ) ∧
    ChartPath K ((space K).toFn z a₀) ((space K).toFn z a₁) (u.coords 0) (u.coords 1) ∧
    v.1 a₀ = (α : WithTop ℝ) ∧
    v.1 a₁ = (γ : WithTop ℝ)

/-- A proper centered valuation `v ∈ V₁` is **quasimonomial** if it is either divisorial or
irrational monomial on a finite `ChartPath`. -/
def IsQuasimonomialVal (u : Axes K) (z : space K) {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁) : Prop :=
  IsDivisorialVal u z v ∨ IsIrrationalVal u z v

/-- Under `m_z.map φ ≤ m_z^2`, a fixed point `v ∈ V₁` of `pushProper φ` with `attractionReal = d`
satisfies the eigenvaluation scaling identity `v (φ r) = d • v r` for every `r : R`. -/
theorem push_fixed_apply_smul {R : Type*} [CommRing R] [IsLocalRing R] {x₀ x₁ : R}
    (φ : R →+* R) (hφ : Function.Injective φ)
    (hm : maximalIdeal R = Ideal.span ({x₀, x₁} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x₀ ≠ 0) (hφy : φ x₁ ≠ 0)
    {d : ℕ} (hd : 0 < d)
    (v : ProperCenteredVal R x₀ x₁)
    (hfix : pushProper φ hφ x₀ x₁ hm h2 hφx hφy v = v)
    (hc : attractionReal φ x₀ x₁ hm h2 hφx hφy v = (d : ℝ))
    (r : R) :
    v.1 (φ r) = d • v.1 r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hval : WithTop.map ((d : ℝ)⁻¹ * ·) (v.1 (φ r)) = v.1 r := by
    have h1 : pushVal φ x₀ x₁ hm h2 hφx hφy v r = v.1 r :=
      congrArg (fun w : ProperCenteredVal R x₀ x₁ => w.1 r) hfix
    rwa [pushVal_apply, hc] at h1
  have hnsmul : ∀ (n : ℕ) (x : ℝ), n • (x : WithTop ℝ) = (((n : ℝ) * x : ℝ) : WithTop ℝ) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ih, ← WithTop.coe_add]
      congr 1
      push_cast
      ring
  have hcancel : ∀ t : WithTop ℝ, d • WithTop.map ((d : ℝ)⁻¹ * ·) t = t := by
    intro t
    cases t with
    | top =>
      have htop : ∀ m : ℕ, 0 < m → m • (⊤ : WithTop ℝ) = ⊤ := by
        intro m hm
        induction m with
        | zero => exact absurd hm (Nat.lt_irrefl 0)
        | succ m ih =>
          cases m with
          | zero => simp
          | succ m => rw [succ_nsmul, ih (Nat.succ_pos m), top_add]
      simp only [WithTop.map_top, htop d hd]
    | coe u =>
      rw [WithTop.map_coe, hnsmul, WithTop.coe_inj]
      field_simp [hd_pos.ne']
  calc v.1 (φ r) = d • WithTop.map ((d : ℝ)⁻¹ * ·) (v.1 (φ r)) := (hcancel _).symm
    _ = d • v.1 r := congrArg (d • ·) hval

/-- **Divisorial eigenvaluation rigidity (general)**: any divisorial valuation `v ∈ V₁` with
`v (φ r) = d • v r` yields `FiniteChartTest g u d` (no superattraction hypothesis needed). -/
theorem finiteChartTest_of_divisorial_eigen
    {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} {u : Axes K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (hdiv : IsDivisorialVal u z v)
    (heig : ∀ r : (space K).Os z, v.1 (fixedStalk g hfix r) = d • v.1 r) :
    FiniteChartTest g u d := by
  obtain ⟨W, a, b, s, hs, E, path, hval⟩ := hdiv
  have hle : ∀ r : (space K).Os z,
      d • W ((space K).toFn z r) ≤ W (g.mapFn ((space K).toFn z r)) := by
    intro r
    have h1 := heig r
    rw [hval (fixedStalk g hfix r), hval r, fixedStalk_toFn g hfix r] at h1
    exact (intScaleTop_strictMono hs).le_iff_le.mp
      (by rw [intScaleTop_nsmul s hs d]; exact le_of_eq h1.symm)
  have heig_fn : ∀ r : (space K).Fn, W (g.mapFn r) = d • W r :=
    divisorial_rigidity hg hd hp hu hcl hfix E path hle
  exact (eigen_iff_finite_test hg hd hp hu hcl hfix).mp
    (Or.inl ⟨W, a, b, E.hy, E.direction, path, heig_fn⟩)

/-- **Divisorial eigenvaluation rigidity**: any divisorial fixed point `v ∈ V₁` of `g_•` with
`c(g, v) = d` yields `FiniteChartTest g u d`. -/
theorem finiteChartTest_of_divisorial_fixed
    {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} {u : Axes K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    {x₀ x₁ : (space K).Os z}
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (h2 : (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) ≤ maximalIdeal ((space K).Os z) ^ 2)
    (hφx : fixedStalk g hfix x₀ ≠ 0) (hφy : fixedStalk g hfix x₁ ≠ 0)
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (hdiv : IsDivisorialVal u z v)
    (hfix_v : pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy v = v)
    (hc : attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy v = (d : ℝ)) :
    FiniteChartTest g u d :=
  finiteChartTest_of_divisorial_eigen hg hd hp hu hcl hfix v hdiv
    (push_fixed_apply_smul (fixedStalk g hfix) (fixedStalk_injective hfix) hm h2 hφx hφy
      (by omega) v hfix_v hc)

/-- **Quasimonomial eigenvaluation rigidity (general)**: any quasimonomial (divisorial or
irrational) valuation `v ∈ V₁` with `v (φ r) = d • v r` yields `FiniteChartTest g u d`
(no superattraction hypothesis needed). -/
theorem finiteChartTest_of_quasimonomial_eigen
    {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} {u : Axes K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    {x₀ x₁ : (space K).Os z}
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (hqm : IsQuasimonomialVal u z v)
    (heig : ∀ r : (space K).Os z, v.1 (fixedStalk g hfix r) = d • v.1 r) :
    FiniteChartTest g u d := by
  rcases hqm with hdiv | hirr
  · exact finiteChartTest_of_divisorial_eigen hg hd hp hu hcl hfix v hdiv heig
  · exact (eigen_iff_finite_test hg hd hp hu hcl hfix).mp (by
      rcases hirr with ⟨a₀, a₁, α, γ, hα, hγ, hi, path₀, hv₀, hv₁⟩
      refine Or.inr ⟨toAddValuation v, ![(space K).toFn z a₀, (space K).toFn z a₁], α, γ, path₀,
        toAddValuation_trivialOn hu hcl v, hα, hγ, hi,
        by simpa using (toAddValuation_apply_stalk v a₀).trans hv₀,
        by simpa using (toAddValuation_apply_stalk v a₁).trans hv₁, fun i => ?_⟩
      fin_cases i
      · change toAddValuation v (g.mapFn ((space K).toFn z a₀)) = d • toAddValuation v ((space K).toFn z a₀)
        rw [← fixedStalk_toFn g hfix a₀, toAddValuation_apply_stalk, toAddValuation_apply_stalk]
        exact heig a₀
      · change toAddValuation v (g.mapFn ((space K).toFn z a₁)) = d • toAddValuation v ((space K).toFn z a₁)
        rw [← fixedStalk_toFn g hfix a₁, toAddValuation_apply_stalk, toAddValuation_apply_stalk]
        exact heig a₁)

/-- **Quasimonomial eigenvaluation rigidity**: any quasimonomial (divisorial or irrational) fixed
point `v ∈ V₁` of `g_•` with `c(g, v) = d` yields `FiniteChartTest g u d`. -/
theorem finiteChartTest_of_quasimonomial_fixed
    {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} {u : Axes K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    {x₀ x₁ : (space K).Os z}
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (h2 : (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) ≤ maximalIdeal ((space K).Os z) ^ 2)
    (hφx : fixedStalk g hfix x₀ ≠ 0) (hφy : fixedStalk g hfix x₁ ≠ 0)
    (v : ProperCenteredVal ((space K).Os z) x₀ x₁)
    (hqm : IsQuasimonomialVal u z v)
    (hfix_v : pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy v = v)
    (hc : attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy v = (d : ℝ)) :
    FiniteChartTest g u d :=
  finiteChartTest_of_quasimonomial_eigen hg hd hp hu hcl hfix v hqm
    (push_fixed_apply_smul (fixedStalk g hfix) (fixedStalk_injective hfix) hm h2 hφx hφy
      (by omega) v hfix_v hc)

end QuasimonomialFixedPoint

/-! ## Part 2: Sharp reduction of `DML.ProjectivePlane.EigenValuationExistence` -/

/-- **Exact remaining Favre–Jonsson [FJ07, Theorem 4.2] fixed-point existence hypothesis**:
for any finite dominant polarized endomorphism `g : space K ⟶ space K` of degree `d > 2` with
`g z = z`, `MaximalAttraction g z d`, `localIdeal g z 2 ≤ m_z^2`, and `¬ InvariantCurve g` (the
exact hypotheses of `DML.ProjectivePlane.EigenValuationExistence`), there exists a quasimonomial
valuation `v ∈ V₁` satisfying `v ∘ φ = d • v` on `(space K).Os z`. -/
def ExistsQuasimonomialEigenvaluation : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (g : space K ⟶ space K) [IsFinite g] [IsDominant g]
    (_hg : g ≫ base K = base K) {d : ℕ} (_hd : 2 < d)
    (_hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} {u : Axes K} (_hu : u.Centered z) (_hcl : IsClosed {z}) (hfix : g z = z)
    (_hmax : MaximalAttraction g z d)
    (_h2 : localIdeal g z 2 ≤ maximalIdeal ((space K).Os z) ^ 2),
    ¬ InvariantCurve g →
    ∃ (x₀ x₁ : (space K).Os z) (v : ProperCenteredVal ((space K).Os z) x₀ x₁),
      IsQuasimonomialVal u z v ∧
      ∀ r : (space K).Os z, v.1 (fixedStalk g hfix r) = d • v.1 r

/-- **Sharp discharge of `DML.ProjectivePlane.EigenValuationExistence`**:
given Favre–Jonsson [FJ07, Theorem 4.2] existence of a quasimonomial eigenvaluation `v ∈ V₁` of
`g_•` with `v ∘ φ = d • v`, `DML.ProjectivePlane.EigenValuationExistence` follows unconditionally
(with `n = 1`, without needing any extra `localIdeal g z 1 ≤ m_z^2` hypothesis). -/
theorem eigenValuationExistence_of_quasimonomial_fixed
    (hFJ : ExistsQuasimonomialEigenvaluation) :
    DML.ProjectivePlane.EigenValuationExistence := by
  intro K _ _ _ g _ _ hg d hd hp z hcl hfix _ hmax h2 hinv
  obtain ⟨u, hu⟩ := Axes.exists_centered z hcl
  obtain ⟨x₀, x₁, v, hqm, heig⟩ := hFJ K g hg hd hp hu hcl hfix hmax h2 hinv
  have htest : FiniteChartTest g u d :=
    finiteChartTest_of_quasimonomial_eigen hg (by omega) hp hu hcl hfix v hqm heig
  refine ⟨1, u, Nat.one_pos, hu, ?_⟩
  simpa [morphismIterate] using htest

end DML.ValuationTree
