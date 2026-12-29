import PlaneUniformityDML
import ExceptionalPairing
import WeightSpecialization
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The 2D Valuative Tree `V̄₁`, Algebraic Skewness, and `eq:skew` (§8.2 `lem:eigen`)

This module formalizes the unconditional valuative-tree and skewness machinery of
§8.2 (`main.tex`, lines 1383–1445):

1. **Real-valued valuations `RealVal R` and the compact valuative tree `V̄₁`
   (`CenteredVal R x y`)**: weak topology, Tychonoff compactness (`CenteredVal.isCompact_univ`),
   and the root monomial valuation `exists_root_monomial_val` at any `Axes K`.
2. **Action of a fixed-point germ `g` on `V̄₁`**: attraction rate `attractionReal`,
   normalized pushforward `pushVal` (`g_•`), weak continuity (`continuous_attractionReal`,
   `continuous_pushVal`), cocycle identity (`attractionReal_pow_succ`), and existence of a
   maximal-attraction valuation (`exists_attraction_eq_degree`) under `MaximalAttraction g z d`.
3. **Non-proper / curve valuations have zero volume (`vol_eq_zero_of_exists_top`)**:
   if `∃ h ≠ 0, v h = ⊤`, then `colength v (n : ℝ) ≤ n * L` for all `n`, hence `vol v = 0`.
4. **Valuation ideals, algebraic colength, superadditivity, Fekete volume, and skewness**:
   - `idealGe v t`, `colength v t = Module.length R (R ⧸ idealGe v t)`.
   - `colength_add_ge`: superadditivity `colength v s + colength v t ≤ colength v (s + t)`
     for `1 ≤ s, t`.
   - `colength_skew`: finite-level skewness inequality
     `colength v (c * n) ≤ (d : ℕ∞)^2 * colength (pushVal g x y v) n`.
   - `exists_fekete_volume`: existence of `vol v = lim_{n → ∞} colength v n / n^2 ∈ [0, 1]`.
   - `skewness_volume_ineq` and `skewness_ineq` (`eq:skew`):
     `c(g, v)^2 * vol v ≤ d^2 * vol (g_• v)` and `c(g, v)^2 * skewness (g_• v) ≤ d^2 * skewness v`.
5. **Strict monotonicity of volume/skewness and non-quasimonomial end exclusion**:
   - `vol_strict_anti`: `u ≤ v → u ≠ v → 0 < vol u → vol v < vol u`.
   - `no_increasing_maximal_segment`: `c(g, v) = d → 0 < vol v → v ≤ g_• v → g_• v = v`.
   - `exceptional_skew_bridge`: direct connection to `DML.Eigen.ExceptionalForm.skew`.
6. **Order-preserving fixed-point theorem on compact rooted `ℝ`-trees**
   (`fixed_point_of_order_preserving`).
-/

noncomputable section

namespace DML.ValuationTree

open AlgebraicGeometry CategoryTheory Set IsLocalRing Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.ProjectivePlane DML.Ramification DML.Eigen
open scoped ENat

/-! ## Part 1: Real-valued centered valuations `RealVal R` and compactness of `V̄₁` -/

/-- A nonnegative real-valued valuation on a commutative ring `R`. -/
structure RealVal (R : Type*) [CommRing R] where
  v : AddValuation R (WithTop ℝ)
  nn : ∀ a : R, 0 ≤ v a

namespace RealVal

variable {R : Type*} [CommRing R]

instance : FunLike (RealVal R) R (WithTop ℝ) where
  coe f := f.v
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : RealVal R} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem apply_eq (f : RealVal R) (a : R) : f.v a = f a := rfl

@[simp] theorem map_zero (f : RealVal R) : f 0 = ⊤ := f.v.map_zero
@[simp] theorem map_one (f : RealVal R) : f 1 = 0 := f.v.map_one
theorem map_add (f : RealVal R) (a b : R) : min (f a) (f b) ≤ f (a + b) := f.v.map_add a b
theorem map_mul (f : RealVal R) (a b : R) : f (a * b) = f a + f b := f.v.map_mul a b
theorem map_pow (f : RealVal R) (a : R) (n : ℕ) : f (a ^ n) = n • f a := f.v.map_pow a n
theorem map_mul_eq (f : RealVal R) (a b : R) : f.v (a * b) = f.v a + f.v b := f.v.map_mul a b

/-- Weak topology on `RealVal R`: initial topology induced by all evaluations `f ↦ f a`. -/
instance instTopologicalSpace : TopologicalSpace (RealVal R) :=
  TopologicalSpace.induced (fun (f : RealVal R) (a : R) => f a) Pi.topologicalSpace

theorem continuous_eval (a : R) : Continuous (fun f : RealVal R => f a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem continuous_realVal_iff {X : Type*} [TopologicalSpace X] (F : X → RealVal R) :
    Continuous F ↔ ∀ a : R, Continuous (fun x => F x a) :=
  ⟨fun h a => (continuous_eval a).comp h,
   fun h => continuous_induced_rng.mpr (continuous_pi h)⟩

/-- Pointwise partial order on `RealVal R`. -/
instance instPartialOrder : PartialOrder (RealVal R) where
  le f g := ∀ a : R, f a ≤ g a
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh a := (hfg a).trans (hgh a)
  le_antisymm f g hfg hgf := ext fun a => le_antisymm (hfg a) (hgf a)

/-- The top-support prime ideal `{r : R | v r = ⊤}` of a valuation `v`. -/
def topIdeal (f : RealVal R) : Ideal R where
  carrier := {r : R | f r = ⊤}
  zero_mem' := f.map_zero
  add_mem' {a b} ha hb := by
    have hle : min (f a) (f b) ≤ f (a + b) := f.map_add a b
    rw [ha, hb, min_self] at hle
    exact top_unique hle
  smul_mem' r {a} ha := by
    change f (r * a) = ⊤
    rw [f.map_mul, ha, add_top]

theorem mem_topIdeal_iff (f : RealVal R) (r : R) : r ∈ f.topIdeal ↔ f r = ⊤ := Iff.rfl

theorem topIdeal_isPrime (f : RealVal R) : f.topIdeal.IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ f.topIdeal := htop ▸ Submodule.mem_top
    change f 1 = ⊤ at h1
    rw [f.map_one] at h1
    exact WithTop.zero_ne_top h1
  · intro a b hab
    change f (a * b) = ⊤ at hab
    rw [f.map_mul] at hab
    by_contra h
    push Not at h
    exact WithTop.add_ne_top.mpr h hab

theorem topIdeal_le_maximalIdeal [IsLocalRing R] (f : RealVal R) : f.topIdeal ≤ maximalIdeal R := by
  intro r hr
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨u, rfl⟩ := hu
  have hsum : f (u : R) + f ((u⁻¹ : Rˣ) : R) = 0 := by
    rw [← f.map_mul, Units.mul_inv, f.map_one]
  have hr : f (u : R) = ⊤ := hr
  rw [hr, top_add] at hsum
  exact WithTop.zero_ne_top hsum.symm

/-- Scale a `RealVal R` by a positive real number `c > 0`. -/
def scale (c : ℝ) (hc : 0 < c) (f : RealVal R) : RealVal R :=
  let g : WithTop ℝ →+ WithTop ℝ :=
    { toFun := WithTop.map (c * ·)
      map_zero' := by simp
      map_add' := fun a b => by
        cases a with
        | top => simp
        | coe x =>
          cases b with
          | top => simp
          | coe y =>
            rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe,
              ← WithTop.coe_add, WithTop.coe_inj, mul_add] }
  have hg_mono : Monotone g := fun a b hab => by
    cases a with
    | top =>
      change ⊤ ≤ WithTop.map (c * ·) b
      cases b with
      | top => exact le_rfl
      | coe y => exact absurd hab (by simp)
    | coe x =>
      cases b with
      | top => exact le_top
      | coe y =>
        change WithTop.map (c * ·) (x : WithTop ℝ) ≤ WithTop.map (c * ·) (y : WithTop ℝ)
        rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
        exact mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp hab) hc.le
  { v := f.v.map g rfl hg_mono
    nn := fun a => by
      change 0 ≤ WithTop.map (c * ·) (f.v a)
      rcases lt_or_eq_of_le (f.nn a) with hpos | h0
      · cases hf : f.v a with
        | top => simp
        | coe r =>
          rw [hf] at hpos
          have hr : 0 < r := by exact_mod_cast hpos
          simp only [WithTop.map_coe, ge_iff_le, ← WithTop.coe_zero, WithTop.coe_le_coe]
          exact mul_nonneg hc.le hr.le
      · rw [← h0]; simp }

@[simp] theorem scale_apply_coe (c : ℝ) (hc : 0 < c) (f : RealVal R) {a : R} {r : ℝ}
    (ha : f a = (r : WithTop ℝ)) :
    f.scale c hc a = ((c * r : ℝ) : WithTop ℝ) := by
  change WithTop.map (c * ·) (f a) = _
  rw [ha]; rfl

@[simp] theorem scale_apply_top (c : ℝ) (hc : 0 < c) (f : RealVal R) {a : R}
    (ha : f a = ⊤) :
    f.scale c hc a = ⊤ := by
  change WithTop.map (c * ·) (f a) = _
  rw [ha]; rfl

theorem continuous_scale {c : ℝ} (hc : 0 < c) :
    Continuous (fun f : RealVal R => f.scale c hc) := by
  rw [continuous_realVal_iff]
  intro a
  have hmap : Continuous (fun t : WithTop ℝ => WithTop.map (c * ·) t) := by
    rw [continuous_iff_continuousAt]
    intro t
    cases t with
    | top =>
      rw [ContinuousAt, WithTop.map_top, tendsto_order]
      constructor
      · intro a' ha'
        cases a' with
        | top => exact absurd ha' (by simp)
        | coe B =>
          let M : ℝ := max (B / c) 0 + 1
          filter_upwards [isOpen_Ioi.mem_nhds (WithTop.coe_lt_top M)] with x hx
          cases x with
          | top => rw [WithTop.map_top]; exact WithTop.coe_lt_top B
          | coe r =>
            rw [Set.mem_Ioi, WithTop.coe_lt_coe] at hx
            rw [WithTop.map_coe, WithTop.coe_lt_coe]
            have hr : B / c < r := lt_of_le_of_lt (by dsimp [M]; linarith [le_max_left (B / c) 0]) hx
            exact (div_lt_iff₀' hc).mp hr
      · intro a' ha'; exact absurd ha' (not_top_lt)
    | coe y₀ =>
      change Tendsto (fun x : WithTop ℝ => WithTop.map (c * ·) x) (𝓝 (y₀ : WithTop ℝ))
        (𝓝 ((c * y₀ : ℝ) : WithTop ℝ))
      rw [tendsto_order]
      constructor
      · intro a' ha'
        cases a' with
        | top => exact absurd ha' (by simp)
        | coe r =>
          have hr : r < c * y₀ := WithTop.coe_lt_coe.mp ha'
          let δ : ℝ := (c * y₀ - r) / (2 * c)
          have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
          filter_upwards [isOpen_Ioo.mem_nhds
            (⟨WithTop.coe_lt_coe.mpr (by linarith : y₀ - δ < y₀),
              WithTop.coe_lt_coe.mpr (by linarith : y₀ < y₀ + δ)⟩ :
              (y₀ : WithTop ℝ) ∈ Set.Ioo ((y₀ - δ : ℝ) : WithTop ℝ) ((y₀ + δ : ℝ) : WithTop ℝ))]
            with x hx
          cases x with
          | top => rw [WithTop.map_top]; exact WithTop.coe_lt_top r
          | coe u =>
            rw [Set.mem_Ioo, WithTop.coe_lt_coe, WithTop.coe_lt_coe] at hx
            rw [WithTop.map_coe, WithTop.coe_lt_coe]
            have h1 : r ≤ c * (y₀ - δ) := by
              dsimp only [δ]
              have := (div_mul_cancel₀ (c * y₀ - r) (by positivity : (2 * c) ≠ 0)).le
              linarith
            nlinarith
      · intro a' ha'
        cases a' with
        | top =>
          filter_upwards [isOpen_Iio.mem_nhds
              (show (y₀ : WithTop ℝ) < ((y₀ + 1 : ℝ) : WithTop ℝ) from WithTop.coe_lt_coe.mpr (by linarith))]
            with x hx
          cases x with
          | top => exact absurd hx (by simp)
          | coe u => exact WithTop.coe_lt_top _
        | coe r =>
          have hr : c * y₀ < r := WithTop.coe_lt_coe.mp ha'
          let δ : ℝ := (r - c * y₀) / (2 * c)
          have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
          filter_upwards [isOpen_Ioo.mem_nhds
            (⟨WithTop.coe_lt_coe.mpr (by linarith : y₀ - δ < y₀),
              WithTop.coe_lt_coe.mpr (by linarith : y₀ < y₀ + δ)⟩ :
              (y₀ : WithTop ℝ) ∈ Set.Ioo ((y₀ - δ : ℝ) : WithTop ℝ) ((y₀ + δ : ℝ) : WithTop ℝ))]
            with x hx
          cases x with
          | top => exact absurd hx.2 (by simp)
          | coe u =>
            rw [Set.mem_Ioo, WithTop.coe_lt_coe, WithTop.coe_lt_coe] at hx
            rw [WithTop.map_coe, WithTop.coe_lt_coe]
            have h1 : c * (y₀ + δ) ≤ r := by
              dsimp only [δ]
              have := (div_mul_cancel₀ (r - c * y₀) (by positivity : (2 * c) ≠ 0)).le
              linarith
            nlinarith
  exact hmap.comp (continuous_eval a)

/-- Unnormalized pushforward `φ_* v` along a ring homomorphism `φ : R →+* R`. -/
def pull (φ : R →+* R) (v : RealVal R) : RealVal R where
  v := v.v.comap φ
  nn a := v.nn (φ a)

@[simp] theorem pull_apply (φ : R →+* R) (v : RealVal R) (a : R) :
    v.pull φ a = v (φ a) := rfl

theorem continuous_pull (φ : R →+* R) : Continuous (fun v : RealVal R => v.pull φ) :=
  (continuous_realVal_iff _).mpr fun a => continuous_eval (φ a)

theorem pull_comp (φ ψ : R →+* R) (v : RealVal R) :
    (v.pull φ).pull ψ = v.pull (φ.comp ψ) := by
  ext a; rfl

end RealVal

/-- Normalized centered valuations `V̄₁` at the maximal ideal `m = (x, y)` of a 2D regular
local ring: `min(v x, v y) = 1` and `1 ≤ v x`, `1 ≤ v y`. -/
structure CenteredVal (R : Type*) [CommRing R] (x y : R) extends RealVal R where
  hx : 1 ≤ v x
  hy : 1 ≤ v y
  norm : v x = 1 ∨ v y = 1

namespace CenteredVal

variable {R : Type*} [CommRing R] {x y : R}

instance : FunLike (CenteredVal R x y) R (WithTop ℝ) where
  coe f := f.v
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : CenteredVal R x y} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem toRealVal_apply (f : CenteredVal R x y) (a : R) : f.toRealVal a = f a := rfl

/-- Weak topology on `CenteredVal R x y` induced by the inclusion into `RealVal R`. -/
instance instTopologicalSpace : TopologicalSpace (CenteredVal R x y) :=
  TopologicalSpace.induced CenteredVal.toRealVal inferInstance

theorem continuous_toRealVal :
    Continuous (CenteredVal.toRealVal : CenteredVal R x y → RealVal R) :=
  continuous_induced_dom

theorem continuous_eval (a : R) : Continuous (fun f : CenteredVal R x y => f a) :=
  (RealVal.continuous_eval a).comp continuous_toRealVal

theorem continuous_centeredVal_iff {X : Type*} [TopologicalSpace X] (F : X → CenteredVal R x y) :
    Continuous F ↔ ∀ a : R, Continuous (fun t => F t a) :=
  ⟨fun h a => (continuous_eval a).comp h,
   fun h => continuous_induced_rng.mpr ((RealVal.continuous_realVal_iff _).mpr h)⟩

@[simp] theorem map_zero (f : CenteredVal R x y) : f 0 = ⊤ := f.toRealVal.map_zero
@[simp] theorem map_one (f : CenteredVal R x y) : f 1 = 0 := f.toRealVal.map_one
theorem map_add (f : CenteredVal R x y) (a b : R) : min (f a) (f b) ≤ f (a + b) :=
  f.toRealVal.map_add a b
@[simp] theorem map_mul (f : CenteredVal R x y) (a b : R) : f (a * b) = f a + f b :=
  f.toRealVal.map_mul a b
theorem map_pow (f : CenteredVal R x y) (a : R) (n : ℕ) : f (a ^ n) = n • f a :=
  f.toRealVal.map_pow a n

instance instPartialOrder : PartialOrder (CenteredVal R x y) :=
  PartialOrder.lift CenteredVal.toRealVal
    (fun _ _ h => ext fun a => congrArg (fun k : RealVal R => k a) h)

theorem le_iff (f g : CenteredVal R x y) : f ≤ g ↔ ∀ a : R, f a ≤ g a := Iff.rfl

theorem one_le_of_mem_maximalIdeal [IsLocalRing R]
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (f : CenteredVal R x y) {a : R} (ha : a ∈ maximalIdeal R) : (1 : WithTop ℝ) ≤ f a := by
  rw [hm, Ideal.mem_span_pair] at ha
  obtain ⟨r, s, rfl⟩ := ha
  have hadd : min (f (r * x)) (f (s * y)) ≤ f (r * x + s * y) := f.toRealVal.map_add (r * x) (s * y)
  refine (le_min ?_ ?_).trans hadd
  · have hm : f (r * x) = f r + f x := f.toRealVal.map_mul r x
    rw [hm]; exact f.hx.trans (le_add_of_nonneg_left (f.toRealVal.nn r))
  · have hm : f (s * y) = f s + f y := f.toRealVal.map_mul s y
    rw [hm]; exact f.hy.trans (le_add_of_nonneg_left (f.toRealVal.nn s))

theorem eq_zero_of_isUnit (f : CenteredVal R x y) {a : R} (ha : IsUnit a) : f a = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have hsum : f (u : R) + f ((u⁻¹ : Rˣ) : R) = 0 := by
    change f.v (u : R) + f.v ((u⁻¹ : Rˣ) : R) = 0
    rw [← f.v.map_mul, Units.mul_inv, f.v.map_one]
  by_contra hne
  have hpos : (0 : WithTop ℝ) < f (u : R) :=
    lt_of_le_of_ne (f.toRealVal.nn (u : R)) (Ne.symm hne)
  have hnn_inv : 0 ≤ f ((u⁻¹ : Rˣ) : R) := f.toRealVal.nn _
  cases h1 : f (u : R) with
  | top =>
    rw [h1, top_add] at hsum
    exact WithTop.zero_ne_top hsum.symm
  | coe r₁ =>
    cases h2 : f ((u⁻¹ : Rˣ) : R) with
    | top =>
      rw [h2, add_top] at hsum
      exact WithTop.zero_ne_top hsum.symm
    | coe r₂ =>
      rw [h1] at hpos
      have hr₁ : 0 < r₁ := by exact_mod_cast hpos
      rw [h2] at hnn_inv
      have hr₂ : 0 ≤ r₂ := by exact_mod_cast hnn_inv
      rw [h1, h2, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hsum
      linarith

/-- Helper: `{p : (WithTop ℝ) × (WithTop ℝ) × (WithTop ℝ) | p.1 = p.2.1 + p.2.2}` is closed. -/
private theorem isClosed_add_eq_withTop :
    IsClosed {p : WithTop ℝ × WithTop ℝ × WithTop ℝ | p.1 = p.2.1 + p.2.2} := by
  have hcont : Continuous (fun p : WithTop ℝ × WithTop ℝ => p.1 + p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨b, c⟩
    cases b with
    | top =>
      rw [ContinuousAt, top_add, tendsto_order]
      constructor
      · intro a' ha'
        cases a' with
        | top => exact absurd ha' (by simp)
        | coe r =>
          have h1 : Tendsto Prod.fst (𝓝 ((⊤ : WithTop ℝ), c)) (𝓝 ⊤) := continuous_fst.continuousAt
          have h2 : Tendsto Prod.snd (𝓝 ((⊤ : WithTop ℝ), c)) (𝓝 c) := continuous_snd.continuousAt
          cases c with
          | top =>
            have hev1 := (tendsto_order.mp h1).1 ((r / 2 : ℝ) : WithTop ℝ) (WithTop.coe_lt_top _)
            have hev2 := (tendsto_order.mp h2).1 ((r / 2 : ℝ) : WithTop ℝ) (WithTop.coe_lt_top _)
            filter_upwards [hev1, hev2] with p hp1 hp2
            cases hp1' : p.1 with
            | top => exact WithTop.coe_lt_top _
            | coe u =>
              rw [hp1', WithTop.coe_lt_coe] at hp1
              cases hp2' : p.2 with
              | top => exact WithTop.coe_lt_top _
              | coe v =>
                rw [hp2', WithTop.coe_lt_coe] at hp2
                rw [← WithTop.coe_add, WithTop.coe_lt_coe]
                linarith
          | coe w =>
            have hev1 := (tendsto_order.mp h1).1 ((r - w + 1 : ℝ) : WithTop ℝ) (WithTop.coe_lt_top _)
            have hev2 := (tendsto_order.mp h2).1 ((w - 1 : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr (by linarith))
            filter_upwards [hev1, hev2] with p hp1 hp2
            cases hp1' : p.1 with
            | top => exact WithTop.coe_lt_top _
            | coe u =>
              rw [hp1', WithTop.coe_lt_coe] at hp1
              cases hp2' : p.2 with
              | top => exact WithTop.coe_lt_top _
              | coe v =>
                rw [hp2', WithTop.coe_lt_coe] at hp2
                rw [← WithTop.coe_add, WithTop.coe_lt_coe]
                linarith
      · intro a' ha'; exact absurd ha' (not_top_lt)
    | coe y =>
      cases c with
      | top =>
        rw [ContinuousAt, add_top, tendsto_order]
        constructor
        · intro a' ha'
          cases a' with
          | top => exact absurd ha' (by simp)
          | coe r =>
            have h1 : Tendsto Prod.fst (𝓝 ((y : WithTop ℝ), (⊤ : WithTop ℝ))) (𝓝 (y : WithTop ℝ)) :=
              continuous_fst.continuousAt
            have h2 : Tendsto Prod.snd (𝓝 ((y : WithTop ℝ), (⊤ : WithTop ℝ))) (𝓝 ⊤) :=
              continuous_snd.continuousAt
            have hev1 := (tendsto_order.mp h1).1 ((y - 1 : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr (by linarith))
            have hev2 := (tendsto_order.mp h2).1 ((r - y + 1 : ℝ) : WithTop ℝ) (WithTop.coe_lt_top _)
            filter_upwards [hev1, hev2] with p hp1 hp2
            cases hp1' : p.1 with
            | top => exact WithTop.coe_lt_top _
            | coe u =>
              rw [hp1', WithTop.coe_lt_coe] at hp1
              cases hp2' : p.2 with
              | top => exact WithTop.coe_lt_top _
              | coe v =>
                rw [hp2', WithTop.coe_lt_coe] at hp2
                rw [← WithTop.coe_add, WithTop.coe_lt_coe]
                linarith
        · intro a' ha'; exact absurd ha' (not_top_lt)
      | coe z =>
        change Tendsto (fun p : WithTop ℝ × WithTop ℝ => p.1 + p.2) (𝓝 ((y : WithTop ℝ), (z : WithTop ℝ)))
          (𝓝 ((y + z : ℝ) : WithTop ℝ))
        rw [tendsto_order]
        constructor
        · intro a' ha'
          cases a' with
          | top => exact absurd ha' (by simp)
          | coe r =>
            have hr : r < y + z := WithTop.coe_lt_coe.mp ha'
            let δ : ℝ := (y + z - r) / 2
            have hδ : 0 < δ := by dsimp [δ]; linarith
            have h1δ : y - δ < y := by linarith
            have h2δ : z - δ < z := by linarith
            have h1 := (tendsto_order.mp (continuous_fst.continuousAt (x := ((y : WithTop ℝ), (z : WithTop ℝ))))).1
              ((y - δ : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr h1δ)
            have h2 := (tendsto_order.mp (continuous_snd.continuousAt (x := ((y : WithTop ℝ), (z : WithTop ℝ))))).1
              ((z - δ : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr h2δ)
            filter_upwards [h1, h2] with p hp1 hp2
            cases hp1' : p.1 with
            | top => exact WithTop.coe_lt_top _
            | coe u =>
              rw [hp1', WithTop.coe_lt_coe] at hp1
              cases hp2' : p.2 with
              | top => exact WithTop.coe_lt_top _
              | coe v =>
                rw [hp2', WithTop.coe_lt_coe] at hp2
                rw [← WithTop.coe_add, WithTop.coe_lt_coe]
                change r < u + v; dsimp [δ] at hp1 hp2; linarith
        · intro a' ha'
          cases a' with
          | top =>
            have h1 := (tendsto_order.mp (continuous_fst.continuousAt (x := ((y : WithTop ℝ), (z : WithTop ℝ))))).2
              ((y + 1 : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr (by linarith))
            have h2 := (tendsto_order.mp (continuous_snd.continuousAt (x := ((y : WithTop ℝ), (z : WithTop ℝ))))).2
              ((z + 1 : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr (by linarith))
            filter_upwards [h1, h2] with p hp1 hp2
            rcases p with ⟨a, b⟩
            cases a with
            | top => exact absurd hp1 not_top_lt
            | coe u =>
              cases b with
              | top => exact absurd hp2 not_top_lt
              | coe v => exact WithTop.coe_lt_top (u + v)
          | coe r =>
            have hr : y + z < r := WithTop.coe_lt_coe.mp ha'
            let δ : ℝ := (r - (y + z)) / 2
            have hδ : 0 < δ := by dsimp [δ]; linarith
            have h1δ : y < y + δ := by linarith
            have h2δ : z < z + δ := by linarith
            have h1 := (tendsto_order.mp (continuous_fst.continuousAt (x := ((y : WithTop ℝ), (z : WithTop ℝ))))).2
              ((y + δ : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr h1δ)
            have h2 := (tendsto_order.mp (continuous_snd.continuousAt (x := ((y : WithTop ℝ), (z : WithTop ℝ))))).2
              ((z + δ : ℝ) : WithTop ℝ) (WithTop.coe_lt_coe.mpr h2δ)
            filter_upwards [h1, h2] with p hp1 hp2
            cases hp1' : p.1 with
            | top => rw [hp1'] at hp1; exact absurd hp1 not_top_lt
            | coe u =>
              rw [hp1', WithTop.coe_lt_coe] at hp1
              cases hp2' : p.2 with
              | top => rw [hp2'] at hp2; exact absurd hp2 not_top_lt
              | coe v =>
                rw [hp2', WithTop.coe_lt_coe] at hp2
                rw [← WithTop.coe_add, WithTop.coe_lt_coe]
                change u + v < r; dsimp [δ] at hp1 hp2; linarith
  rw [← isOpen_compl_iff]
  have hopen : IsOpen {p : WithTop ℝ × WithTop ℝ × WithTop ℝ |
      p.1 ≠ (fun q : WithTop ℝ × WithTop ℝ => q.1 + q.2) (p.2.1, p.2.2)} :=
    isOpen_ne_fun continuous_fst
      (hcont.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
  convert hopen using 1
  ext ⟨a, b, c⟩; simp

/-- Compactness of the normalized valuative tree `V̄₁` (`CenteredVal.isCompact_univ`) via
Tychonoff's theorem on the product space `∀ a : R, Set.Icc (0 : WithTop ℝ) ⊤`. -/
theorem isCompact_univ : IsCompact (Set.univ : Set (CenteredVal R x y)) := by
  let B : Set (R → WithTop ℝ) := Set.univ.pi (fun _ : R => Set.Icc (0 : WithTop ℝ) ⊤)
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  let Sx : Set (R → WithTop ℝ) := B ∩ {g | g x = 1 ∧ 1 ≤ g y}
  let Sy : Set (R → WithTop ℝ) := B ∩ {g | g y = 1 ∧ 1 ≤ g x}
  have hSx_compact : IsCompact Sx :=
    hB_compact.inter_right ((isClosed_eq (continuous_apply x) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply y)))
  have hSy_compact : IsCompact Sy :=
    hB_compact.inter_right ((isClosed_eq (continuous_apply y) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply x)))
  let Good : Set (R → WithTop ℝ) :=
    {g | g 0 = ⊤ ∧ g 1 = 0 ∧
      (∀ a b, min (g a) (g b) ≤ g (a + b)) ∧
      (∀ a b, g (a * b) = g a + g b)}
  have hGood_closed : IsClosed Good := by
    have h0 : IsClosed {g : R → WithTop ℝ | g 0 = ⊤} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {g : R → WithTop ℝ | g 1 = 0} :=
      isClosed_eq (continuous_apply 1) continuous_const
    have hadd : IsClosed {g : R → WithTop ℝ | ∀ a b, min (g a) (g b) ≤ g (a + b)} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun a => ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun b => ?_
      exact isClosed_le ((continuous_apply a).min (continuous_apply b)) (continuous_apply (a + b))
    have hmul : IsClosed {g : R → WithTop ℝ | ∀ a b, g (a * b) = g a + g b} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun a => ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun b => ?_
      have hcont : Continuous (fun g : R → WithTop ℝ => (g (a * b), g a, g b)) :=
        (continuous_apply (a * b)).prodMk ((continuous_apply a).prodMk (continuous_apply b))
      exact isClosed_add_eq_withTop.preimage hcont
    exact h0.inter (h1.inter (hadd.inter hmul))
  have hcomp_pi : IsCompact ((Sx ∪ Sy) ∩ Good) :=
    (hSx_compact.union hSy_compact).inter_right hGood_closed
  let ι : CenteredVal R x y → (R → WithTop ℝ) := fun f a => f a
  have hι_cont : Continuous ι := continuous_pi fun a => continuous_eval a
  have himg : ι '' Set.univ = (Sx ∪ Sy) ∩ Good := by
    ext g
    constructor
    · rintro ⟨f, _, rfl⟩
      refine ⟨?_, f.map_zero, f.map_one, f.map_add, f.map_mul⟩
      rcases f.norm with hfx | hfy
      · exact Or.inl ⟨fun a _ => ⟨f.toRealVal.nn a, le_top⟩, hfx, f.hy⟩
      · exact Or.inr ⟨fun a _ => ⟨f.toRealVal.nn a, le_top⟩, hfy, f.hx⟩
    · rintro ⟨hxy, h0, h1, hadd, hmul⟩
      let v : AddValuation R (WithTop ℝ) :=
        { toFun := g
          map_zero' := h0
          map_one' := h1
          map_add_le_max' := hadd
          map_mul' := hmul }
      have hnn : ∀ a : R, 0 ≤ v a := fun a => by
        rcases hxy with ⟨hB, _, _⟩ | ⟨hB, _, _⟩
        · exact (hB a (Set.mem_univ a)).1
        · exact (hB a (Set.mem_univ a)).1
      have hx : 1 ≤ v x := by
        rcases hxy with ⟨_, hx, _⟩ | ⟨_, _, hx⟩
        · exact hx.ge
        · exact hx
      have hy : 1 ≤ v y := by
        rcases hxy with ⟨_, _, hy⟩ | ⟨_, hy, _⟩
        · exact hy
        · exact hy.ge
      have hnorm : v x = 1 ∨ v y = 1 := by
        rcases hxy with ⟨_, hx, _⟩ | ⟨_, hy, _⟩
        · exact Or.inl hx
        · exact Or.inr hy
      exact ⟨⟨⟨v, hnn⟩, hx, hy, hnorm⟩, Set.mem_univ _, rfl⟩
  have hrange_closed : IsClosed (Set.range ι) := by
    rw [← Set.image_univ, himg]
    exact (hSx_compact.isClosed.union hSy_compact.isClosed).inter hGood_closed
  have hind_eq : TopologicalSpace.induced ι Pi.topologicalSpace = instTopologicalSpace := by
    change TopologicalSpace.induced ι Pi.topologicalSpace =
      TopologicalSpace.induced (CenteredVal.toRealVal : CenteredVal R x y → RealVal R)
        (TopologicalSpace.induced (fun (f : RealVal R) (a : R) => f a) Pi.topologicalSpace)
    rw [induced_compose]
    rfl
  have hind : Topology.IsInducing ι := ⟨hind_eq.symm⟩
  have hpre : ι ⁻¹' ((Sx ∪ Sy) ∩ Good) = Set.univ := by
    rw [← himg]
    ext f
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨f, rfl⟩
  rw [← hpre]
  exact IsInducing.isCompact_preimage (f := ι) hind hrange_closed hcomp_pi

instance instCompactSpace : CompactSpace (CenteredVal R x y) := ⟨isCompact_univ⟩

end CenteredVal

/-! ## Part 2: Root monomial valuation `ordVal` on `(space K).Os z` -/

section RootVal

attribute [local instance] integral

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

/-- Embedding `K[x, y] ↪ K⟦ℝ⟧` sending `X 0 ↦ T^a` and `X 1 ↦ T^b`. -/
private def polyToHahnW (a b : ℝ) : DML.Eigen.Poly K →ₐ[K] HahnSeries ℝ K :=
  MvPolynomial.aeval ![HahnSeries.single a (1 : K), HahnSeries.single b (1 : K)]

omit [IsAlgClosed K] [CharZero K] in
private theorem polyToHahnW_monomial [DecidableEq K] (a b : ℝ) (m : Fin 2 →₀ ℕ) (c : K) :
    polyToHahnW a b (MvPolynomial.monomial m c) =
      if c = 0 then 0 else HahnSeries.single (wt (a, b) m) c := by
  by_cases hc : c = 0
  · simp [polyToHahnW, hc]
  · simp only [polyToHahnW, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hc,
      ↓reduceIte]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpow : ∀ (r : ℝ) (n : ℕ),
        HahnSeries.single r (1 : K) ^ n = HahnSeries.single ((n : ℝ) * r) 1 := by
      intro r n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single]
        simp [Nat.cast_succ, add_mul]
    have halg : algebraMap K (HahnSeries ℝ K) c = HahnSeries.single 0 c := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply (R := K) (A := K),
        Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rfl
    rw [hpow a (m 0), hpow b (m 1), HahnSeries.single_mul_single, mul_one,
      Algebra.smul_def, mul_one, halg, HahnSeries.single_mul_single, zero_add, mul_one,
      show (wt (a, b) m) = (m 0 : ℝ) * a + (m 1 : ℝ) * b from by simp [wt]]

omit [IsAlgClosed K] [CharZero K] in
private theorem polyToHahnW_addVal {a b : ℝ} (hb : 0 < b) (hi : Irrational (a / b))
    {P : DML.Eigen.Poly K} (hP : P ≠ 0) :
    HahnSeries.addVal ℝ K (polyToHahnW a b P) = ↑(DML.Eigen.weight (a, b) P hP) := by
  classical
  have hsum_coeff : ∀ (S : Finset (Fin 2 →₀ ℕ)) (g : ℝ),
      (∑ m ∈ S, polyToHahnW a b (MvPolynomial.monomial m (P.coeff m))).coeff g =
        ∑ m ∈ S, (polyToHahnW a b (MvPolynomial.monomial m (P.coeff m))).coeff g := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp [HahnSeries.coeff_zero]
    | insert m S hm ih => simp
  have hsum : polyToHahnW a b P =
      ∑ m ∈ P.support, polyToHahnW a b (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]; rw [map_sum]
  have hinj : Function.Injective (wt (a, b)) := irrational_weight hb hi
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  let w₀ : ℝ := DML.Eigen.weight (a, b) P hP
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp_ne (wt (a, b))
  have hw₀_eq : w₀ = wt (a, b) m₀ := hm₀_eq
  have hcoeff_w₀ : (polyToHahnW a b P).coeff w₀ = P.coeff m₀ := by
    rw [hsum, hsum_coeff, Finset.sum_eq_single m₀]
    · rw [polyToHahnW_monomial]
      simp only [MvPolynomial.mem_support_iff.mp hm₀, ↓reduceIte]
      rw [hw₀_eq]
      exact Pi.single_eq_same (M := fun _ => K) (wt (a, b) m₀) (P.coeff m₀)
    · intro m hm hne
      rw [polyToHahnW_monomial]
      split_ifs with hc
      · simp [HahnSeries.coeff_zero]
      · have hwt_ne : w₀ ≠ wt (a, b) m := fun h => hne (hinj (hw₀_eq.symm.trans h)).symm
        change Pi.single (M := fun _ => K) (wt (a, b) m) (P.coeff m) w₀ = 0
        exact Pi.single_eq_of_ne (M := fun _ => K) hwt_ne (P.coeff m)
    · intro hnot; exact absurd hm₀ hnot
  have hcoeff_lt : ∀ g : ℝ, g < w₀ → (polyToHahnW a b P).coeff g = 0 := by
    intro g hg
    rw [hsum, hsum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [polyToHahnW_monomial]
    split_ifs with hc
    · simp [HahnSeries.coeff_zero]
    · have hle : w₀ ≤ wt (a, b) m := Finset.inf'_le (wt (a, b)) hm
      have hne : g ≠ wt (a, b) m := ne_of_lt (lt_of_lt_of_le hg hle)
      change Pi.single (M := fun _ => K) (wt (a, b) m) (P.coeff m) g = 0
      exact Pi.single_eq_of_ne (M := fun _ => K) hne (P.coeff m)
  have hne : polyToHahnW a b P ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.coeff_zero] at hcoeff_w₀
    exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff_w₀.symm
  rw [HahnSeries.addVal_apply]
  have hord : (polyToHahnW a b P).orderTop = ↑w₀ := by
    rw [HahnSeries.orderTop_of_ne_zero hne]
    congr 1
    have hsupp_ne' : (polyToHahnW a b P).support.Nonempty := HahnSeries.support_nonempty_iff.mpr hne
    let wf := HahnSeries.isWF_support (polyToHahnW a b P)
    have hw₀_mem : w₀ ∈ (polyToHahnW a b P).support := by
      change (polyToHahnW a b P).coeff w₀ ≠ 0
      rw [hcoeff_w₀]
      exact MvPolynomial.mem_support_iff.mp hm₀
    refine le_antisymm (wf.min_le hsupp_ne' hw₀_mem) (le_of_not_gt fun hlt => ?_)
    have hmin_mem : wf.min hsupp_ne' ∈ (polyToHahnW a b P).support := wf.min_mem hsupp_ne'
    have hmin_ne : (polyToHahnW a b P).coeff (wf.min hsupp_ne') ≠ 0 := hmin_mem
    exact hmin_ne (hcoeff_lt _ hlt)
  exact hord

/-- Construct a Hahn-series monomial valuation realizing `(a, b)` on `u.coords` for any
positive `(a, b)` with `Irrational (a / b)` at a centered `Axes K`. -/
private theorem exists_hahn_realizes (u : Axes K) {z : space K} (hu : u.Centered z)
    {a b : ℝ} (hb : 0 < b) (hi : Irrational (a / b)) :
    let C : Chart K (space K).Fn :=
      ⟨u.coords, Axes.injective hu, rational_expression u.coords u.coords_adjoin⟩
    ∃ V : AddValuation (space K).Fn (WithTop ℝ), Realizes K C.z (a, b) V := by
  intro C
  let j : DML.Eigen.Poly K →+* HahnSeries ℝ K := (polyToHahnW a b).toRingHom
  have hj_inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hne
    have hval := polyToHahnW_addVal hb hi hne
    change HahnSeries.addVal ℝ K (j P) = ↑(DML.Eigen.weight (a, b) P hne) at hval
    have h0 : HahnSeries.addVal ℝ K (0 : HahnSeries ℝ K) = ⊤ := by
      rw [HahnSeries.addVal_apply]; exact HahnSeries.orderTop_zero
    rw [hP, h0] at hval
    exact WithTop.coe_ne_top hval.symm
  let ψ : DML.Eigen.Poly K →+* (space K).Fn := (aeval u.coords : DML.Eigen.Poly K →ₐ[K] (space K).Fn).toRingHom
  have hψ_inj : Function.Injective ψ := Axes.injective hu
  let _ : Algebra (DML.Eigen.Poly K) (FractionRing (DML.Eigen.Poly K)) := OreLocalization.instAlgebra
  have _ : IsFractionRing (DML.Eigen.Poly K) (FractionRing (DML.Eigen.Poly K)) := Localization.isLocalization
  have hψ_inv : ∀ s : nonZeroDivisors (DML.Eigen.Poly K), IsUnit (ψ s) := fun s =>
    ((map_ne_zero_iff ψ hψ_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2)).isUnit
  let toFn : FractionRing (DML.Eigen.Poly K) →+* (space K).Fn :=
    IsLocalization.lift (M := nonZeroDivisors (DML.Eigen.Poly K)) (g := ψ) hψ_inv
  have htoFn_inj : Function.Injective toFn := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨⟨P, ⟨Q, hQ⟩⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors (DML.Eigen.Poly K)) q
    have h1 := congrArg toFn hPQ
    rw [map_mul, hq, zero_mul, IsLocalization.lift_eq (M := nonZeroDivisors (DML.Eigen.Poly K)) (g := ψ) hψ_inv P] at h1
    have hP0 : P = 0 := hψ_inj (h1.symm.trans (map_zero ψ).symm)
    rw [hP0, map_zero] at hPQ
    have hQunit : IsUnit (algebraMap (DML.Eigen.Poly K) (FractionRing (DML.Eigen.Poly K)) Q) :=
      IsLocalization.map_units (FractionRing (DML.Eigen.Poly K)) ⟨Q, hQ⟩
    exact (mul_eq_zero.mp hPQ).resolve_right hQunit.ne_zero
  have htoFn_surj : Function.Surjective toFn := by
    intro r
    obtain ⟨P, Q, rfl⟩ := C.gen r
    by_cases hQ0 : Q = 0
    · subst hQ0
      exact ⟨0, by simp [toFn]⟩
    · refine ⟨IsLocalization.mk' (FractionRing (DML.Eigen.Poly K)) P ⟨Q, mem_nonZeroDivisors_iff_ne_zero.mpr hQ0⟩, ?_⟩
      rw [IsLocalization.lift_mk'_spec]
      change ψ P = ψ Q * (ψ P / ψ Q)
      rw [mul_div_cancel₀ _ ((map_ne_zero_iff ψ hψ_inj).mpr hQ0)]
  let e : FractionRing (DML.Eigen.Poly K) ≃+* (space K).Fn :=
    RingEquiv.ofBijective toFn ⟨htoFn_inj, htoFn_surj⟩
  have hj_inv : ∀ s : nonZeroDivisors (DML.Eigen.Poly K), IsUnit (j s) := fun s =>
    ((map_ne_zero_iff j hj_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2)).isUnit
  let liftHahn : FractionRing (DML.Eigen.Poly K) →+* HahnSeries ℝ K :=
    IsLocalization.lift (M := nonZeroDivisors (DML.Eigen.Poly K)) (g := j) hj_inv
  let V : AddValuation (space K).Fn (WithTop ℝ) :=
    (HahnSeries.addVal ℝ K).comap (liftHahn.comp e.symm.toRingHom)
  have hV_P : ∀ P : DML.Eigen.Poly K, (hP : P ≠ 0) →
      V (aeval u.coords P) = ↑(DML.Eigen.weight (a, b) P hP) := by
    intro P hP
    change HahnSeries.addVal ℝ K (liftHahn (e.symm (ψ P))) = ↑(DML.Eigen.weight (a, b) P hP)
    have he : e.symm (ψ P) = algebraMap (DML.Eigen.Poly K) (FractionRing (DML.Eigen.Poly K)) P := by
      apply e.injective
      rw [e.apply_symm_apply]
      change ψ P = toFn (algebraMap (DML.Eigen.Poly K) (FractionRing (DML.Eigen.Poly K)) P)
      exact (IsLocalization.lift_eq (M := nonZeroDivisors (DML.Eigen.Poly K)) (g := ψ) hψ_inv P).symm
    rw [he]
    have hlift : liftHahn (algebraMap (DML.Eigen.Poly K) (FractionRing (DML.Eigen.Poly K)) P) = j P :=
      IsLocalization.lift_eq (M := nonZeroDivisors (DML.Eigen.Poly K)) (g := j) hj_inv P
    rw [hlift]
    exact polyToHahnW_addVal hb hi hP
  refine ⟨V, ?_, ?_, ?_, irrational_weight hb hi⟩
  · intro c hc
    have h1 : aeval u.coords (MvPolynomial.C c) = algebraMap K (space K).Fn c := MvPolynomial.aeval_C u.coords c
    have hCne : (MvPolynomial.C c : DML.Eigen.Poly K) ≠ 0 := MvPolynomial.C_ne_zero.mpr hc
    have hVP := hV_P (MvPolynomial.C c) hCne
    rw [h1] at hVP
    rw [hVP]
    have hw : DML.Eigen.weight (a, b) (MvPolynomial.C c) hCne = 0 := by
      have hsupp : (MvPolynomial.C c : DML.Eigen.Poly K).support ⊆ {0} := by
        intro m hm
        rw [Finset.mem_singleton]
        by_contra hne0
        have hc0 : MvPolynomial.coeff m (MvPolynomial.C c : MvPolynomial (Fin 2) K) = 0 := by
          have hC : (MvPolynomial.C c : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 c := rfl
          rw [hC]
          simp [Ne.symm hne0]
        exact MvPolynomial.mem_support_iff.mp hm hc0
      have hne : (MvPolynomial.C c : DML.Eigen.Poly K).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hCne
      have h0_mem : (0 : Fin 2 →₀ ℕ) ∈ (MvPolynomial.C c : DML.Eigen.Poly K).support := by
        obtain ⟨m, hm⟩ := hne
        have hm0 : m = 0 := Finset.mem_singleton.mp (hsupp hm)
        rwa [← hm0]
      have h0 : wt (a, b) 0 = 0 := by simp [wt]
      unfold DML.Eigen.weight
      refine le_antisymm ?_ (Finset.le_inf' hne _ fun m hm => ?_)
      · exact (Finset.inf'_le (wt (a, b)) h0_mem).trans_eq h0
      · have hm0 : m = 0 := Finset.mem_singleton.mp (hsupp hm)
        rw [hm0, h0]
    rw [hw, WithTop.coe_zero]
  · have hX0 : V (C.z 0) = ↑(DML.Eigen.weight (a, b) (MvPolynomial.X 0) (MvPolynomial.X_ne_zero (R := K) 0)) := by
      have h1 : aeval u.coords (X 0 : DML.Eigen.Poly K) = C.z 0 := by simp [C]
      rw [← h1]; exact hV_P (X 0) (MvPolynomial.X_ne_zero (R := K) 0)
    have hw0 : DML.Eigen.weight (a, b) (X 0) (MvPolynomial.X_ne_zero (R := K) 0) = a := by
      unfold DML.Eigen.weight
      have h1 : (X 0 : DML.Eigen.Poly K).support = {Finsupp.single 0 1} := MvPolynomial.support_X
      have h2 : ({Finsupp.single 0 1} : Finset (Fin 2 →₀ ℕ)).inf' (Finset.singleton_nonempty _) (wt (a, b)) = a := by
        rw [Finset.inf'_singleton]; simp [wt]
      simpa [h1] using h2
    rw [hX0, hw0]
  · have hX1 : V (C.z 1) = ↑(DML.Eigen.weight (a, b) (X 1) (MvPolynomial.X_ne_zero (R := K) 1)) := by
      have h1 : aeval u.coords (X 1 : DML.Eigen.Poly K) = C.z 1 := by simp [C]
      rw [← h1]; exact hV_P (X 1) (MvPolynomial.X_ne_zero (R := K) 1)
    have hw1 : DML.Eigen.weight (a, b) (X 1) (MvPolynomial.X_ne_zero (R := K) 1) = b := by
      unfold DML.Eigen.weight
      have h1 : (X 1 : DML.Eigen.Poly K).support = {Finsupp.single 1 1} := MvPolynomial.support_X
      have h2 : ({Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)).inf' (Finset.singleton_nonempty _) (wt (a, b)) = b := by
        rw [Finset.inf'_singleton]; simp [wt]
      simpa [h1] using h2
    rw [hX1, hw1]

/-- Construct the `(1, 1)`-monomial `AddValuation (space K).Fn (WithTop ℝ)` realizing the root
`ord_p` on any centered `Axes K`. -/
theorem exists_root_monomial_val (u : Axes K) {z : space K} (hu : u.Centered z) :
    ∃ W : AddValuation (space K).Fn (WithTop ℝ),
      TrivialOn K W ∧
      W (u.coords 0) = (1 : WithTop ℝ) ∧
      W (u.coords 1) = (1 : WithTop ℝ) ∧
      ∀ P : DML.Eigen.Poly K, (hP : P ≠ 0) → W (aeval u.coords P) = ↑(DML.Eigen.weight (1, 1) P hP) := by
  let C : Chart K (space K).Fn :=
    ⟨u.coords, Axes.injective hu, rational_expression u.coords u.coords_adjoin⟩
  let w_irr : ℝ × ℝ := (Real.sqrt 2, 1)
  have hw_irr : Irrational (w_irr.1 / w_irr.2) := by simpa [w_irr] using irrational_sqrt_two
  obtain ⟨V₀, hV₀⟩ := exists_hahn_realizes u hu one_pos hw_irr
  have hw1 : 0 < w_irr.1 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨W, hW⟩ := Chart.specialize (C := C) hV₀ hw1 one_pos (m := 1) (n := 1) Nat.one_pos
    Nat.one_pos (fun i => (Chart.realize_shear (C := C) hV₀ 1 1 i Nat.one_pos).choose)
    (fun i => (Chart.realize_shear (C := C) hV₀ 1 1 i Nat.one_pos).choose_spec)
  let f : WithTop ℤ →+ WithTop ℝ :=
    { toFun := WithTop.map (Int.cast : ℤ → ℝ)
      map_zero' := by simp
      map_add' := fun a b => by
        cases a with
        | top => simp
        | coe x =>
          cases b with
          | top => simp
          | coe y =>
            rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe,
              ← WithTop.coe_add, WithTop.coe_inj, Int.cast_add] }
  have hf_mono : Monotone f := fun a b hab => by
    cases a with
    | top =>
      change ⊤ ≤ f b
      cases b with
      | top => exact le_rfl
      | coe y => exact absurd hab (by simp)
    | coe x =>
      cases b with
      | top => exact le_top
      | coe y =>
        change WithTop.map (Int.cast : ℤ → ℝ) (x : WithTop ℤ) ≤ WithTop.map (Int.cast : ℤ → ℝ) (y : WithTop ℤ)
        rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
        exact Int.cast_le.mpr (WithTop.coe_le_coe.mp hab)
  let Wℝ : AddValuation (space K).Fn (WithTop ℝ) := W.map f rfl hf_mono
  refine ⟨Wℝ, ?_, ?_, ?_, ?_⟩
  · intro c hc
    change f (W (algebraMap K (space K).Fn c)) = 0
    rw [hW.trivial c hc]; simp [f]
  · change f (W (u.coords 0)) = (1 : WithTop ℝ)
    rw [hW.first]; simp [f]
  · change f (W (u.coords 1)) = (1 : WithTop ℝ)
    rw [hW.second]; simp [f]
  · intro P hP
    have hne : aeval u.coords P ≠ 0 := by
      intro h0
      exact hP ((injective_iff_map_eq_zero _).mp (Axes.injective hu) P h0)
    obtain ⟨j₀, hjW, hjC⟩ := hW.law (aeval u.coords P) hne
    have hC_val : C.value (1, 1) (aeval u.coords P) = DML.Eigen.weight (1, 1) P hP := by
      let t : ℕ → ℝ := fun n => Real.sqrt 2 / ((n : ℝ) + 2)
      have ht_pos : ∀ n, 0 < t n := fun n =>
        div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
      have ht_irr : ∀ n, Irrational (1 / (1 + t n)) := fun n => by
        have h1 : 1 / (1 + t n) = ((n : ℝ) + 2) / ((n : ℝ) + 2 + Real.sqrt 2) := by
          dsimp only [t]; field_simp
        intro ⟨q, hq⟩
        rw [h1] at hq
        have hden : (0 : ℝ) < (n : ℝ) + 2 + Real.sqrt 2 := by positivity
        have hmul : ((n : ℝ) + 2) = (q : ℝ) * ((n : ℝ) + 2 + Real.sqrt 2) :=
          (div_eq_iff hden.ne').mp hq.symm
        have hqne : (q : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul; linarith [Nat.cast_nonneg (α := ℝ) n]
        let r : ℚ := ((n : ℚ) + 2 - q * ((n : ℚ) + 2)) / q
        have hsqrt : (r : ℝ) = Real.sqrt 2 := by
          dsimp only [r]
          push_cast
          field_simp [hqne]
          linarith
        exact irrational_sqrt_two ⟨r, hsqrt⟩
      have hVn : ∀ n : ℕ, ∃ Vn : AddValuation (space K).Fn (WithTop ℝ),
          Realizes K C.z (1, 1 + t n) Vn := fun n =>
        exists_hahn_realizes u hu (by linarith [ht_pos n]) (ht_irr n)
      have ht_zero : Tendsto t atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim_val : Tendsto (fun n => C.value (1, 1 + t n) (aeval u.coords P)) atTop
          (𝓝 (C.value (1, 1) (aeval u.coords P))) := by
        have ht_lim : Tendsto (fun n : ℕ => ((1 : ℝ), 1 + t n)) atTop (𝓝 ((1 : ℝ), (1 : ℝ))) := by
          rw [Prod.tendsto_iff]
          exact ⟨tendsto_const_nhds, by simpa using tendsto_const_nhds.add ht_zero⟩
        exact ((C.continuous_value (aeval u.coords P)).tendsto (1, 1)).comp ht_lim
      have hlim_wt : Tendsto (fun n => C.value (1, 1 + t n) (aeval u.coords P)) atTop
          (𝓝 (DML.Eigen.weight (1, 1) P hP)) := by
        have hEq : ∀ n : ℕ, C.value (1, 1 + t n) (aeval u.coords P) = DML.Eigen.weight (1, 1 + t n) P hP := by
          intro n
          obtain ⟨Vn, hVn_real⟩ := hVn n
          have h1 : Vn (aeval u.coords P) = ↑(C.value (1, 1 + t n) (aeval u.coords P)) :=
            C.eval_value hVn_real (aeval u.coords P) hne
          have h2 : Vn (aeval u.coords P) = ↑(DML.Eigen.weight (1, 1 + t n) P hP) :=
            monomial_values Vn hVn_real.trivial C.z (1, 1 + t n) hVn_real.first hVn_real.second
              hVn_real.indep P hP
          exact WithTop.coe_inj.mp (h1.symm.trans h2)
        simp_rw [hEq]
        have hsupp := MvPolynomial.support_nonempty.mpr hP
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hge : ∀ n, DML.Eigen.weight (1, 1) P hP ≤ DML.Eigen.weight (1, 1 + t n) P hP := fun n =>
          Finset.le_inf' hsupp _ fun m hm =>
            (Finset.inf'_le (wt (1, 1)) hm).trans (by
              simp only [wt]
              have : 0 ≤ (m 1 : ℝ) * t n := mul_nonneg (Nat.cast_nonneg _) (ht_pos n).le
              linarith)
        obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp (wt (1, 1))
        have hm₀_lim : Tendsto (fun n : ℕ => wt (1, 1 + t n) m₀) atTop (𝓝 (DML.Eigen.weight (1, 1) P hP)) := by
          have hm₀_eq' : DML.Eigen.weight (1, 1) P hP = wt (1, 1) m₀ := hm₀_eq
          rw [hm₀_eq']
          have hlim0 : Tendsto (fun n : ℕ => (m₀ 0 : ℝ) + ((m₀ 1 : ℝ) + t n * (m₀ 1 : ℝ)))
              atTop (𝓝 ((m₀ 0 : ℝ) + ((m₀ 1 : ℝ) + 0))) :=
            tendsto_const_nhds.add (tendsto_const_nhds.add (by simpa using ht_zero.mul_const (m₀ 1 : ℝ)))
          have hlim1 : Tendsto (fun n : ℕ => (m₀ 0 : ℝ) + ((m₀ 1 : ℝ) + t n * (m₀ 1 : ℝ)))
              atTop (𝓝 (wt (1, 1) m₀)) := by
            have hval : (m₀ 0 : ℝ) + ((m₀ 1 : ℝ) + 0) = wt (1, 1) m₀ := by
              simp only [wt, mul_one, add_zero]
            rwa [hval] at hlim0
          refine hlim1.congr fun n => ?_
          simp only [wt, mul_one]; ring
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hm₀_lim) ε hε
        refine ⟨N, fun n hn => ?_⟩
        have hle_m₀ : DML.Eigen.weight (1, 1 + t n) P hP ≤ wt (1, 1 + t n) m₀ :=
          Finset.inf'_le (wt (1, 1 + t n)) hm₀
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge n))]
        have hsub_le : DML.Eigen.weight (1, 1 + t n) P hP - DML.Eigen.weight (1, 1) P hP ≤
            wt (1, 1 + t n) m₀ - DML.Eigen.weight (1, 1) P hP := sub_le_sub_right hle_m₀ _
        have hclose : |wt (1, 1 + t n) m₀ - DML.Eigen.weight (1, 1) P hP| < ε := by
          simpa only [Real.dist_eq] using hN n hn
        linarith [le_abs_self (wt (1, 1 + t n) m₀ - DML.Eigen.weight (1, 1) P hP)]
      exact tendsto_nhds_unique hlim_val hlim_wt
    change WithTop.map (Int.cast : ℤ → ℝ) (W (aeval u.coords P)) = ↑(DML.Eigen.weight (1, 1) P hP)
    rw [hjW, WithTop.map_coe, ← hjC]
    exact_mod_cast hC_val

end RootVal

/-! ## Part 3: Action of a fixed-point germ `g` on `V̄₁` and proper subtree `V₁` -/

section Action

variable {R : Type*} [CommRing R] [IsLocalRing R] {x y : R}

/-- A valuation `v ∈ V̄₁` is **proper** (no curve / non-zero element has infinite value) iff
its top-support prime ideal is `⊥`. -/
def IsProperVal (v : CenteredVal R x y) : Prop :=
  v.toRealVal.topIdeal = ⊥

/-- The space `V₁` of proper centered valuations at `(x, y)`. -/
abbrev ProperCenteredVal (R : Type*) [CommRing R] (x y : R) :=
  {v : CenteredVal R x y // IsProperVal v}

omit [IsLocalRing R] in
/-- Every lower set `{v : CenteredVal R x y | v ≤ u}` is closed in the compact space `V̄₁`. -/
private theorem isClosed_Iic_centeredVal (u : CenteredVal R x y) :
    IsClosed {v : CenteredVal R x y | v ≤ u} := by
  have heq : {v : CenteredVal R x y | v ≤ u} =
      ⋂ (a : R), {v : CenteredVal R x y | v a ≤ u a} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [heq]
  refine isClosed_iInter fun a => isClosed_le (CenteredVal.continuous_eval a) continuous_const

omit [IsLocalRing R] in
/-- **Existence of an infimum for any decreasing chain in `V̄₁`** (via compactness of `V̄₁`):
every sequence `u : ℕ → CenteredVal R x y` with `∀ n, u (n + 1) ≤ u n` admits a lower bound
`v_∞ : CenteredVal R x y` satisfying `∀ n, v_∞ ≤ u n`. -/
theorem exists_inf_of_antitone_chain (u : ℕ → CenteredVal R x y)
    (hanti : ∀ n : ℕ, u (n + 1) ≤ u n) :
    ∃ v_inf : CenteredVal R x y, ∀ n : ℕ, v_inf ≤ u n := by
  have hle : ∀ m n : ℕ, m ≤ n → u n ≤ u m := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact (hanti _).trans ih
  let S : ℕ → Set (CenteredVal R x y) := fun n => {v : CenteredVal R x y | v ≤ u n}
  have hS_closed : ∀ n, IsClosed (S n) := fun n => isClosed_Iic_centeredVal (u n)
  have hS_ne : ∀ n, (S n).Nonempty := fun n => ⟨u n, fun _ => le_rfl⟩
  have hS_dir : Directed (· ⊇ ·) S := by
    intro m n
    refine ⟨max m n, fun v hv => ?_, fun v hv => ?_⟩
    · exact hv.trans (hle m (max m n) (le_max_left m n))
    · exact hv.trans (hle n (max m n) (le_max_right m n))
  obtain ⟨v_inf, hv_inf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hS_dir (fun n => hS_ne n) (fun n => (hS_closed n).isCompact) hS_closed
  rw [Set.mem_iInter] at hv_inf
  exact ⟨v_inf, hv_inf⟩

/-- Unnormalized pushforward minimum `rawMin φ x y v := min(v(φ x), v(φ y))`. -/
def rawMin (φ : R →+* R) (x y : R) (v : CenteredVal R x y) : WithTop ℝ :=
  min (v (φ x)) (v (φ y))

omit [IsLocalRing R] in
private theorem span_pair_sq (x y : R) :
    (Ideal.span ({x, y} : Set R)) ^ 2 = Ideal.span ({x * x, y * y} : Set R) ⊔ Ideal.span {x * y} := by
  rw [sq, Ideal.span_mul_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with hax | hay <;> rcases hb with hbx | hby
    · rw [hax, hbx]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert (x * x) {y * y}))
    · rw [hax, hby]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    · rw [hay, hbx]; exact Ideal.mem_sup_right (Ideal.subset_span (by rw [mul_comm]; rfl))
    · rw [hay, hby]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem (x * x) (Set.mem_singleton (y * y))))
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le]; rintro _ h; rcases h with h | h
      · rw [h]; exact Ideal.subset_span ⟨x, Set.mem_insert x {y}, x, Set.mem_insert x {y}, rfl⟩
      · rw [h]; exact Ideal.subset_span ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y),
          y, Set.mem_insert_of_mem x (Set.mem_singleton y), rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨x, Set.mem_insert x {y},
        y, Set.mem_insert_of_mem x (Set.mem_singleton y), rfl⟩

theorem eq_top_of_add_eq_top {R : Type*} [CommRing R]
    (v : AddValuation R (WithTop ℝ)) {a b : R}
    (hab : v (a + b) = ⊤) (hne : v a ≠ v b) : v a = ⊤ := by
  rw [v.map_add_of_distinct_val hne] at hab
  exact (min_eq_top.mp hab).1

omit [IsLocalRing R] in
theorem mem_maximalIdeal_sq_val_ne_top
    (v : CenteredVal R x y) (hv : IsProperVal v) {r : R} (hr0 : r ≠ 0) : v r ≠ ⊤ :=
  fun htop => hr0 ((Submodule.mem_bot R).mp (hv ▸ htop))

theorem mem_maximalIdeal_sq_val_ge_two (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) {r : R} (hr : r ∈ maximalIdeal R ^ 2) : (2 : WithTop ℝ) ≤ v r := by
  rw [hm, span_pair_sq, Submodule.mem_sup] at hr
  obtain ⟨a, ha, b, hb, rfl⟩ := hr
  rw [Ideal.mem_span_pair] at ha
  rw [Ideal.mem_span_singleton] at hb
  obtain ⟨c₁, c₂, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  have h2 : (2 : WithTop ℝ) = (1 : WithTop ℝ) + 1 := by norm_num
  have hmul2 : ∀ (c u : R), (1 : WithTop ℝ) ≤ v u → (2 : WithTop ℝ) ≤ v (c * (u * u)) := by
    intro c u hu
    rw [v.map_mul, v.map_mul, h2]
    exact (add_le_add hu hu).trans (le_add_of_nonneg_left (v.toRealVal.nn c))
  have ha_ge : (2 : WithTop ℝ) ≤ v (c₁ * (x * x) + c₂ * (y * y)) :=
    (le_min (hmul2 c₁ x v.hx) (hmul2 c₂ y v.hy)).trans (v.map_add _ _)
  have hb_ge : (2 : WithTop ℝ) ≤ v (d * (x * y)) := by
    rw [v.map_mul, v.map_mul, h2]
    exact (add_le_add v.hx v.hy).trans (le_add_of_nonneg_left (v.toRealVal.nn d))
  have heq_add : c₁ * (x * x) + c₂ * (y * y) + x * y * d = c₁ * (x * x) + c₂ * (y * y) + d * (x * y) := by
    ring
  rw [heq_add]
  exact (le_min ha_ge hb_ge).trans (v.map_add _ _)

theorem rawMin_ne_top (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (_h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) : rawMin φ x y v.1 ≠ ⊤ := by
  have hx_m : x ∈ maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
  have hy_m : y ∈ maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
  have _ : v.1 (φ y) ≠ ⊤ := mem_maximalIdeal_sq_val_ne_top v.1 v.2 hφy
  intro htop
  rw [rawMin, min_eq_top] at htop
  exact mem_maximalIdeal_sq_val_ne_top v.1 v.2 hφx htop.1

/-- Real-valued attraction rate `c(g, v) := min(v(φ x), v(φ y)) ∈ [2, ∞)` for a fixed-point
local endomorphism `φ` with `φ(m) ≤ m^2`, `φ x ≠ 0`, `φ y ≠ 0`, and `m = (x, y)`. -/
def attractionReal (φ : R →+* R) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) : ℝ :=
  WithTop.untop (rawMin φ x y v.1) (rawMin_ne_top hm h2 hφx hφy v)

theorem attractionReal_coe (φ : R →+* R) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) :
    (attractionReal φ x y hm h2 hφx hφy v : WithTop ℝ) = min (v.1 (φ x)) (v.1 (φ y)) :=
  WithTop.coe_untop (rawMin φ x y v.1) (rawMin_ne_top hm h2 hφx hφy v)

theorem attractionReal_ge_two (φ : R →+* R) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) :
    2 ≤ attractionReal φ x y hm h2 hφx hφy v := by
  have hx_m : x ∈ maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
  have hy_m : y ∈ maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
  rw [← WithTop.coe_le_coe, attractionReal_coe]
  exact le_min (mem_maximalIdeal_sq_val_ge_two hm v.1 (h2 (Ideal.mem_map_of_mem φ hx_m)))
    (mem_maximalIdeal_sq_val_ge_two hm v.1 (h2 (Ideal.mem_map_of_mem φ hy_m)))

/-- Ideal-map condition `m.map (φ ^ k) ≤ m^2` holds for every `k ≥ 1` whenever `m.map φ ≤ m^2`. -/
theorem map_pow_le_sq (φ : R →+* R) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2) :
    ∀ k : ℕ, 1 ≤ k → (maximalIdeal R).map (φ ^ k) ≤ maximalIdeal R ^ 2 := by
  have h2' : (Ideal.span ({x, y} : Set R)).map φ ≤ (Ideal.span ({x, y} : Set R)) ^ 2 := by
    rwa [← hm]
  have h1 : (maximalIdeal R).map φ ≤ maximalIdeal R := by
    have hx : x ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert x {y})
    have hy : y ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl)
    rw [hm, Ideal.map_span, Set.image_pair, Ideal.span_le]
    intro r hr
    rcases hr with rfl | rfl
    · exact Ideal.pow_le_self (by decide : 2 ≠ 0) (h2' (Ideal.mem_map_of_mem φ (Ideal.subset_span (Set.mem_insert x {y}))))
    · exact Ideal.pow_le_self (by decide : 2 ≠ 0) (h2' (Ideal.mem_map_of_mem φ (Ideal.subset_span (Set.mem_insert_of_mem x rfl))))
  have hmap_mul : ∀ (f g : R →+* R) (I : Ideal R), I.map (f * g) = (I.map g).map f :=
    fun f g I => by rw [RingHom.mul_def, Ideal.map_map]
  have hmono : ∀ (f : R →+* R) {I J : Ideal R}, I ≤ J → I.map f ≤ J.map f :=
    fun _ _ _ h => Ideal.map_mono h
  have hiter1 : ∀ n : ℕ, (maximalIdeal R).map (φ ^ n) ≤ maximalIdeal R := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]; change Ideal.map (RingHom.id R) (maximalIdeal R) ≤ maximalIdeal R
      rw [Ideal.map_id]
    | succ n ihn =>
      rw [pow_succ, hmap_mul]
      exact (hmono (φ ^ n) h1).trans ihn
  have hiter2 : ∀ m : ℕ, (maximalIdeal R).map (φ ^ (m + 1)) ≤ maximalIdeal R ^ 2 := by
    intro m
    induction m with
    | zero => simpa using h2
    | succ m ih =>
      rw [pow_succ, hmap_mul]
      calc ((maximalIdeal R).map φ).map (φ ^ (m + 1))
          ≤ (maximalIdeal R ^ 2).map (φ ^ (m + 1)) := hmono (φ ^ (m + 1)) h2
        _ = ((maximalIdeal R).map (φ ^ (m + 1))) ^ 2 := Ideal.map_pow (φ ^ (m + 1)) (maximalIdeal R) 2
        _ ≤ (maximalIdeal R ^ 2) ^ 2 := Ideal.pow_right_mono ih 2
        _ = maximalIdeal R ^ (2 * 2) := by rw [← pow_mul]
        _ ≤ maximalIdeal R ^ 2 := Ideal.pow_le_pow_right (by omega : 2 ≤ 2 * 2)
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact hiter2 m

omit [IsLocalRing R] in
private theorem pull_scale_apply (v : ProperCenteredVal R x y) (φ : R →+* R)
    {c : ℝ} (hc : 0 < c) (a : R) :
    (v.1.toRealVal.pull φ).scale c hc a = WithTop.map (c * ·) (v.1 (φ a)) := rfl

/-- Normalized pushforward `g_• v = (φ_* v) / c(g, v) ∈ CenteredVal R x y`. -/
def pushVal (φ : R →+* R) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) : CenteredVal R x y :=
  let c : ℝ := attractionReal φ x y hm h2 hφx hφy v
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (attractionReal_ge_two φ x y hm h2 hφx hφy v)
  let scaled : RealVal R := (v.1.toRealVal.pull φ).scale c⁻¹ (inv_pos.mpr hc_pos)
  have hmin : min (scaled x) (scaled y) = (1 : WithTop ℝ) := by
    rcases min_choice (v.1 (φ x)) (v.1 (φ y)) with h | h
    · have hlx : scaled x = 1 := by
        rw [pull_scale_apply, ← h, ← attractionReal_coe φ x y hm h2 hφx hφy v, WithTop.map_coe,
          inv_mul_cancel₀ hc_pos.ne', WithTop.coe_one]
      have hly : 1 ≤ scaled y := by
        rw [pull_scale_apply]
        have hle : (c : WithTop ℝ) ≤ v.1 (φ y) := by
          rw [attractionReal_coe]; exact min_le_right _ _
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq, WithTop.map_coe, inv_mul_cancel₀ hc_pos.ne', WithTop.coe_one]
        · cases hvy : v.1 (φ y) with
          | top => simp
          | coe r =>
            rw [hvy] at hlt
            rw [WithTop.map_coe]
            have hlt' : c < r := WithTop.coe_lt_coe.mp hlt
            have hcr : 1 ≤ c⁻¹ * r := (one_le_inv_mul₀ hc_pos).mpr hlt'.le
            exact WithTop.coe_le_coe.mpr hcr
      rw [hlx, min_eq_left hly]
    · have hly : scaled y = 1 := by
        rw [pull_scale_apply, ← h, ← attractionReal_coe φ x y hm h2 hφx hφy v, WithTop.map_coe,
          inv_mul_cancel₀ hc_pos.ne', WithTop.coe_one]
      have hlx : 1 ≤ scaled x := by
        rw [pull_scale_apply]
        have hle : (c : WithTop ℝ) ≤ v.1 (φ x) := by
          rw [attractionReal_coe]; exact min_le_left _ _
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq, WithTop.map_coe, inv_mul_cancel₀ hc_pos.ne', WithTop.coe_one]
        · cases hvx : v.1 (φ x) with
          | top => simp
          | coe r =>
            rw [hvx] at hlt
            rw [WithTop.map_coe]
            have hlt' : c < r := WithTop.coe_lt_coe.mp hlt
            have hcr : 1 ≤ c⁻¹ * r := (one_le_inv_mul₀ hc_pos).mpr hlt'.le
            exact WithTop.coe_le_coe.mpr hcr
      rw [hly, min_eq_right hlx]
  { toRealVal := scaled
    hx := by rcases min_choice (scaled x) (scaled y) with h | h
             · change 1 ≤ scaled x; rw [← h, hmin]
             · change 1 ≤ scaled x; rw [← hmin]; exact min_le_left _ _
    hy := by rcases min_choice (scaled x) (scaled y) with h | h
             · change 1 ≤ scaled y; rw [← hmin]; exact min_le_right _ _
             · change 1 ≤ scaled y; rw [← h, hmin]
    norm := by rcases min_choice (scaled x) (scaled y) with h | h
               · exact Or.inl (h.symm.trans hmin)
               · exact Or.inr (h.symm.trans hmin) }

theorem isProperVal_pushVal (φ : R →+* R) (hφ_inj : Function.Injective φ)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) :
    IsProperVal (pushVal φ x y hm h2 hφx hφy v) := by
  rw [IsProperVal, eq_bot_iff]
  intro a ha
  rw [RealVal.mem_topIdeal_iff] at ha
  change WithTop.map ((attractionReal φ x y hm h2 hφx hφy v)⁻¹ * ·) (v.1 (φ a)) = ⊤ at ha
  have htop : v.1 (φ a) = ⊤ := by
    cases h : v.1 (φ a) with
    | top => rfl
    | coe r => rw [h, WithTop.map_coe] at ha; exact absurd ha WithTop.coe_ne_top
  have hφa0 : φ a = 0 := (Submodule.mem_bot R).mp (v.2 ▸ htop)
  have ha0 : a = 0 := hφ_inj (hφa0.trans (map_zero φ).symm)
  rw [Submodule.mem_bot, ha0]

/-- Normalized pushforward on the proper subtree `V₁`. -/
def pushProper (φ : R →+* R) (hφ_inj : Function.Injective φ) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) : ProperCenteredVal R x y :=
  ⟨pushVal φ x y hm h2 hφx hφy v, isProperVal_pushVal φ hφ_inj hm h2 hφx hφy v⟩

theorem pushVal_apply (φ : R →+* R) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (v : ProperCenteredVal R x y) (a : R) :
    pushVal φ x y hm h2 hφx hφy v a =
      WithTop.map ((attractionReal φ x y hm h2 hφx hφy v)⁻¹ * ·) (v.1 (φ a)) := rfl

/-- Weak continuity of the attraction rate `v ↦ c(g, v)`. -/
theorem continuous_attractionReal (φ : R →+* R) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0) :
    Continuous (attractionReal φ x y hm h2 hφx hφy) := by
  rw [continuous_iff_continuousAt]
  intro v
  set m₀ : ℝ := attractionReal φ x y hm h2 hφx hφy v
  have hmin_cont : Continuous (fun w : ProperCenteredVal R x y => rawMin φ x y w.1) :=
    ((CenteredVal.continuous_eval (φ x)).min (CenteredVal.continuous_eval (φ y))).comp
      continuous_subtype_val
  change Tendsto (attractionReal φ x y hm h2 hφx hφy) (𝓝 v) (𝓝 m₀)
  rw [tendsto_order]
  constructor
  · intro r hr
    set δ : ℝ := (m₀ - r) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hm₀_eq : attractionReal φ x y hm h2 hφx hφy v = m₀ := rfl
    have hmem : v ∈ (fun w : ProperCenteredVal R x y => rawMin φ x y w.1) ⁻¹'
        Set.Ioo ((m₀ - δ : ℝ) : WithTop ℝ) ((m₀ + δ : ℝ) : WithTop ℝ) := by
      change (↑(m₀ - δ) : WithTop ℝ) < rawMin φ x y v.1 ∧ rawMin φ x y v.1 < ↑(m₀ + δ)
      unfold rawMin
      have hcoe : min (v.1 (φ x)) (v.1 (φ y)) = (m₀ : WithTop ℝ) := by
        rw [← hm₀_eq]; exact (attractionReal_coe φ x y hm h2 hφx hφy v).symm
      rw [hcoe]
      have h1 : m₀ - δ < m₀ := by dsimp only [δ]; linarith
      have h2 : m₀ < m₀ + δ := by dsimp only [δ]; linarith
      exact ⟨WithTop.coe_lt_coe.mpr h1, WithTop.coe_lt_coe.mpr h2⟩
    filter_upwards [(IsOpen.preimage hmin_cont isOpen_Ioo).mem_nhds hmem] with w hw
    change (↑(m₀ - δ) : WithTop ℝ) < rawMin φ x y w.1 ∧ rawMin φ x y w.1 < ↑(m₀ + δ) at hw
    have hcoe_w : min (w.1 (φ x)) (w.1 (φ y)) = (attractionReal φ x y hm h2 hφx hφy w : WithTop ℝ) :=
      (attractionReal_coe φ x y hm h2 hφx hφy w).symm
    unfold rawMin at hw
    rw [hcoe_w] at hw
    have hlo : m₀ - δ < attractionReal φ x y hm h2 hφx hφy w := WithTop.coe_lt_coe.mp hw.1
    dsimp only [δ] at hlo; linarith
  · intro r hr
    set δ : ℝ := (r - m₀) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hm₀_eq : attractionReal φ x y hm h2 hφx hφy v = m₀ := rfl
    have hmem : v ∈ (fun w : ProperCenteredVal R x y => rawMin φ x y w.1) ⁻¹'
        Set.Ioo ((m₀ - δ : ℝ) : WithTop ℝ) ((m₀ + δ : ℝ) : WithTop ℝ) := by
      change (↑(m₀ - δ) : WithTop ℝ) < rawMin φ x y v.1 ∧ rawMin φ x y v.1 < ↑(m₀ + δ)
      unfold rawMin
      have hcoe : min (v.1 (φ x)) (v.1 (φ y)) = (m₀ : WithTop ℝ) := by
        rw [← hm₀_eq]; exact (attractionReal_coe φ x y hm h2 hφx hφy v).symm
      rw [hcoe]
      have h1 : m₀ - δ < m₀ := by dsimp only [δ]; linarith
      have h2 : m₀ < m₀ + δ := by dsimp only [δ]; linarith
      exact ⟨WithTop.coe_lt_coe.mpr h1, WithTop.coe_lt_coe.mpr h2⟩
    filter_upwards [(IsOpen.preimage hmin_cont isOpen_Ioo).mem_nhds hmem] with w hw
    change (↑(m₀ - δ) : WithTop ℝ) < rawMin φ x y w.1 ∧ rawMin φ x y w.1 < ↑(m₀ + δ) at hw
    have hcoe_w : min (w.1 (φ x)) (w.1 (φ y)) = (attractionReal φ x y hm h2 hφx hφy w : WithTop ℝ) :=
      (attractionReal_coe φ x y hm h2 hφx hφy w).symm
    unfold rawMin at hw
    rw [hcoe_w] at hw
    have hhi : attractionReal φ x y hm h2 hφx hφy w < m₀ + δ := WithTop.coe_lt_coe.mp hw.2
    dsimp only [δ] at hhi; linarith

/-- Weak continuity of the normalized pushforward `g_• : V₁ → V₁`. -/
theorem continuous_pushProper (φ : R →+* R) (hφ_inj : Function.Injective φ) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0) :
    Continuous (pushProper φ hφ_inj x y hm h2 hφx hφy) := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def]
  change Continuous (pushVal φ x y hm h2 hφx hφy)
  rw [CenteredVal.continuous_centeredVal_iff]
  intro a
  rw [continuous_iff_continuousAt]
  intro v₀
  set c₀ : ℝ := attractionReal φ x y hm h2 hφx hφy v₀
  have hc₀_ge2 : 2 ≤ c₀ := attractionReal_ge_two φ x y hm h2 hφx hφy v₀
  have hc₀_pos : 0 < c₀ := by linarith
  have hc_cont : Continuous (attractionReal φ x y hm h2 hφx hφy) :=
    continuous_attractionReal φ x y hm h2 hφx hφy
  have ha_cont : Continuous (fun v : ProperCenteredVal R x y => v.1 (φ a)) :=
    (CenteredVal.continuous_eval (φ a)).comp continuous_subtype_val
  cases hv₀ : v₀.1 (φ a) with
  | top =>
    have htop : pushVal φ x y hm h2 hφx hφy v₀ a = ⊤ := by
      rw [pushVal_apply, hv₀, WithTop.map_top]
    rw [ContinuousAt, htop, tendsto_order]
    constructor
    · intro b hb
      cases b with
      | top => exact absurd hb (by simp)
      | coe B =>
        let M : ℝ := max 0 (B * (2 * c₀)) + 1
        let W : Set (ProperCenteredVal R x y) :=
          {v | attractionReal φ x y hm h2 hφx hφy v < 2 * c₀ ∧ (M : WithTop ℝ) < v.1 (φ a)}
        have hW_open : IsOpen W :=
          (isOpen_lt hc_cont continuous_const).inter (isOpen_lt continuous_const ha_cont)
        have hv₀_W : v₀ ∈ W := by
          refine ⟨by linarith, ?_⟩
          rw [hv₀]; exact WithTop.coe_lt_top _
        refine Filter.eventually_of_mem (hW_open.mem_nhds hv₀_W) fun v hvmem => ?_
        change (B : WithTop ℝ) < WithTop.map ((attractionReal φ x y hm h2 hφx hφy v)⁻¹ * ·) (v.1 (φ a))
        have hc_pos : 0 < attractionReal φ x y hm h2 hφx hφy v :=
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (attractionReal_ge_two φ x y hm h2 hφx hφy v)
        cases hv : v.1 (φ a) with
        | top => rw [WithTop.map_top]; exact WithTop.coe_lt_top B
        | coe r =>
          rw [WithTop.map_coe, WithTop.coe_lt_coe]
          have hr_gt : M < r := by
            have h2 : M < r := by
              have := hvmem.2
              rw [hv] at this
              exact WithTop.coe_lt_coe.mp this
            exact h2
          have hc_lt : attractionReal φ x y hm h2 hφx hφy v < 2 * c₀ := hvmem.1
          have hM_pos : 0 < M := by
            dsimp only [M]; linarith [le_max_left (0 : ℝ) (B * (2 * c₀))]
          have hinv : (2 * c₀)⁻¹ ≤ (attractionReal φ x y hm h2 hφx hφy v)⁻¹ :=
            inv_anti₀ hc_pos hc_lt.le
          have hB_lt : B < (2 * c₀)⁻¹ * M := by
            have h2c_pos : 0 < 2 * c₀ := by positivity
            have h2' : B * (2 * c₀) < M := by
              dsimp only [M]
              exact lt_of_le_of_lt (le_max_right 0 (B * (2 * c₀))) (by linarith)
            rcases le_or_gt 0 B with hB_nn | hB_neg
            · calc B = B * (2 * c₀) * (2 * c₀)⁻¹ := (mul_inv_cancel_right₀ h2c_pos.ne' B).symm
                _ < M * (2 * c₀)⁻¹ := mul_lt_mul_of_pos_right h2' (inv_pos.mpr h2c_pos)
                _ = (2 * c₀)⁻¹ * M := mul_comm _ _
            · exact hB_neg.trans (mul_pos (inv_pos.mpr h2c_pos) hM_pos)
          have hmid : (2 * c₀)⁻¹ * M ≤ (attractionReal φ x y hm h2 hφx hφy v)⁻¹ * M :=
            mul_le_mul_of_nonneg_right hinv hM_pos.le
          have hhi : (attractionReal φ x y hm h2 hφx hφy v)⁻¹ * M <
              (attractionReal φ x y hm h2 hφx hφy v)⁻¹ * r :=
            mul_lt_mul_of_pos_left hr_gt (inv_pos.mpr hc_pos)
          exact lt_of_lt_of_le hB_lt (le_trans hmid hhi.le)
    · intro b hb; exact absurd hb (not_top_lt)
  | coe y₀ =>
    set w₀ : ℝ := c₀⁻¹ * y₀
    have hval₀ : pushVal φ x y hm h2 hφx hφy v₀ a = (w₀ : WithTop ℝ) := by
      rw [pushVal_apply, hv₀, WithTop.map_coe]
    let f_val : ProperCenteredVal R x y → ℝ := fun v => WithTop.untopD 0 (v.1 (φ a))
    have hf_cont : ContinuousAt f_val v₀ := by
      rw [ContinuousAt, tendsto_order]
      have hf₀ : f_val v₀ = y₀ := by simp [f_val, hv₀]
      constructor
      · intro B hB
        rw [hf₀] at hB
        have hev1 : ∀ᶠ v in 𝓝 v₀, v.1 (φ a) < ((y₀ + 1 : ℝ) : WithTop ℝ) := by
          refine (ha_cont.continuousAt (x := v₀)).eventually
            (isOpen_Iio.mem_nhds ?_)
          change v₀.1 (φ a) < _
          rw [hv₀, WithTop.coe_lt_coe]; linarith
        have hev2 : ∀ᶠ v in 𝓝 v₀, ((B : ℝ) : WithTop ℝ) < v.1 (φ a) := by
          refine (ha_cont.continuousAt (x := v₀)).eventually
            (isOpen_Ioi.mem_nhds ?_)
          change ((B : ℝ) : WithTop ℝ) < v₀.1 (φ a)
          rw [hv₀, WithTop.coe_lt_coe]; exact hB
        filter_upwards [hev1, hev2] with v hv1 hv2
        cases hv : v.1 (φ a) with
        | top =>
          rw [hv] at hv1; exact absurd hv1 (not_top_lt)
        | coe r =>
          rw [hv, WithTop.coe_lt_coe] at hv2
          simp only [f_val, hv, WithTop.untopD_coe]
          exact hv2
      · intro B hB
        rw [hf₀] at hB
        have hev1 : ∀ᶠ v in 𝓝 v₀, v.1 (φ a) < ((B : ℝ) : WithTop ℝ) := by
          refine (ha_cont.continuousAt (x := v₀)).eventually
            (isOpen_Iio.mem_nhds ?_)
          change v₀.1 (φ a) < _
          rw [hv₀, WithTop.coe_lt_coe]; exact hB
        have hev2 : ∀ᶠ v in 𝓝 v₀, ((y₀ - 1 : ℝ) : WithTop ℝ) < v.1 (φ a) := by
          refine (ha_cont.continuousAt (x := v₀)).eventually
            (isOpen_Ioi.mem_nhds ?_)
          change ((y₀ - 1 : ℝ) : WithTop ℝ) < v₀.1 (φ a)
          rw [hv₀, WithTop.coe_lt_coe]; linarith
        filter_upwards [hev1, hev2] with v hv1 hv2
        cases hv : v.1 (φ a) with
        | top =>
          rw [hv] at hv1; exact absurd hv1 (not_top_lt)
        | coe r =>
          rw [hv, WithTop.coe_lt_coe] at hv1
          simp only [f_val, hv, WithTop.untopD_coe]
          exact hv1
    have hprod_cont : ContinuousAt (fun v => (attractionReal φ x y hm h2 hφx hφy v)⁻¹ * f_val v) v₀ :=
      (hc_cont.continuousAt.inv₀ hc₀_pos.ne').mul hf_cont
    have hprod_eq : (attractionReal φ x y hm h2 hφx hφy v₀)⁻¹ * f_val v₀ = w₀ := by
      dsimp only [f_val, w₀]
      have hc₀_eq : attractionReal φ x y hm h2 hφx hφy v₀ = c₀ := rfl
      rw [hc₀_eq, hv₀]
      simp
    rw [ContinuousAt, hval₀]
    have hprod_coe : Tendsto (fun v => (((attractionReal φ x y hm h2 hφx hφy v)⁻¹ * f_val v : ℝ) : WithTop ℝ))
        (𝓝 v₀) (𝓝 (w₀ : WithTop ℝ)) :=
      (WithTop.continuous_coe.tendsto _).comp (hprod_eq ▸ hprod_cont)
    refine hprod_coe.congr' ?_
    have hev_nt : ∀ᶠ v in 𝓝 v₀, v.1 (φ a) < ((y₀ + 1 : ℝ) : WithTop ℝ) := by
      refine (ha_cont.continuousAt (x := v₀)).eventually (isOpen_Iio.mem_nhds ?_)
      change v₀.1 (φ a) < _
      rw [hv₀, WithTop.coe_lt_coe]; linarith
    filter_upwards [hev_nt] with v hvU
    cases hv : v.1 (φ a) with
    | top => rw [hv] at hvU; exact absurd hvU (not_top_lt)
    | coe r =>
      rw [pushVal_apply, hv, WithTop.map_coe]
      simp [f_val, hv]

omit [IsLocalRing R] in
theorem ringHom_pow_injective {φ : R →+* R} (hφ : Function.Injective φ) (k : ℕ) :
    Function.Injective (φ ^ k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
    rw [pow_succ]
    exact ih.comp hφ

omit [IsLocalRing R] in
theorem ringHom_pow_ne_zero {φ : R →+* R} (hφ : Function.Injective φ) {a : R}
    (ha : a ≠ 0) (k : ℕ) : (φ ^ k) a ≠ 0 := fun h0 =>
  ha ((ringHom_pow_injective hφ k) (h0.trans (map_zero _).symm))

/-- Cocycle identity for iterated attraction rates:
`c(g^{k+1}, v) = c(g^k, v) * c(g, g_•(g^k) v)`. -/
theorem attractionReal_pow_succ (φ : R →+* R) (hφ_inj : Function.Injective φ) (x y : R)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) (v : ProperCenteredVal R x y) :
    attractionReal (φ ^ (k + 1)) x y hm (map_pow_le_sq φ hm h2 (k + 1) (by omega))
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) (k + 1))
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) (k + 1)) v =
      attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v *
        attractionReal φ x y hm h2 hφx hφy
          (pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk)
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) := by
  have hc_pos : 0 < attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v :=
    lt_of_lt_of_le (by norm_num)
      (attractionReal_ge_two (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v)
  rw [← WithTop.coe_inj, WithTop.coe_mul, attractionReal_coe]
  have hstep : ∀ z : R,
      v.1 ((φ ^ (k + 1)) z) =
        (attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v : WithTop ℝ) *
          (pushVal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) (φ z) := by
    intro z
    rw [pushVal_apply]
    have hφk_pos : 0 < attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v := hc_pos
    have hcomp : v.1 ((φ ^ (k + 1)) z) = v.1 ((φ ^ k) (φ z)) := by rw [pow_succ]; rfl
    cases hvz : v.1 ((φ ^ k) (φ z)) with
    | top =>
      have hne0 : (attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v : WithTop ℝ) ≠ 0 :=
        ne_of_gt (WithTop.coe_lt_coe.mpr hc_pos)
      rw [hcomp, hvz, WithTop.map_top, WithTop.mul_top hne0]
    | coe r =>
      rw [hcomp, hvz, WithTop.map_coe, ← WithTop.coe_mul]
      congr 1
      field_simp [hφk_pos.ne']
  have hmul_min : ∀ (u w : WithTop ℝ) (c : ℝ), 0 ≤ c →
      (c : WithTop ℝ) * min u w = min ((c : WithTop ℝ) * u) ((c : WithTop ℝ) * w) := by
    intro u w c hc
    have hmono : ∀ a b : WithTop ℝ, a ≤ b → (c : WithTop ℝ) * a ≤ (c : WithTop ℝ) * b := by
      intro a b hab
      cases a with
      | top =>
        cases b with
        | top => exact le_rfl
        | coe y => exact absurd hab (by simp)
      | coe x =>
        cases b with
        | top =>
          by_cases hc0 : c = 0
          · subst hc0; simp
          · have hne0 : (c : WithTop ℝ) ≠ 0 := fun h0 => hc0 (WithTop.coe_eq_zero.mp h0)
            rw [WithTop.mul_top hne0]
            exact le_top
        | coe y =>
          rw [← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_le_coe]
          exact mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp hab) hc
    rcases min_choice u w with h | h
    · have hle : u ≤ w := by rw [← h]; exact min_le_right u w
      rw [h, min_eq_left (hmono u w hle)]
    · have hle : w ≤ u := by rw [← h]; exact min_le_left u w
      rw [h, min_eq_right (hmono w u hle)]
  have hc_ge2 : 2 ≤ attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v :=
    attractionReal_ge_two (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v
  have hc_nn : 0 ≤ attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v :=
    le_trans (by norm_num) hc_ge2
  have hcoe_push : min ((pushVal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) (φ x))
      ((pushVal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) (φ y)) =
      (attractionReal φ x y hm h2 hφx hφy
        (pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) : WithTop ℝ) := by
    change min ((pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v).1 (φ x))
        ((pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v).1 (φ y)) = _
    exact (attractionReal_coe φ x y hm h2 hφx hφy _).symm
  symm
  rw [hstep x, hstep y, ← hmul_min _ _ _ hc_nn, hcoe_push, mul_comm, ← WithTop.coe_mul, mul_comm]

end Action

/-! ## Part 4: Valuation ideals, algebraic colength, superadditivity, and `eq:skew` -/

section VolumeAndSkew

variable {R : Type} [CommRing R]

/-- The valuation ideal `I_t(v) = {a : R | t ≤ v a}` for a real-valued valuation `v`. -/
def idealGe (v : RealVal R) (t : ℝ) : Ideal R where
  carrier := {a : R | (t : WithTop ℝ) ≤ v a}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (le_min ha hb).trans (v.map_add a b)
  smul_mem' r {a} ha := by
    change (t : WithTop ℝ) ≤ v (r * a)
    rw [v.map_mul]
    exact ha.trans (le_add_of_nonneg_left (v.nn r))

theorem mem_idealGe_iff (v : RealVal R) (t : ℝ) (a : R) :
    a ∈ idealGe v t ↔ (t : WithTop ℝ) ≤ v a := Iff.rfl

theorem idealGe_antitone (v : RealVal R) {s t : ℝ} (hst : s ≤ t) :
    idealGe v t ≤ idealGe v s := fun _ ha =>
  (WithTop.coe_le_coe.mpr hst).trans ha

theorem idealGe_mul_le (v : RealVal R) (s t : ℝ) :
    idealGe v s * idealGe v t ≤ idealGe v (s + t) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [mem_idealGe_iff, v.map_mul, WithTop.coe_add]
  exact add_le_add ha hb

theorem maximalIdeal_le_idealGe_one [IsLocalRing R] {x y : R}
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R)) (v : CenteredVal R x y) :
    maximalIdeal R ≤ idealGe v.toRealVal 1 := fun _ ha =>
  v.one_le_of_mem_maximalIdeal hm ha

theorem pow_maximalIdeal_le_idealGe [IsLocalRing R] {x y : R}
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R)) (v : CenteredVal R x y) (n : ℕ) :
    maximalIdeal R ^ n ≤ idealGe v.toRealVal (n : ℝ) := by
  induction n with
  | zero =>
    intro a _
    change ((0 : ℕ) : WithTop ℝ) ≤ v a
    rw [Nat.cast_zero]
    exact v.toRealVal.nn a
  | succ n ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih (maximalIdeal_le_idealGe_one hm v)).trans ?_
    simpa [Nat.cast_succ] using idealGe_mul_le v.toRealVal (n : ℝ) 1

/-- Algebraic colength `ℓ(v, t) := Module.length R (R ⧸ idealGe v t) : ℕ∞`. -/
def colength (v : RealVal R) (t : ℝ) : ℕ∞ :=
  Module.length R (R ⧸ idealGe v t)

theorem colength_antitone [IsNoetherianRing R] (v : RealVal R) {s t : ℝ} (hst : s ≤ t) :
    colength v s ≤ colength v t := by
  rw [colength, colength, Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti (idealGe_antitone v hst)

/-- Finiteness of algebraic colength on a 2D regular local ring for every `t : ℝ`. -/
theorem colength_ne_top [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (t : ℝ) :
    colength v.toRealVal t ≠ ⊤ := by
  let N : ℕ := max 1 (Nat.ceil t)
  have hfin_N : colength v.toRealVal (N : ℝ) ≠ ⊤ := by
    obtain ⟨rx, ry, hrx, hry, hne, he⟩ := regular_pair hdim
    have hle : (Ideal.span {rx}) ^ N ⊔ (Ideal.span {ry}) ^ N ≤ idealGe v.toRealVal (N : ℝ) := by
      have hpow : maximalIdeal R ^ N ≤ idealGe v.toRealVal (N : ℝ) :=
        pow_maximalIdeal_le_idealGe hm v N
      rw [he] at hpow
      exact (sup_le (Ideal.pow_right_mono le_sup_left N) (Ideal.pow_right_mono le_sup_right N)).trans hpow
    have hbox := length_box hrx hry hne N N
    rw [← he, (Module.length_eq_one_iff (R := R) (M := R ⧸ maximalIdeal R)).mpr
      (isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out), mul_one] at hbox
    have hcost_le : colength v.toRealVal (N : ℝ) ≤ (N : ℕ∞) * (N : ℕ∞) := by
      calc colength v.toRealVal (N : ℝ)
          = Order.coheight (idealGe v.toRealVal (N : ℝ)) := Module.length_quotient
        _ ≤ Order.coheight (Ideal.span {rx} ^ N ⊔ Ideal.span {ry} ^ N) := Order.coheight_anti hle
        _ = Module.length R (R ⧸ (Ideal.span {rx} ^ N ⊔ Ideal.span {ry} ^ N)) :=
            Module.length_quotient.symm
        _ = (N : ℕ∞) * (N : ℕ∞) := hbox
    exact ne_top_of_le_ne_top
      (by rw [← Nat.cast_mul]; exact WithTop.coe_ne_top) hcost_le
  have ht_le_N : t ≤ (N : ℝ) :=
    (Nat.le_ceil t).trans (by exact_mod_cast le_max_right 1 (Nat.ceil t))
  exact ne_top_of_le_ne_top hfin_N (colength_antitone v.toRealVal ht_le_N)

/-- **Minimal-valuation strict product lemma**: if `I` is a finitely generated ideal
admitting at least one element of finite valuation `v a ≠ ⊤`, `J < J'` are ideals of `R`, and
`J = idealGe v t` is a valuation ideal, then `I * J < I * J'` strictly. -/
theorem mul_lt_mul_of_lt_idealGe (v : RealVal R) (t : ℝ) {I J J' : Ideal R}
    (hI_fin : ∃ s : Finset R, I = Ideal.span (s : Set R) ∧ ∃ a ∈ s, v a ≠ ⊤)
    (hJ : J = idealGe v t) (hJJ' : J < J') :
    I * J < I * J' := by
  classical
  refine lt_of_le_of_ne (Ideal.mul_mono_right hJJ'.le) (fun heq => ?_)
  obtain ⟨r, hrJ', hrJ⟩ := SetLike.exists_of_lt hJJ'
  rw [hJ, mem_idealGe_iff, not_le] at hrJ
  obtain ⟨s, hs_span, a_f, ha_f, ha_f_ne⟩ := hI_fin
  have hs_ne : s.Nonempty := ⟨a_f, ha_f⟩
  have hmin_set : ∀ (T : Finset R), T.Nonempty → ∃ a₀ ∈ T, ∀ a ∈ T, v a₀ ≤ v a := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact absurd hT Finset.not_nonempty_empty
    | insert a T _ ih =>
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · refine ⟨a, Finset.mem_insert_self a ∅, fun b hb => ?_⟩
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hb'
        · exact le_rfl
        · exact absurd hb' (by simp)
      · obtain ⟨m, hmT, hm_le⟩ := ih hTne
        rcases le_total (v a) (v m) with hle | hle
        · refine ⟨a, Finset.mem_insert_self a T, fun b hb => ?_⟩
          rw [Finset.mem_insert] at hb
          rcases hb with rfl | hbT
          · exact le_rfl
          · exact hle.trans (hm_le b hbT)
        · refine ⟨m, Finset.mem_insert_of_mem hmT, fun b hb => ?_⟩
          rw [Finset.mem_insert] at hb
          rcases hb with rfl | hbT
          · exact hle
          · exact hm_le b hbT
  obtain ⟨a₀, ha₀_s, ha₀_min⟩ := hmin_set s hs_ne
  have ha₀_ne_top : v a₀ ≠ ⊤ := fun htop => ha_f_ne (top_unique (htop ▸ ha₀_min a_f ha_f))
  have hval_ge : ∀ (T : Finset R), (∀ a ∈ T, v a₀ ≤ v a) →
      ∀ x ∈ Ideal.span (T : Set R) * idealGe v t, v a₀ + (t : WithTop ℝ) ≤ v x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ x hx
      rw [Finset.coe_empty, Ideal.span_empty, Submodule.bot_mul, Submodule.mem_bot] at hx
      rw [hx, v.map_zero]; exact le_top
    | insert a T ha ih =>
      intro hT x hx
      rw [Finset.coe_insert, Ideal.span_insert, ← Submodule.add_eq_sup, add_mul] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      refine (le_min ?_ (ih (fun b hb => hT b (Finset.mem_insert_of_mem hb)) z hz)).trans
        (v.map_add y z)
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro u hu b hb
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
        calc v a₀ + (t : WithTop ℝ) = (0 + v a₀) + (t : WithTop ℝ) := by rw [zero_add]
          _ ≤ (v c + v a) + v b :=
              add_le_add (add_le_add (v.nn c) (hT a (Finset.mem_insert_self a T))) hb
          _ = v (c * a * b) := by rw [v.map_mul, v.map_mul]
      · intro u₁ u₂ h₁ h₂
        exact (le_min h₁ h₂).trans (v.map_add u₁ u₂)
  have ha₀_I : a₀ ∈ I := by
    rw [hs_span]; exact Ideal.subset_span (Finset.mem_coe.mpr ha₀_s)
  have hge : v a₀ + (t : WithTop ℝ) ≤ v (r * a₀) := by
    have hmem : r * a₀ ∈ Ideal.span (s : Set R) * idealGe v t := by
      rw [← hs_span, ← hJ, heq, mul_comm]
      exact Ideal.mul_mem_mul hrJ' ha₀_I
    exact hval_ge s (fun a ha => ha₀_min a ha) (r * a₀) hmem
  rw [v.map_mul, add_comm (v r) (v a₀)] at hge
  have hrt : (t : WithTop ℝ) ≤ v r :=
    (WithTop.add_le_add_iff_left ha₀_ne_top).mp hge
  exact not_lt_of_ge hrt hrJ

/-- Helper: length additivity for a pair of ideals `I ≤ J` in a Noetherian ring. -/
private theorem length_quotient_ideal_add [IsNoetherianRing R] {I J : Ideal R} (hIJ : I ≤ J) :
    Module.length R (R ⧸ I) = Module.length R (R ⧸ J) + Module.length R (J ⧸ I.submoduleOf J) := by
  let p : J →ₗ[R] (R ⧸ I) := (Ideal.Quotient.mkₐ R I).toLinearMap.comp (Submodule.subtype J)
  let f : (J ⧸ I.submoduleOf J) →ₗ[R] (R ⧸ I) :=
    Submodule.liftQ (I.submoduleOf J) p (fun x hx => by
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk I x.1 = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx)
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) :=
    Submodule.liftQ I (Ideal.Quotient.mkₐ R J).toLinearMap (fun a ha => by
      rw [LinearMap.mem_ker]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hIJ ha))
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (I.submoduleOf J) q
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((Ideal.Quotient.eq_zero_iff_mem).mp (LinearMap.mem_ker.mp hq))
  have hg_surj : Function.Surjective g := fun q => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk I r, rfl⟩
  have hex : Function.Exact f g := by
    intro q
    constructor
    · intro hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hgr : Ideal.Quotient.mk J r = 0 := hq
      have hrJ : r ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hgr
      exact ⟨Submodule.Quotient.mk ⟨r, hrJ⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (I.submoduleOf J) x
      rw [LinearMap.mem_ker.mp (show f (Submodule.mkQ (I.submoduleOf J) y) ∈ LinearMap.ker g from by
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk J y.1 = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr y.2)]
  rw [add_comm]
  exact Module.length_eq_add_of_exact f g hf_inj hg_surj hex

/-- Monotonicity of `Order.coheight` (`Module.length R (R ⧸ ·)`) on ideals in a Noetherian ring. -/
private theorem length_quotient_mono [IsNoetherianRing R] {I J : Ideal R} (hIJ : I ≤ J) :
    Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ I) := by
  rw [length_quotient_ideal_add hIJ]
  exact le_add_of_nonneg_right (zero_le (α := ℕ∞))

/-- **Superadditivity of algebraic colength**: for `m, n : ℕ` with `1 ≤ m` and `1 ≤ n`,
`colength v m + colength v n ≤ colength v (m + n)` whenever `colength v n ≠ ⊤`. -/
theorem colength_add_ge [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] {x y : R}
    (_hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (hv : IsProperVal v) {m n : ℕ} (_hm1 : 1 ≤ m) (_hn1 : 1 ≤ n)
    (hfin_m : colength v.toRealVal (m : ℝ) ≠ ⊤)
    (hfin_n : colength v.toRealVal (n : ℝ) ≠ ⊤)
    (hfin_mn : colength v.toRealVal ((m + n : ℕ) : ℝ) ≠ ⊤) :
    colength v.toRealVal (m : ℝ) + colength v.toRealVal (n : ℝ) ≤
      colength v.toRealVal ((m + n : ℕ) : ℝ) := by
  have _ := hfin_m
  have _ := hfin_mn
  let Im : Ideal R := idealGe v.toRealVal (m : ℝ)
  let In : Ideal R := idealGe v.toRealVal (n : ℝ)
  let Imn : Ideal R := idealGe v.toRealVal ((m + n : ℕ) : ℝ)
  have hImn_le : Imn ≤ Im :=
    idealGe_antitone v.toRealVal (s := (m : ℝ)) (t := ((m + n : ℕ) : ℝ))
      (Nat.cast_le.mpr (Nat.le_add_right m n))
  have hz_ex : ∃ z : R, v z = 1 := by
    rcases v.norm with hvx | hvy
    · exact ⟨x, hvx⟩
    · exact ⟨y, hvy⟩
  obtain ⟨z, hvz⟩ := hz_ex
  have hvz_pow : ∀ k : ℕ, v.toRealVal (z ^ k) = ((k : ℝ) : WithTop ℝ) := by
    intro k
    induction k with
    | zero => simp [v.toRealVal.map_one]
    | succ k ih =>
      rw [pow_succ, v.toRealVal.map_mul, ih]
      have h1 : v.toRealVal z = ((1 : ℝ) : WithTop ℝ) := hvz
      rw [h1, ← WithTop.coe_add, ← Nat.cast_add_one]
  let zm : R := z ^ m
  have hzm_mem : zm ∈ Im := by
    change ((m : ℝ) : WithTop ℝ) ≤ v.toRealVal zm
    rw [hvz_pow m]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin_n
  have hkt : colength v.toRealVal (n : ℝ) = (k : ℕ∞) := hk.symm
  have hex_series : ∃ p : LTSeries (Submodule R (R ⧸ In)), p.last = ⊤ ∧ p.length = k := by
    have hht : Order.height (⊤ : Submodule R (R ⧸ In)) = (k : ℕ∞) := by
      rw [← Module.length_eq_height]; exact hkt
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨RelSeries.singleton _ (⊤ : Submodule R (R ⧸ In)), rfl, rfl⟩
    · by_contra hall
      push Not at hall
      have hle : Order.height (⊤ : Submodule R (R ⧸ In)) ≤ ((k - 1 : ℕ) : ℕ∞) := by
        rw [Order.height_eq_iSup_last_eq]
        refine iSup_le fun p => iSup_le fun hp => ?_
        have hne : p.length ≠ k := hall p hp
        have hle_k : (p.length : ℕ∞) ≤ (k : ℕ∞) := by
          have h := Order.length_le_height_last (p := p)
          rw [hp] at h
          exact hht ▸ h
        have hlt_nat : p.length < k := lt_of_le_of_ne (WithTop.coe_le_coe.mp hle_k) hne
        exact WithTop.coe_le_coe.mpr (show p.length ≤ k - 1 by omega)
      have hlt_k : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) :=
        WithTop.coe_lt_coe.mpr (Nat.sub_lt hk_pos Nat.one_pos)
      rw [hht] at hle
      exact not_lt_of_ge hle hlt_k
  obtain ⟨p, hp_last, hp_len⟩ := hex_series
  let liftIdeal : Submodule R (R ⧸ In) → Ideal R := fun N =>
    { carrier := {r : R | Ideal.Quotient.mk In r ∈ N}
      zero_mem' := by change Ideal.Quotient.mk In 0 ∈ N; rw [map_zero]; exact N.zero_mem
      add_mem' := fun {a b} ha hb => by
        change Ideal.Quotient.mk In (a + b) ∈ N; rw [map_add]; exact N.add_mem ha hb
      smul_mem' := fun c {a} ha => by
        change Ideal.Quotient.mk In (c * a) ∈ N
        have hsm : Ideal.Quotient.mk In (c * a) = c • Ideal.Quotient.mk In a := by
          rw [Algebra.smul_def, map_mul]; rfl
        rw [hsm]; exact N.smul_mem c ha }
  have hlift_mono : Monotone liftIdeal := fun _ _ h r hr => h hr
  have hlift_bot : liftIdeal ⊥ = In := by
    ext r
    change Ideal.Quotient.mk In r ∈ (⊥ : Submodule R (R ⧸ In)) ↔ r ∈ In
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  have hfactor : ∀ (J : Ideal R) (u : R), u ∈ Ideal.span {zm} * J → ∃ c ∈ J, u = zm * c := by
    intro J u hu
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      exact ⟨r * b, J.mul_mem_left r hb, by ring⟩
    · rintro a b ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
      exact ⟨c₁ + c₂, J.add_mem hc₁ hc₂, by ring⟩
  let M := ↥Im ⧸ Imn.submoduleOf Im
  let subIm : Submodule R (R ⧸ In) → Submodule R ↥Im :=
    fun N => Submodule.comap Im.subtype (↑(Ideal.span {zm} * liftIdeal N) : Submodule R R)
  let φ : Submodule R (R ⧸ In) → Submodule R M := fun N =>
    Submodule.map (Imn.submoduleOf Im).mkQ (subIm N)
  have hφ_mono : Monotone φ := fun _ _ h =>
    Submodule.map_mono (Submodule.comap_mono (Ideal.mul_mono_right (hlift_mono h)))
  have hφ_strict : StrictMono φ := by
    intro N₁ N₂ hlt
    refine lt_of_le_of_ne (hφ_mono hlt.le) fun heq => ?_
    obtain ⟨q₁, hq₁, hq₂⟩ := SetLike.exists_of_lt hlt
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    have hrN₂ : r ∈ liftIdeal N₂ := hq₁
    have hrN₁ : r ∉ liftIdeal N₁ := hq₂
    have hzr_mem : zm * r ∈ Ideal.span {zm} * liftIdeal N₂ :=
      Ideal.mul_mem_mul (Ideal.subset_span rfl) hrN₂
    have hzr_Im : zm * r ∈ Im := Im.mul_mem_right r hzm_mem
    have hzr_mk : (Imn.submoduleOf Im).mkQ ⟨zm * r, hzr_Im⟩ ∈ φ N₂ :=
      ⟨⟨zm * r, hzr_Im⟩, hzr_mem, rfl⟩
    rw [← heq, Submodule.mem_map] at hzr_mk
    obtain ⟨⟨w, hwIm⟩, hwN₁, hw_eq⟩ := hzr_mk
    obtain ⟨c, hcN₁, hw_c⟩ := hfactor (liftIdeal N₁) w hwN₁
    have hdiff_mem : zm * (r - c) ∈ Imn := by
      have heq_d : zm * (r - c) = zm * r - w := by rw [hw_c]; ring
      rw [heq_d]
      have hsub_eq : (⟨zm * r - w, Im.sub_mem hzr_Im hwIm⟩ : ↥Im) = ⟨zm * r, hzr_Im⟩ - ⟨w, hwIm⟩ := rfl
      have hsub_zero : (Imn.submoduleOf Im).mkQ ⟨zm * r - w, Im.sub_mem hzr_Im hwIm⟩ = 0 := by
        rw [hsub_eq, map_sub, hw_eq, sub_self]
      exact (Submodule.Quotient.mk_eq_zero (Imn.submoduleOf Im)).mp hsub_zero
    have hrc_ne : r - c ≠ 0 := fun h0 => hrN₁ (by
      have : r = c := sub_eq_zero.mp h0
      rw [this]; exact hcN₁)
    have hrc_nt : v.toRealVal (r - c) ≠ ⊤ := fun htop => by
      have hmem : r - c ∈ v.toRealVal.topIdeal := htop
      rw [hv] at hmem
      exact hrc_ne ((Submodule.mem_bot R).mp hmem)
    have hval_ge : ((m : ℝ) : WithTop ℝ) + v.toRealVal (r - c) ≥ ((m + n : ℕ) : ℝ) := by
      have h1 : (((m + n : ℕ) : ℝ) : WithTop ℝ) ≤ v.toRealVal (zm * (r - c)) := hdiff_mem
      rw [v.toRealVal.map_mul, hvz_pow] at h1
      exact h1
    have hrc_ge : ((n : ℝ) : WithTop ℝ) ≤ v.toRealVal (r - c) := by
      rw [Nat.cast_add, WithTop.coe_add] at hval_ge
      exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp hval_ge
    have hrc_In : r - c ∈ In := hrc_ge
    have hr_in_N₁ : r ∈ liftIdeal N₁ := by
      have heq_r : r = c + (r - c) := by ring
      rw [heq_r]
      have hrc_lift : r - c ∈ liftIdeal N₁ := by
        rw [← hlift_bot] at hrc_In
        exact hlift_mono bot_le hrc_In
      exact (liftIdeal N₁).add_mem hcN₁ hrc_lift
    exact hrN₁ hr_in_N₁
  let p' : LTSeries (Submodule R M) := p.map (OrderHom.mk φ hφ_mono) hφ_strict
  have hM_ge_k : (k : ℕ∞) ≤ Module.length R M := by
    have h := Order.length_le_height_last (p := p')
    have htop_le : Order.height p'.last ≤ Order.height (⊤ : Submodule R M) :=
      Order.height_mono le_top
    calc (k : ℕ∞) = (p.length : ℕ∞) := by rw [hp_len]
      _ = (p'.length : ℕ∞) := by simp [p']
      _ ≤ Order.height p'.last := h
      _ ≤ Order.height (⊤ : Submodule R M) := htop_le
      _ = Module.length R M := (Module.length_eq_height R M).symm
  have hsplit := length_quotient_ideal_add hImn_le
  calc colength v.toRealVal (m : ℝ) + colength v.toRealVal (n : ℝ)
      = Module.length R (R ⧸ Im) + (k : ℕ∞) := by rw [hkt]; rfl
    _ ≤ Module.length R (R ⧸ Im) + Module.length R M := add_le_add le_rfl hM_ge_k
    _ = Module.length R (R ⧸ Imn) := hsplit.symm
    _ = colength v.toRealVal ((m + n : ℕ) : ℝ) := rfl

/-- **Finite-level skewness inequality**: for any `v ∈ V₁`, `φ` with `φ(m) ≤ m^2` and
`Module.length R (R ⧸ m.map φ) = d^2`, and any `n : ℕ`:
`colength v (c(g, v) * n) ≤ d^2 * colength (g_• v) n`. -/
theorem colength_skew [IsLocalRing R] [IsNoetherianRing R] {x y : R}
    (φ : R →+* R) (hflat : RingHom.Flat φ)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    {d : ℕ} (hlen : Module.length R (R ⧸ (maximalIdeal R).map φ) = (d : ℕ∞) ^ 2)
    (v : ProperCenteredVal R x y) (n : ℕ) :
    colength v.1.toRealVal ((attractionReal φ x y hm h2 hφx hφy v) * (n : ℝ)) ≤
      (d : ℕ∞) ^ 2 * colength (pushVal φ x y hm h2 hφx hφy v).toRealVal (n : ℝ) := by
  let c : ℝ := attractionReal φ x y hm h2 hφx hφy v
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (attractionReal_ge_two φ x y hm h2 hφx hφy v)
  let w : CenteredVal R x y := pushVal φ x y hm h2 hφx hφy v
  let I : Ideal R := idealGe w.toRealVal (n : ℝ)
  let J : Ideal R := idealGe v.1.toRealVal (c * (n : ℝ))
  have hI_le : I ≤ J.comap φ := by
    intro a ha
    rw [mem_idealGe_iff] at ha
    rw [Ideal.mem_comap, mem_idealGe_iff]
    change ((c * (n : ℝ) : ℝ) : WithTop ℝ) ≤ v.1 (φ a)
    cases hfa : v.1 (φ a) with
    | top => simp
    | coe r =>
      have hwa : w.toRealVal a = ((c⁻¹ * r : ℝ) : WithTop ℝ) := by
        change w a = _; rw [pushVal_apply, hfa, WithTop.map_coe]
      rw [hwa, WithTop.coe_le_coe] at ha
      rw [WithTop.coe_le_coe]
      calc c * (n : ℝ) ≤ c * (c⁻¹ * r) := mul_le_mul_of_nonneg_left ha hc_pos.le
        _ = r := by field_simp [hc_pos.ne']
  have hmap_le : I.map φ ≤ J := Ideal.map_le_iff_le_comap.mpr hI_le
  have hlen_J_le : Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ I.map φ) := by
    rw [Module.length_quotient, Module.length_quotient]
    exact Order.coheight_anti hmap_le
  have hlocal : IsLocalHom φ := ⟨fun a ha => by
    by_contra hnot
    have ham : a ∈ maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hnot)
    have hfa : φ a ∈ maximalIdeal R :=
      Ideal.pow_le_self (by decide : 2 ≠ 0) (h2 (Ideal.mem_map_of_mem φ ham))
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal (φ a)).mp hfa)) ha⟩
  have hlen_flat : Module.length R (R ⧸ I.map φ) =
      Module.length R (R ⧸ I) * Module.length R (R ⧸ (maximalIdeal R).map φ) :=
    @RingHom.Flat.length_map R R _ _ _ _ φ hlocal hflat I
  calc colength v.1.toRealVal (c * (n : ℝ))
      = Module.length R (R ⧸ J) := rfl
    _ ≤ Module.length R (R ⧸ I.map φ) := hlen_J_le
    _ = (d : ℕ∞) ^ 2 * colength w.toRealVal (n : ℝ) := by rw [hlen_flat, mul_comm, hlen]; rfl

/-! ### Fekete limit, volume `vol`, and skewness `α = 1 / vol` -/

/-- Exact shift-by-1 injection `I_s / I_{s+1} ↪ I_{s+1} / I_{s+2}` given by multiplication
by a uniformizer `z` with `v z = 1`. -/
private theorem length_quotient_step_mono_one [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (v : CenteredVal R x y) (s : ℝ) :
    Module.length R (↥(idealGe v.toRealVal s) ⧸ (idealGe v.toRealVal (s + 1)).submoduleOf _) ≤
      Module.length R (↥(idealGe v.toRealVal (s + 1)) ⧸ (idealGe v.toRealVal (s + 1 + 1)).submoduleOf _) := by
  have hz_ex : ∃ z : R, v z = 1 := by
    rcases v.norm with hvx | hvy
    · exact ⟨x, hvx⟩
    · exact ⟨y, hvy⟩
  obtain ⟨z, hvz⟩ := hz_ex
  let Is := idealGe v.toRealVal s
  let Is1 := idealGe v.toRealVal (s + 1)
  let Is2 := idealGe v.toRealVal (s + 1 + 1)
  have h1_coe : ((1 : ℝ) : WithTop ℝ) = 1 := rfl
  have hmul_1 : ∀ a ∈ Is, z * a ∈ Is1 := fun a ha => by
    change (((s + 1 : ℝ)) : WithTop ℝ) ≤ v.toRealVal (z * a)
    rw [v.toRealVal.map_mul, show v.toRealVal z = 1 from hvz, WithTop.coe_add, h1_coe,
      add_comm ((s : ℝ) : WithTop ℝ) 1]
    exact add_le_add (le_refl (1 : WithTop ℝ)) (show (s : WithTop ℝ) ≤ v.toRealVal a from ha)
  have hmul_2 : ∀ a ∈ Is1, z * a ∈ Is2 := fun a ha => by
    change (((s + 1 + 1 : ℝ)) : WithTop ℝ) ≤ v.toRealVal (z * a)
    rw [v.toRealVal.map_mul, show v.toRealVal z = 1 from hvz, WithTop.coe_add, h1_coe,
      add_comm ((s + 1 : ℝ) : WithTop ℝ) 1]
    exact add_le_add (le_refl (1 : WithTop ℝ)) (show ((s + 1 : ℝ) : WithTop ℝ) ≤ v.toRealVal a from ha)
  let f_s : ↥Is →ₗ[R] ↥Is1 :=
    { toFun := fun a => ⟨z * a.1, hmul_1 a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (mul_add z a.1 b.1)
      map_smul' := fun c a => Subtype.ext (by change z * (c * a.1) = c * (z * a.1); ring) }
  let μ : (↥Is ⧸ Is1.submoduleOf Is) →ₗ[R] (↥Is1 ⧸ Is2.submoduleOf Is1) :=
    Submodule.liftQ (Is1.submoduleOf Is) ((Is2.submoduleOf Is1).mkQ.comp f_s) (fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmul_2 a.1 ha)
  have hμ_inj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (Is1.submoduleOf Is) q
    have hmem : z * a.1 ∈ Is2 := (Submodule.Quotient.mk_eq_zero (Is2.submoduleOf Is1)).mp (LinearMap.mem_ker.mp hq)
    have ha1 : a.1 ∈ Is1 := by
      change (((s + 1 : ℝ)) : WithTop ℝ) ≤ v.toRealVal a.1
      have h1 : (((s + 1 + 1 : ℝ)) : WithTop ℝ) ≤ v.toRealVal (z * a.1) := hmem
      rw [v.toRealVal.map_mul, show v.toRealVal z = 1 from hvz, WithTop.coe_add,
        add_comm (1 : WithTop ℝ) (v.toRealVal a.1)] at h1
      exact (WithTop.add_le_add_iff_right WithTop.one_ne_top).mp h1
    exact (Submodule.Quotient.mk_eq_zero (Is1.submoduleOf Is)).mpr ha1
  let mapSub : Submodule R (↥Is ⧸ Is1.submoduleOf Is) → Submodule R (↥Is1 ⧸ Is2.submoduleOf Is1) :=
    fun N => N.map μ
  have hmap_mono : Monotone mapSub := fun _ _ h => Submodule.map_mono h
  have hmap_strict : StrictMono mapSub := fun N₁ N₂ hlt =>
    lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq => by
      obtain ⟨q, hq₂, hq₁⟩ := SetLike.exists_of_lt hlt
      have hm : μ q ∈ mapSub N₁ := heq ▸ ⟨q, hq₂, rfl⟩
      obtain ⟨q', hq'₁, hμeq⟩ := hm
      exact hq₁ (hμ_inj hμeq ▸ hq'₁)
  rw [Module.length_eq_height, Module.length_eq_height]
  refine Order.height_le_iff.mpr fun p _ => ?_
  let p' : LTSeries (Submodule R (↥Is1 ⧸ Is2.submoduleOf Is1)) :=
    p.map (OrderHom.mk mapSub hmap_mono) hmap_strict
  have htop_le : Order.height p'.last ≤ Order.height (⊤ : Submodule R (↥Is1 ⧸ Is2.submoduleOf Is1)) :=
    Order.height_mono le_top
  calc (p.length : ℕ∞) = (p'.length : ℕ∞) := by simp [p']
    _ ≤ Order.height p'.last := Order.length_le_height_last
    _ ≤ Order.height (⊤ : Submodule R (↥Is1 ⧸ Is2.submoduleOf Is1)) := htop_le

private theorem length_box_maximalIdeal [IsDomain R] [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (n : ℕ) :
    Module.length R (R ⧸ maximalIdeal R ^ n) ≤ (n : ℕ∞) * (n : ℕ∞) := by
  obtain ⟨rx, ry, hrx, hry, hne, he⟩ := regular_pair hdim
  have h1 := length_box hrx hry hne n n
  rw [← he, (Module.length_eq_one_iff (R := R) (M := R ⧸ maximalIdeal R)).mpr
    (isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out), mul_one] at h1
  have hle : Ideal.span {rx} ^ n ⊔ Ideal.span {ry} ^ n ≤ maximalIdeal R ^ n :=
    sup_le (Ideal.pow_right_mono (he ▸ le_sup_left) n) (Ideal.pow_right_mono (he ▸ le_sup_right) n)
  calc Module.length R (R ⧸ maximalIdeal R ^ n)
      = Order.coheight (maximalIdeal R ^ n) := Module.length_quotient
    _ ≤ Order.coheight (Ideal.span {rx} ^ n ⊔ Ideal.span {ry} ^ n) := Order.coheight_anti hle
    _ = Module.length R (R ⧸ (Ideal.span {rx} ^ n ⊔ Ideal.span {ry} ^ n)) :=
        Module.length_quotient.symm
    _ = (n : ℕ∞) * (n : ℕ∞) := h1

/-- Real-valued colength `(colength v t).toNat : ℝ`, well-defined whenever `colength v t ≠ ⊤`. -/
def colengthReal (v : RealVal R) (t : ℝ) : ℝ :=
  ((colength v t).toNat : ℝ)

/-- Predicate asserting that `V = lim_{n → ∞} colength v n / n^2` is the algebraic volume
of a centered valuation `v : CenteredVal R x y`. -/
def HasVolume {x y : R} [IsRegularLocalRing R] (_hdim : embeddingDim R = 2)
    (_hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (V : ℝ) : Prop :=
  Tendsto (fun n : ℕ => colengthReal v.toRealVal (n : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 V)

/-- Monotonicity of `colengthReal v` for a centered valuation `v`. -/
theorem colengthReal_antitone [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) {s t : ℝ} (hst : s ≤ t) :
    colengthReal v.toRealVal s ≤ colengthReal v.toRealVal t := by
  dsimp only [colengthReal]
  have hfin_s := colength_ne_top hdim hm v s
  have hfin_t := colength_ne_top hdim hm v t
  have hle : colength v.toRealVal s ≤ colength v.toRealVal t := colength_antitone v.toRealVal hst
  rw [← ENat.natCast_toNat hfin_s, ← ENat.natCast_toNat hfin_t, Nat.cast_le] at hle
  exact_mod_cast hle

/-- Nonnegativity and quadratic bound `0 ≤ colengthReal v n ≤ n^2`. -/
theorem colengthReal_bounds [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (n : ℕ) :
    0 ≤ colengthReal v.toRealVal (n : ℝ) ∧ colengthReal v.toRealVal (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hle : colength v.toRealVal (n : ℝ) ≤ (n : ℕ∞) * (n : ℕ∞) := by
    have hpow : maximalIdeal R ^ n ≤ idealGe v.toRealVal (n : ℝ) :=
      pow_maximalIdeal_le_idealGe hm v n
    have hbox : Module.length R (R ⧸ maximalIdeal R ^ n) ≤ (n : ℕ∞) * (n : ℕ∞) :=
      length_box_maximalIdeal hdim n
    calc colength v.toRealVal (n : ℝ)
        = Order.coheight (idealGe v.toRealVal (n : ℝ)) := Module.length_quotient
      _ ≤ Order.coheight (maximalIdeal R ^ n) := Order.coheight_anti hpow
      _ = Module.length R (R ⧸ maximalIdeal R ^ n) := Module.length_quotient.symm
      _ ≤ (n : ℕ∞) * (n : ℕ∞) := hbox
  have hle' : colength v.toRealVal (n : ℝ) ≤ ((n * n : ℕ) : ℕ∞) := by
    simpa [Nat.cast_mul] using hle
  have hnat : (colength v.toRealVal (n : ℝ)).toNat ≤ n * n := by
    have := ENat.toNat_le_toNat hle' (ENat.natCast_ne_top _)
    simpa using this
  change ((colength v.toRealVal (n : ℝ)).toNat : ℝ) ≤ (n : ℝ) ^ 2
  rw [sq]
  exact_mod_cast hnat

/-- Discrete first difference `Δ(v, t) := colength v (t + 1) - colength v t` as a real number. -/
private def colengthStep {x y : R} (v : CenteredVal R x y) (t : ℝ) : ℝ :=
  colengthReal v.toRealVal (t + 1) - colengthReal v.toRealVal t

private theorem colengthStep_nonneg [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (t : ℝ) :
    0 ≤ colengthStep v t :=
  sub_nonneg.mpr (colengthReal_antitone hdim hm v (by linarith))

/-- Telescoping shift inequality: for EVERY `s : ℝ` and EVERY `m : ℕ`,
`colengthStep v s ≤ colengthStep v (s + m)`. -/
private theorem colengthStep_le_add_nat [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (s : ℝ) (m : ℕ) :
    colengthStep v s ≤ colengthStep v (s + (m : ℝ)) := by
  have hstep1 : ∀ t : ℝ, colengthStep v t ≤ colengthStep v (t + 1) := fun t => by
    have h0 := colength_ne_top hdim hm v t
    have h1 := colength_ne_top hdim hm v (t + 1)
    have h2 := colength_ne_top hdim hm v (t + 1 + 1)
    have hs1 : colength v.toRealVal (t + 1) =
        colength v.toRealVal t +
          Module.length R (↥(idealGe v.toRealVal t) ⧸ (idealGe v.toRealVal (t + 1)).submoduleOf _) :=
      length_quotient_ideal_add (idealGe_antitone v.toRealVal (by linarith : t ≤ t + 1))
    have hs2 : colength v.toRealVal (t + 1 + 1) =
        colength v.toRealVal (t + 1) +
          Module.length R (↥(idealGe v.toRealVal (t + 1)) ⧸ (idealGe v.toRealVal (t + 1 + 1)).submoduleOf _) :=
      length_quotient_ideal_add (idealGe_antitone v.toRealVal (by linarith : t + 1 ≤ t + 1 + 1))
    have hf1 : Module.length R (↥(idealGe v.toRealVal t) ⧸ (idealGe v.toRealVal (t + 1)).submoduleOf _) ≠ ⊤ := by
      intro htop; simp [htop] at hs1; exact h1 hs1
    have hf2 : Module.length R (↥(idealGe v.toRealVal (t + 1)) ⧸ (idealGe v.toRealVal (t + 1 + 1)).submoduleOf _) ≠ ⊤ := by
      intro htop; simp [htop] at hs2; exact h2 hs2
    have hle := length_quotient_step_mono_one v t
    rw [← ENat.natCast_toNat hf1, ← ENat.natCast_toNat hf2, Nat.cast_le] at hle
    dsimp only [colengthStep, colengthReal]
    rw [hs1, hs2, ENat.toNat_add h0 hf1, ENat.toNat_add h1 hf2]
    set q0 : ℕ := (colength v.toRealVal t).toNat
    set q1 : ℕ := (colength v.toRealVal (t + 1)).toNat
    set m1 : ℕ := (Module.length R (↥(idealGe v.toRealVal t) ⧸ (idealGe v.toRealVal (t + 1)).submoduleOf _)).toNat
    set m2 : ℕ := (Module.length R (↥(idealGe v.toRealVal (t + 1)) ⧸ (idealGe v.toRealVal (t + 1 + 1)).submoduleOf _)).toNat
    have hq1 : q1 = q0 + m1 := by
      have h := congrArg ENat.toNat hs1
      rwa [ENat.toNat_add h0 hf1] at h
    rw [hq1]
    push_cast
    have hle' : (m1 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hle
    linarith
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact ih.trans (hstep1 (s + (k : ℝ)))

private theorem colength_eq_add_sum_step [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (v : CenteredVal R x y) (t : ℝ) (n : ℕ) :
    colengthReal v.toRealVal (t + (n : ℝ)) =
      colengthReal v.toRealVal t + ∑ j ∈ Finset.range n, colengthStep v (t + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have hcast : t + ((k + 1 : ℕ) : ℝ) = (t + (k : ℝ)) + 1 := by push_cast; ring
    rw [hcast, colengthStep]
    ring

private theorem colengthStep_le_eight_mul [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) {t : ℝ} (ht : 1 ≤ t) :
    colengthStep v t ≤ 8 * t := by
  let k : ℕ := Nat.ceil t
  have hk_pos : 1 ≤ k := Nat.one_le_cast.mp (ht.trans (Nat.le_ceil t) |> fun h => by exact_mod_cast h)
  have hk_ge : t ≤ (k : ℝ) := Nat.le_ceil t
  have hk_le : (k : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsum_eq := colength_eq_add_sum_step v t k
  have hle_each : (k : ℝ) * colengthStep v t ≤ ∑ j ∈ Finset.range k, colengthStep v (t + (j : ℝ)) := by
    have h1 : ∀ j ∈ Finset.range k, colengthStep v t ≤ colengthStep v (t + (j : ℝ)) := fun j _ =>
      colengthStep_le_add_nat hdim hm v t j
    calc (k : ℝ) * colengthStep v t = ∑ _j ∈ Finset.range k, colengthStep v t := by simp
      _ ≤ ∑ j ∈ Finset.range k, colengthStep v (t + (j : ℝ)) := Finset.sum_le_sum h1
  let m : ℕ := k + k
  have hbd_m := (colengthReal_bounds hdim hm v m).2
  have hle_m : colengthReal v.toRealVal (t + (k : ℝ)) ≤ (m : ℝ) ^ 2 := by
    have hm_ge : t + (k : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact (colengthReal_antitone hdim hm v hm_ge).trans hbd_m
  have hk_mul : (k : ℝ) * colengthStep v t ≤ (m : ℝ) ^ 2 := by
    have hcol_nn : 0 ≤ colengthReal v.toRealVal t := Nat.cast_nonneg _
    linarith [hsum_eq, hle_each, hle_m]
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by dsimp [m]; push_cast; ring
  rw [hm_eq] at hk_mul
  have hstep_le_4k : colengthStep v t ≤ 4 * (k : ℝ) := by nlinarith
  linarith

/-- **Superadditivity of real colength**: for any proper centered valuation `v` and `m, n ≥ 1`,
`colengthReal v m + colengthReal v n ≤ colengthReal v (m + n)`. -/
private theorem colengthReal_add_ge [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    {x y : R} (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (hv : IsProperVal v) {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hfin_m : colength v.toRealVal (m : ℝ) ≠ ⊤)
    (hfin_n : colength v.toRealVal (n : ℝ) ≠ ⊤)
    (hfin_mn : colength v.toRealVal ((m + n : ℕ) : ℝ) ≠ ⊤) :
    colengthReal v.toRealVal (m : ℝ) + colengthReal v.toRealVal (n : ℝ) ≤
      colengthReal v.toRealVal ((m + n : ℕ) : ℝ) := by
  have hle := colength_add_ge hm v hv hm1 hn1 hfin_m hfin_n hfin_mn
  rw [← ENat.natCast_toNat hfin_m, ← ENat.natCast_toNat hfin_n,
    ← ENat.natCast_toNat hfin_mn, ← Nat.cast_add, Nat.cast_le] at hle
  dsimp only [colengthReal]
  exact_mod_cast hle

/-- **Fekete supermultiplicativity of real colength**: for any proper centered valuation `v`
on a 2D regular local ring and any `m, k ≥ 1`,
`k * colengthReal v m ≤ colengthReal v (k * m)`. -/
private theorem mul_colengthReal_le [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) (hv : IsProperVal v) {m : ℕ} (hm1 : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * colengthReal v.toRealVal (m : ℝ) ≤ colengthReal v.toRealVal ((k * m : ℕ) : ℝ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hk1 : 1 ≤ k := hk_pos
      have hih := ih hk1
      have hadd := colengthReal_add_ge hm v hv (Nat.mul_pos hk1 hm1) hm1
        (colength_ne_top hdim hm v _)
        (colength_ne_top hdim hm v _)
        (colength_ne_top hdim hm v _)
      have hcast : ((k * m + m : ℕ) : ℝ) = (((k + 1) * m : ℕ) : ℝ) := by
        rw [Nat.succ_mul]
      rw [hcast] at hadd
      push_cast at hih hadd ⊢
      linarith

/-- **Superlinear colength growth from positive volume**:
if `HasVolume hdim hm v V` with `0 < V`, then `colengthReal v n / n → +∞` as `n → ∞`.
Proof: if `colengthStep v` did not tend to `+∞`, monotonicity of `colengthStep` would bound
`colengthStep v j ≤ B` for all `j`, giving `colengthReal v n ≤ 1 + B * n` and hence
`colengthReal v n / n^2 → 0`, contradicting `V > 0`. -/
theorem colength_div_nat_tendsto_atTop_of_pos_volume [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) {V : ℝ} (hV : HasVolume hdim hm v V) (hpos : 0 < V) :
    Tendsto (fun n : ℕ => colengthReal v.toRealVal (n : ℝ) / (n : ℝ)) atTop atTop := by
  by_contra hnot
  have hnot_step : ¬ Tendsto (fun n : ℕ => colengthStep v (n : ℝ)) atTop atTop := by
    intro hstep
    apply hnot
    rw [tendsto_atTop_atTop]
    intro (C : ℝ)
    let Cnat : ℕ := ⌈C⌉₊
    have hCr : C ≤ (Cnat : ℝ) := Nat.le_ceil C
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hstep) ((Cnat + 1 : ℕ) : ℝ)
    refine ⟨N * Cnat + N + 1, fun n hn => ?_⟩
    have hn' : N * Cnat + N + 1 ≤ n := hn
    have hsum := colength_eq_add_sum_step v 0 n
    simp only [zero_add] at hsum
    have hnn0 : 0 ≤ colengthReal v.toRealVal 0 := Nat.cast_nonneg _
    have hle_N : N ≤ n := by omega
    have htail : ((n - N : ℕ) : ℝ) * ((Cnat + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range n, colengthStep v (j : ℝ) := by
      calc ((n - N : ℕ) : ℝ) * ((Cnat + 1 : ℕ) : ℝ)
          = ∑ _j ∈ Finset.Ico N n, ((Cnat + 1 : ℕ) : ℝ) := by
            simp [Nat.cast_add, Nat.cast_one]; ring
        _ ≤ ∑ j ∈ Finset.Ico N n, colengthStep v (j : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h1 := hN N le_rfl
            exact h1.trans (colengthStep_le_add_nat hdim hm v (N : ℝ) (j - N) |> fun h => by
              have heq : (N : ℝ) + ((j - N : ℕ) : ℝ) = (j : ℝ) := by
                have : N + (j - N) = j := Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1
                exact_mod_cast this
              rwa [heq] at h)
        _ ≤ ∑ j ∈ Finset.range n, colengthStep v (j : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
            intro j _ _; exact colengthStep_nonneg hdim hm v (j : ℝ)
    have hcol : ((n - N : ℕ) : ℝ) * ((Cnat + 1 : ℕ) : ℝ) ≤ colengthReal v.toRealVal (n : ℝ) := by
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hn_pos]
    have hCN : N * Cnat ≤ n - N := by omega
    have hCn : Cnat * n ≤ (n - N) * (Cnat + 1) := by
      have : Cnat * n = Cnat * (n - N) + N * Cnat := by
        have hsub : n = (n - N) + N := by omega
        conv_lhs => rw [hsub]
        ring
      have h2 : Cnat * (n - N) + (n - N) = (n - N) * (Cnat + 1) := by ring
      omega
    have hCn_r : (Cnat : ℝ) * (n : ℝ) ≤ ((n - N : ℕ) : ℝ) * ((Cnat + 1 : ℕ) : ℝ) := by
      exact_mod_cast hCn
    exact (mul_le_mul_of_nonneg_right hCr hn_pos.le).trans (hCn_r.trans hcol)
  rw [tendsto_atTop_atTop] at hnot_step
  push Not at hnot_step
  obtain ⟨B, hnot_step⟩ := hnot_step
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hstep_lt : ∀ N : ℕ, ∃ n ≥ N, colengthStep v (n : ℝ) < M := fun N => by
    obtain ⟨n, hn, hlt⟩ := hnot_step N
    exact ⟨n, hn, lt_of_lt_of_le hlt (le_max_left B 1)⟩
  have hstep_le : ∀ n : ℕ, colengthStep v (n : ℝ) ≤ M := fun n => by
    obtain ⟨m, hnm, hm_lt⟩ := hstep_lt n
    have hmono : colengthStep v (n : ℝ) ≤ colengthStep v (m : ℝ) := by
      have h1 := colengthStep_le_add_nat hdim hm v (n : ℝ) (m - n)
      have heq : (n : ℝ) + ((m - n : ℕ) : ℝ) = (m : ℝ) := by
        have : n + (m - n) = m := Nat.add_sub_of_le hnm
        exact_mod_cast this
      rwa [heq] at h1
    exact hmono.trans hm_lt.le
  have hlin : ∀ n : ℕ, colengthReal v.toRealVal (n : ℝ) ≤ 1 + M * (n : ℝ) := fun n => by
    have hsum := colength_eq_add_sum_step v 0 n
    simp only [zero_add] at hsum
    have h0 : colengthReal v.toRealVal 0 ≤ 1 := by
      have hle0 : idealGe v.toRealVal 1 ≤ idealGe v.toRealVal 0 :=
        idealGe_antitone v.toRealVal (by norm_num)
      have htop0 : idealGe v.toRealVal 0 = ⊤ := by
        ext r; simp only [Submodule.mem_top, iff_true, mem_idealGe_iff, WithTop.coe_zero]
        exact v.toRealVal.nn r
      have hsub0 : Subsingleton (R ⧸ idealGe v.toRealVal 0) := by
        rw [htop0]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      have hz0 : colength v.toRealVal 0 = 0 := Module.length_eq_zero_iff.mpr hsub0
      change ((colength v.toRealVal 0).toNat : ℝ) ≤ 1
      rw [hz0]; norm_num
    have hbd : ∑ j ∈ Finset.range n, colengthStep v (j : ℝ) ≤ M * (n : ℝ) := by
      calc ∑ j ∈ Finset.range n, colengthStep v (j : ℝ)
          ≤ ∑ _j ∈ Finset.range n, M := Finset.sum_le_sum fun j _ => hstep_le j
        _ = M * (n : ℝ) := by simp [mul_comm]
    linarith
  have hzero : Tendsto (fun n : ℕ => colengthReal v.toRealVal (n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => M / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 + M / (n : ℝ)) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0 ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiv := div_le_div_of_nonneg_right (hlin n) (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      have heq : (1 + M * (n : ℝ)) / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 + M / (n : ℝ) := by
        field_simp [hn_pos.ne']
      exact heq ▸ hdiv
  have hV0 : V = 0 := tendsto_nhds_unique hV hzero
  linarith

/-- **Continuous scaling invariance of algebraic volume**:
for ANY `c > 0` and ANY valuation `v` with `HasVolume hdim hm v V`,
`colengthReal v (c * n) / (c * n)^2 → V` as `n → ∞`. -/
theorem tendsto_volume_scale [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) {c : ℝ} (hc : 0 < c) {V : ℝ} (hV : HasVolume hdim hm v V) :
    Tendsto (fun n : ℕ => colengthReal v.toRealVal (c * (n : ℝ)) / ((c * (n : ℝ)) ^ 2))
      atTop (𝓝 V) := by
  let mOf : ℕ → ℕ := fun n => Nat.floor (c * (n : ℝ))
  have hcn_atTop : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have hm_atTop : Tendsto mOf atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (((b : ℝ) + 1) / c)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (b : ℝ) + 1 < c * (n : ℝ) := by
      have hlt : ((b : ℝ) + 1) / c < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith [(div_lt_iff₀ hc).mp hlt]
    have h2 : (b : ℝ) ≤ (mOf n : ℝ) := by linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
    exact_mod_cast h2
  have hm1_atTop : Tendsto (fun n => mOf n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (mOf n) 1) hm_atTop
  have hm2_atTop : Tendsto (fun n => mOf n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (mOf n) 2) hm_atTop
  have hlo_lim : Tendsto (fun n : ℕ =>
      colengthReal v.toRealVal (mOf n : ℝ) / ((mOf n : ℝ) ^ 2) *
        ((mOf n : ℝ) / (c * (n : ℝ))) ^ 2) atTop (𝓝 (V * 1)) :=
    (hV.comp hm_atTop).mul (by
      have h1 : Tendsto (fun n : ℕ => (mOf n : ℝ) / (c * (n : ℝ))) atTop (𝓝 1) := by
        have hlo : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (c * (n : ℝ))) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hcn_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have hcn : (0 : ℝ) < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr hn)
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hcn]
          linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
        · filter_upwards [eventually_gt_atTop 0] with n hn
          rw [div_le_one (mul_pos hc (Nat.cast_pos.mpr hn))]
          exact Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
      simpa using h1.pow 2)
  have hhi_lim : Tendsto (fun n : ℕ =>
      colengthReal v.toRealVal ((mOf n + 2 : ℕ) : ℝ) / (((mOf n + 2 : ℕ) : ℝ) ^ 2) *
        (((mOf n + 2 : ℕ) : ℝ) / (c * (n : ℝ))) ^ 2) atTop (𝓝 (V * 1)) :=
    (hV.comp hm2_atTop).mul (by
      have h1 : Tendsto (fun n : ℕ => ((mOf n + 2 : ℕ) : ℝ) / (c * (n : ℝ))) atTop (𝓝 1) := by
        have hhi : Tendsto (fun n : ℕ => (1 : ℝ) + 2 / (c * (n : ℝ))) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hcn_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have hcn : (0 : ℝ) < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr hn)
          rw [le_div_iff₀ hcn]
          push_cast; linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have hcn : (0 : ℝ) < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr hn)
          rw [div_le_iff₀ hcn]
          push_cast
          have hfl : (mOf n : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
          have hmul : (1 + 2 / (c * (n : ℝ))) * (c * (n : ℝ)) = c * (n : ℝ) + 2 := by
            field_simp [hcn.ne']
          linarith
      simpa using h1.pow 2)
  rw [mul_one] at hlo_lim hhi_lim
  have hev_cgt1 : ∀ᶠ n : ℕ in atTop, 1 < c * (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 / c < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have h2 := (div_lt_iff₀ hc).mp h1
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hev_cgt1] with n hcn1
    have hcn : (0 : ℝ) < c * (n : ℝ) := lt_trans zero_lt_one hcn1
    have hm_pos : (0 : ℝ) < (mOf n : ℝ) := by linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
    have hm_le : (mOf n : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
    have hcol : colengthReal v.toRealVal (mOf n : ℝ) ≤ colengthReal v.toRealVal (c * (n : ℝ)) :=
      colengthReal_antitone hdim hm v hm_le
    have heq : colengthReal v.toRealVal (mOf n : ℝ) / ((mOf n : ℝ) ^ 2) *
        ((mOf n : ℝ) / (c * (n : ℝ))) ^ 2 =
        colengthReal v.toRealVal (mOf n : ℝ) / ((c * (n : ℝ)) ^ 2) := by
      field_simp [hm_pos.ne', hcn.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hcol (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hcn : (0 : ℝ) < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr hn)
    have hm2_pos : (0 : ℝ) < ((mOf n + 2 : ℕ) : ℝ) := by positivity
    have hle : c * (n : ℝ) ≤ ((mOf n + 2 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
    have hcol : colengthReal v.toRealVal (c * (n : ℝ)) ≤
        colengthReal v.toRealVal ((mOf n + 2 : ℕ) : ℝ) :=
      colengthReal_antitone hdim hm v hle
    have heq : colengthReal v.toRealVal ((mOf n + 2 : ℕ) : ℝ) / (((mOf n + 2 : ℕ) : ℝ) ^ 2) *
        (((mOf n + 2 : ℕ) : ℝ) / (c * (n : ℝ))) ^ 2 =
        colengthReal v.toRealVal ((mOf n + 2 : ℕ) : ℝ) / ((c * (n : ℝ)) ^ 2) := by
      field_simp [hm2_pos.ne', hcn.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hcol (by positivity)

/-- Helper: on a 2D regular local ring with `m = (x, y)`, if `q` is a nonzero prime ideal and
`z ∈ m \ q`, then `(q ⊔ Ideal.span {z}).radical = maximalIdeal R`. -/
private theorem radical_sup_singleton_eq_maximalIdeal [IsDomain R] [IsRegularLocalRing R]
    {x y z : R} (hdim : embeddingDim R = 2)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    {q : Ideal R} (hq_prime : q.IsPrime) (hq_ne_bot : q ≠ ⊥) (hz_m : z ∈ maximalIdeal R) (hz_not_q : z ∉ q) :
    (q ⊔ Ideal.span {z}).radical = maximalIdeal R := by
  have hx_m : x ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert x {y})
  have hy_m : y ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hkrull : ringKrullDim R = 2 := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [← embeddingDim_eq_spanFinrank, hdim] at h1
    exact h1.symm
  have hm_ht : (maximalIdeal R).height = 2 := by
    have h1 : ((maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hkrull] at h1
    exact WithBot.coe_injective h1
  have hq_le_m : q ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hq_prime.ne_top
  have hP_eq_m : ∀ P : Ideal R, q ⊔ Ideal.span {z} ≤ P → P.IsPrime → P = maximalIdeal R := by
    intro P hJP hP
    by_contra hne
    have hP_le_m : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hP.ne_top
    have hP_lt_m : P < maximalIdeal R := lt_of_le_of_ne hP_le_m hne
    have hq_lt_P : q < P := lt_of_le_of_ne (sup_le_iff.mp hJP).1 fun heq =>
      hz_not_q (heq ▸ (sup_le_iff.mp hJP).2 (Ideal.subset_span rfl))
    have hbot_lt_q : (⊥ : Ideal R) < q := lt_of_le_of_ne bot_le hq_ne_bot.symm
    have h1 : (⊥ : Ideal R).height + 1 ≤ q.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_q
    have h2 : q.height + 1 ≤ P.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hq_lt_P
    have h3 : P.height + 1 ≤ (maximalIdeal R).height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hP_lt_m
    rw [hm_ht] at h3
    cases hP_ht : P.height with
    | top => rw [hP_ht] at h3; exact absurd h3 (by simp)
    | coe nP =>
      rw [hP_ht] at h2 h3
      have hnP_le1 : nP ≤ 1 := by
        have : nP + 1 ≤ 2 := WithTop.coe_le_coe.mp (show ((nP + 1 : ℕ) : ℕ∞) ≤ (2 : ℕ∞) by simpa using h3)
        omega
      cases hq_ht : q.height with
      | top =>
        rw [hq_ht] at h2
        have hbad : (⊤ : ℕ∞) ≤ (nP : ℕ∞) := by
          have := top_add (1 : ℕ∞)
          rw [this] at h2; exact h2
        exact absurd hbad (by simp)
      | coe nq =>
        rw [hq_ht] at h1 h2
        cases hb_ht : (⊥ : Ideal R).height with
        | top =>
          rw [hb_ht] at h1
          have := top_add (1 : ℕ∞)
          rw [this] at h1; exact absurd h1 (by simp)
        | coe nb =>
          rw [hb_ht] at h1
          have h1' : nb + 1 ≤ nq := by
            have : ((nb + 1 : ℕ) : ℕ∞) ≤ (nq : ℕ∞) := by simpa [Nat.cast_add, Nat.cast_one] using h1
            exact WithTop.coe_le_coe.mp this
          have h2' : nq + 1 ≤ nP := by
            have : ((nq + 1 : ℕ) : ℕ∞) ≤ (nP : ℕ∞) := by simpa [Nat.cast_add, Nat.cast_one] using h2
            exact WithTop.coe_le_coe.mp this
          omega
  rw [Ideal.radical_eq_sInf]
  have hm_mem : maximalIdeal R ∈ {J : Ideal R | q ⊔ Ideal.span {z} ≤ J ∧ J.IsPrime} :=
    ⟨sup_le hq_le_m ((Ideal.span_singleton_le_iff_mem (I := maximalIdeal R)).mpr hz_m),
      Ideal.IsMaximal.isPrime inferInstance⟩
  apply le_antisymm
  · exact sInf_le hm_mem
  · refine le_sInf fun P hP => ?_
    rw [← hP_eq_m P hP.1 hP.2]

/-- Helper: `Module.length` is invariant under quotienting by a prime `q` for any `q`-containing ideal. -/
private theorem length_quotient_map_eq {R : Type*} [CommRing R] {q : Ideal R} {I : Ideal R}
    (hqI : q ≤ I) :
    let A := R ⧸ q
    Module.length A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) = Module.length R (R ⧸ I) := by
  intro A
  let π : R →+* (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) :=
    (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk q)
  have hπ_surj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = I := by
    ext r
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mk q) I) (Ideal.Quotient.mk q r) = 0 ↔ r ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hr
      obtain ⟨a, ha, hqa⟩ := hr
      have hsub : r - a ∈ q := Ideal.Quotient.eq.mp hqa.symm
      have hmem_add : r = a + (r - a) := by ring
      rw [hmem_add]
      exact I.add_mem ha (hqI hsub)
    · intro hr; exact Ideal.mem_map_of_mem _ hr
  let eR : (R ⧸ I) ≃+* (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hπ_surj)
  let e : (R ⧸ I) ≃ₗ[R] (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) :=
    { toFun := eR, invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv,
      map_add' := eR.map_add
      map_smul' := fun c m => by
        change eR (c • m) = (Ideal.Quotient.mk q c) • eR m
        simp only [Algebra.smul_def, map_mul]
        rfl }
  let restrictA : Submodule A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) →
      Submodule R (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) := fun M =>
    { carrier := (M : Set (A ⧸ Ideal.map (Ideal.Quotient.mk q) I))
      zero_mem' := M.zero_mem, add_mem' := M.add_mem
      smul_mem' := fun c {x} hx => M.smul_mem (Ideal.Quotient.mk q c) hx }
  let mapR : Submodule R (R ⧸ I) → Submodule A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) := fun N =>
    { carrier := (N.map e.toLinearMap : Set (A ⧸ Ideal.map (Ideal.Quotient.mk q) I))
      zero_mem' := (N.map e.toLinearMap).zero_mem
      add_mem' := (N.map e.toLinearMap).add_mem
      smul_mem' := fun a {y} hy => by
        obtain ⟨m, hm, rfl⟩ := hy
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨c • m, N.smul_mem c hm, e.map_smul c m⟩ }
  have hmapR_mono : Monotone mapR := fun _ _ hN _ hy => by
    obtain ⟨m, hm, rfl⟩ := hy; exact ⟨m, hN hm, rfl⟩
  have hmapR_strict : StrictMono mapR := fun N₁ N₂ hlt =>
    lt_of_le_of_ne (hmapR_mono hlt.le) fun heq => by
      obtain ⟨m, hm₂, hm₁⟩ := SetLike.exists_of_lt hlt
      have : e m ∈ mapR N₁ := heq.symm ▸ (⟨m, hm₂, rfl⟩ : e m ∈ mapR N₂)
      obtain ⟨m', hm'₁, he'⟩ := this
      exact hm₁ (e.injective he' ▸ hm'₁)
  have hres_mono : Monotone restrictA := fun _ _ hM _ hx => hM hx
  have hres_strict : StrictMono restrictA := fun M₁ M₂ hlt =>
    lt_of_le_of_ne (hres_mono hlt.le) fun heq => by
      obtain ⟨y, hy₂, hy₁⟩ := SetLike.exists_of_lt hlt
      exact hy₁ (show y ∈ restrictA M₁ from heq ▸ (show y ∈ restrictA M₂ from hy₂))
  have h1 : Module.length R (R ⧸ I) ≤ Module.length A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) := by
    rw [Module.length_eq_height]
    refine Order.height_le_iff.mpr fun p _ => ?_
    let p' : LTSeries (Submodule A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I)) :=
      p.map (OrderHom.mk mapR hmapR_mono) hmapR_strict
    have htop_le : Order.height p'.last ≤ Order.height (⊤ : Submodule A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I)) :=
      Order.height_mono le_top
    calc (p.length : ℕ∞) = (p'.length : ℕ∞) := by simp [p']
      _ ≤ Order.height p'.last := Order.length_le_height_last
      _ ≤ Order.height (⊤ : Submodule A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I)) := htop_le
      _ = Module.length A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) := (Module.length_eq_height A _).symm
  have h2 : Module.length A (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) ≤ Module.length R (R ⧸ I) := by
    rw [Module.length_eq_height]
    refine Order.height_le_iff.mpr fun p _ => ?_
    let p' : LTSeries (Submodule R (A ⧸ Ideal.map (Ideal.Quotient.mk q) I)) :=
      p.map (OrderHom.mk restrictA hres_mono) hres_strict
    have htop_le : Order.height p'.last ≤ Order.height (⊤ : Submodule R (A ⧸ Ideal.map (Ideal.Quotient.mk q) I)) :=
      Order.height_mono le_top
    calc (p.length : ℕ∞) = (p'.length : ℕ∞) := by simp [p']
      _ ≤ Order.height p'.last := Order.length_le_height_last
      _ ≤ Order.height (⊤ : Submodule R (A ⧸ Ideal.map (Ideal.Quotient.mk q) I)) := htop_le
      _ = Module.length R (A ⧸ Ideal.map (Ideal.Quotient.mk q) I) := (Module.length_eq_height R _).symm
      _ = Module.length R (R ⧸ I) := e.symm.length_eq
  exact le_antisymm h2 h1

/-- Helper: any finitely generated module over a local ring annihilated by `mA = maximalIdeal A`
has length `≠ ⊤`. -/
private theorem length_ne_top_of_fg_annihilated {A : Type*} [CommRing A] [IsLocalRing A]
    {mA : Ideal A} (hmA : maximalIdeal A ≤ mA)
    {M : Type*} [AddCommGroup M] [Module A M]
    (hann : ∀ (u : A) (x : M), u ∈ mA → u • x = 0)
    {N : Submodule A M} (hN : N.FG) :
    Module.length A N ≠ ⊤ := by
  induction N, hN using Submodule.fg_induction with
  | singleton a =>
    let φ : A →ₗ[A] ↥(Submodule.span A ({a} : Set M)) :=
      { toFun := fun c => ⟨c • a, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
        map_add' := fun c₁ c₂ => Subtype.ext (add_smul c₁ c₂ a)
        map_smul' := fun r c => Subtype.ext (mul_smul r c a) }
    have hsurj : Function.Surjective φ := fun x => by
      have hx : x.1 ∈ Submodule.span A ({a} : Set M) := x.2
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, Subtype.ext hc⟩
    have hsub_len : ∀ K : Submodule A ↥(Submodule.span A ({a} : Set M)),
        Order.height K ≤ 1 := fun K => by
      refine Order.height_le_iff.mpr fun p _ => ?_
      cases hlen : p.length with
      | zero => exact bot_le
      | succ n =>
        cases n with
        | zero => exact le_refl 1
        | succ m =>
          exfalso
          have h01 : p 0 < p 1 := by
            have hstep := p.step (⟨0, by omega⟩ : Fin p.length)
            have h0 : (⟨0, by omega⟩ : Fin p.length).castSucc = 0 := Fin.ext rfl
            have h1 : (⟨0, by omega⟩ : Fin p.length).succ = 1 :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < p.length + 1 by omega)])
            have hlt : p (⟨0, by omega⟩ : Fin p.length).castSucc < p (⟨0, by omega⟩ : Fin p.length).succ :=
              Set.mem_ofPred.mp hstep
            rwa [h0, h1] at hlt
          have h12 : p 1 < p 2 := by
            have hstep := p.step (⟨1, by omega⟩ : Fin p.length)
            have h1 : (⟨1, by omega⟩ : Fin p.length).castSucc = 1 :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < p.length + 1 by omega)])
            have h2 : (⟨1, by omega⟩ : Fin p.length).succ = 2 :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < p.length + 1 by omega)])
            have hlt : p (⟨1, by omega⟩ : Fin p.length).castSucc < p (⟨1, by omega⟩ : Fin p.length).succ :=
              Set.mem_ofPred.mp hstep
            rwa [h1, h2] at hlt
          obtain ⟨x_bot, hx_bot_p1, hx_bot_not0⟩ := SetLike.exists_of_lt h01
          obtain ⟨x_top, hx_top_p1, hx_top_not2⟩ := SetLike.exists_of_lt h12
          obtain ⟨c₀, rfl⟩ := hsurj x_bot
          obtain ⟨c₁, rfl⟩ := hsurj x_top
          have hc₀_nu : c₀ ∈ nonunits A := fun hu => by
            obtain ⟨u, rfl⟩ := hu
            have ha_in1 : (⟨a, Submodule.subset_span rfl⟩ : ↥(Submodule.span A ({a} : Set M))) ∈ p 1 := by
              have hinv : (⟨a, Submodule.subset_span rfl⟩ : ↥(Submodule.span A ({a} : Set M))) =
                  (↑u⁻¹ : A) • φ (u : A) := by
                ext; change a = (↑u⁻¹ : A) • ((u : A) • a)
                rw [← mul_smul, Units.inv_mul, one_smul]
              rw [hinv]; exact (p 1).smul_mem (↑u⁻¹ : A) hx_bot_p1
            have htop_le : (⊤ : Submodule A ↥(Submodule.span A ({a} : Set M))) ≤ p 1 := fun y _ => by
              obtain ⟨cy, rfl⟩ := hsurj y
              have hsm : φ cy = cy • (⟨a, Submodule.subset_span rfl⟩ : ↥(Submodule.span A ({a} : Set M))) := rfl
              rw [hsm]; exact (p 1).smul_mem cy ha_in1
            exact hx_top_not2 (htop_le Submodule.mem_top)
          have hc₀_mA : c₀ ∈ mA := hmA ((IsLocalRing.mem_maximalIdeal c₀).mpr hc₀_nu)
          have hc₀_zero : φ c₀ = 0 := Subtype.ext (hann c₀ a hc₀_mA)
          exact hx_bot_not0 (hc₀_zero ▸ (p 0).zero_mem)
    have hle1 : Module.length A ↥(Submodule.span A ({a} : Set M)) ≤ 1 := by
      rw [Module.length_eq_height]
      exact hsub_len ⊤
    exact ne_top_of_le_ne_top (by decide : (1 : ℕ∞) ≠ ⊤) hle1
  | sup N₁ N₂ _ _ ih₁ ih₂ =>
    have : IsFiniteLength A ↥N₁ := Module.length_ne_top_iff.mp ih₁
    have : IsFiniteLength A ↥N₂ := Module.length_ne_top_iff.mp ih₂
    let f : ↥N₁ →ₗ[A] ↥(N₁ ⊔ N₂) := Submodule.inclusion le_sup_left
    let π : ↥N₂ →ₗ[A] (↥(N₁ ⊔ N₂) ⧸ LinearMap.range f) :=
      (LinearMap.range f).mkQ.comp (Submodule.inclusion le_sup_right)
    have hex : Function.Exact f (LinearMap.range f).mkQ := by
      rw [LinearMap.exact_iff]; ext y; simp [LinearMap.mem_range]
    have hlen_sup := Module.length_eq_add_of_exact f (LinearMap.range f).mkQ
      (Submodule.inclusion_injective le_sup_left) (Submodule.mkQ_surjective _) hex
    have hlen_quot : Module.length A (↥(N₁ ⊔ N₂) ⧸ LinearMap.range f) ≤ Module.length A ↥N₂ := by
      rw [Module.length_eq_height (R := A) (M := ↥(N₁ ⊔ N₂) ⧸ LinearMap.range f),
        Module.length_eq_height (R := A) (M := ↥N₂)]
      have hπ_surj : Function.Surjective π := by
        intro q
        obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range f) q
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨z, hz⟩, ?_⟩
        change (LinearMap.range f).mkQ ⟨z, Submodule.mem_sup_right hz⟩ =
          (LinearMap.range f).mkQ ⟨y + z, hx⟩
        rw [← sub_eq_zero, ← map_sub]
        have hneg : (⟨z, Submodule.mem_sup_right hz⟩ : ↥(N₁ ⊔ N₂)) - ⟨y + z, hx⟩ = -(f ⟨y, hy⟩) := by
          apply Subtype.ext
          change z - (y + z) = -y
          abel
        rw [hneg, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.neg_mem (LinearMap.range f) ⟨⟨y, hy⟩, rfl⟩
      refine (Order.height_le_iff (a := (⊤ : Submodule A (↥(N₁ ⊔ N₂) ⧸ LinearMap.range f)))).mpr fun p _ => ?_
      let mapQ : Submodule A (↥(N₁ ⊔ N₂) ⧸ LinearMap.range f) → Submodule A ↥N₂ :=
        fun L => Submodule.comap π L
      have hmapQ_mono : Monotone mapQ := fun _ _ h x hx => h hx
      have hmapQ_strict : StrictMono mapQ := fun L₁ L₂ hlt =>
        lt_of_le_of_ne (hmapQ_mono hlt.le) fun heq => by
          obtain ⟨q, hq₂, hq₁⟩ := SetLike.exists_of_lt hlt
          obtain ⟨x, rfl⟩ := hπ_surj q
          have hx₂ : x ∈ mapQ L₂ := hq₂
          have hx₁ : x ∉ mapQ L₁ := hq₁
          exact hx₁ (show x ∈ mapQ L₁ from heq.symm ▸ hx₂)
      let p' : LTSeries (Submodule A ↥N₂) :=
        p.map (OrderHom.mk mapQ hmapQ_mono) hmapQ_strict
      have htop_le : Order.height p'.last ≤ Order.height (⊤ : Submodule A ↥N₂) :=
        Order.height_mono le_top
      calc (p.length : ℕ∞) = (p'.length : ℕ∞) := by simp [p']
        _ ≤ Order.height p'.last := Order.length_le_height_last
        _ ≤ Order.height (⊤ : Submodule A ↥N₂) := htop_le
    rw [hlen_sup]
    exact WithTop.add_ne_top.mpr ⟨ih₁, ne_top_of_le_ne_top ih₂ hlen_quot⟩

/-- Helper: `maximalIdeal R ^ N ≤ q ⊔ Ideal.span {z}` when `radical (q ⊔ Ideal.span {z}) = maximalIdeal R`. -/
private theorem pow_maximalIdeal_le_sup_singleton [IsDomain R] [IsRegularLocalRing R]
    {x y z : R} (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    {q : Ideal R} (hrad : (q ⊔ Ideal.span {z}).radical = maximalIdeal R) :
    ∃ N : ℕ, maximalIdeal R ^ N ≤ q ⊔ Ideal.span {z} := by
  have hx_m : x ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert x {y})
  have hy_m : y ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hx_rad : x ∈ (q ⊔ Ideal.span {z}).radical := hrad.symm ▸ hx_m
  have hy_rad : y ∈ (q ⊔ Ideal.span {z}).radical := hrad.symm ▸ hy_m
  rw [Ideal.mem_radical_iff] at hx_rad hy_rad
  obtain ⟨n₁, hn₁⟩ := hx_rad
  obtain ⟨n₂, hn₂⟩ := hy_rad
  let J₀ : Ideal R := q ⊔ Ideal.span {z}
  have mulL : ∀ (I : Ideal R) (a : R) {b : R}, b ∈ I → a * b ∈ I := fun I a _ hb => I.smul_mem a hb
  have hspan_pow : ∀ k : ℕ, ∀ r ∈ Ideal.span ({x, y} : Set R) ^ k,
      r ∈ ⨆ i : Fin (k + 1), Ideal.span ({x ^ (i : ℕ) * y ^ (k - (i : ℕ))} : Set R) := by
    intro k
    induction k with
    | zero =>
      intro r _
      have hmem : (1 : R) ∈ Ideal.span ({x ^ ((0 : Fin 1) : ℕ) * y ^ (0 - ((0 : Fin 1) : ℕ))} : Set R) := by
        simp only [Fin.val_zero, pow_zero, Nat.sub_zero, mul_one]
        exact Ideal.subset_span rfl
      have htop : Ideal.span ({x ^ ((0 : Fin 1) : ℕ) * y ^ (0 - ((0 : Fin 1) : ℕ))} : Set R) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
      refine Submodule.mem_iSup_of_mem (0 : Fin 1) (htop ▸ Submodule.mem_top)
    | succ k ih =>
      intro r hr
      rw [pow_succ] at hr
      let S : ℕ → Ideal R := fun m =>
        ⨆ i : Fin (m + 1), Ideal.span ({x ^ (i : ℕ) * y ^ (m - (i : ℕ))} : Set R)
      have hxS : ∀ a ∈ S k, x * a ∈ S (k + 1) := by
        intro a ha
        refine Submodule.iSup_induction (p := fun i : Fin (k + 1) => Ideal.span ({x ^ (i : ℕ) * y ^ (k - (i : ℕ))} : Set R))
          (motive := fun a => x * a ∈ S (k + 1)) ha ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
          (fun _ _ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        intro i ai hai
        rw [Ideal.mem_span_singleton'] at hai
        obtain ⟨c, rfl⟩ := hai
        have hmul : x * (c * (x ^ (i : ℕ) * y ^ (k - (i : ℕ)))) =
            c * (x ^ ((i : ℕ) + 1) * y ^ (k - (i : ℕ))) := by rw [pow_succ]; ring
        rw [hmul]
        refine mulL (S (k + 1)) c ?_
        refine Submodule.mem_iSup_of_mem (⟨(i : ℕ) + 1, by omega⟩ : Fin (k + 2)) ?_
        have heq : k + 1 - ((i : ℕ) + 1) = k - (i : ℕ) := Nat.succ_sub_succ_eq_sub k (i : ℕ)
        rw [heq]; exact Ideal.subset_span rfl
      have hyS : ∀ a ∈ S k, y * a ∈ S (k + 1) := by
        intro a ha
        refine Submodule.iSup_induction (p := fun i : Fin (k + 1) => Ideal.span ({x ^ (i : ℕ) * y ^ (k - (i : ℕ))} : Set R))
          (motive := fun a => y * a ∈ S (k + 1)) ha ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
          (fun _ _ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        intro i ai hai
        rw [Ideal.mem_span_singleton'] at hai
        obtain ⟨c, rfl⟩ := hai
        have hmul : y * (c * (x ^ (i : ℕ) * y ^ (k - (i : ℕ)))) =
            c * (x ^ (i : ℕ) * y ^ (k - (i : ℕ) + 1)) := by rw [pow_succ]; ring
        rw [hmul]
        refine mulL (S (k + 1)) c ?_
        refine Submodule.mem_iSup_of_mem (⟨(i : ℕ), by omega⟩ : Fin (k + 2)) ?_
        have heq : k + 1 - (i : ℕ) = k - (i : ℕ) + 1 := by omega
        rw [heq]; exact Ideal.subset_span rfl
      refine Submodule.mul_induction_on hr (fun w hw u hu => ?_) (fun _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
      rcases Ideal.mem_span_pair.mp hu with ⟨a, b, rfl⟩
      have hsplit : w * (a * x + b * y) = (w * a) * x + (w * b) * y := by ring
      rw [hsplit]
      have h1 : (w * a) * x ∈ S (k + 1) := by
        have heq : (w * a) * x = a * (x * w) := by ring
        rw [heq]; exact mulL (S (k + 1)) a (hxS w (ih w hw))
      have h2 : (w * b) * y ∈ S (k + 1) := by
        have heq : (w * b) * y = b * (y * w) := by ring
        rw [heq]; exact mulL (S (k + 1)) b (hyS w (ih w hw))
      exact Submodule.add_mem _ h1 h2
  refine ⟨2 * (n₁ + n₂), ?_⟩
  rw [hm]
  intro r hr
  have hle_S : (⨆ i : Fin (2 * (n₁ + n₂) + 1),
      Ideal.span ({x ^ (i : ℕ) * y ^ (2 * (n₁ + n₂) - (i : ℕ))} : Set R)) ≤ J₀ := by
    refine iSup_le fun (i : Fin (2 * (n₁ + n₂) + 1)) => ?_
    rw [Ideal.span_singleton_le_iff_mem]
    set a := (i : ℕ)
    have ha : a ≤ 2 * (n₁ + n₂) := by omega
    by_cases h1 : n₁ ≤ a
    · have hsplit : x ^ a * y ^ (2 * (n₁ + n₂) - a) = y ^ (2 * (n₁ + n₂) - a) * (x ^ (a - n₁) * x ^ n₁) := by
        rw [← pow_add, Nat.sub_add_cancel h1, mul_comm]
      rw [hsplit]
      exact mulL J₀ _ (mulL J₀ _ hn₁)
    · have h2 : n₂ ≤ 2 * (n₁ + n₂) - a := by omega
      have hsplit : x ^ a * y ^ (2 * (n₁ + n₂) - a) = (x ^ a * y ^ (2 * (n₁ + n₂) - a - n₂)) * y ^ n₂ := by
        calc x ^ a * y ^ (2 * (n₁ + n₂) - a)
            = x ^ a * (y ^ n₂ * y ^ (2 * (n₁ + n₂) - a - n₂)) := by
              rw [← pow_add, Nat.add_sub_cancel' h2]
          _ = x ^ a * (y ^ (2 * (n₁ + n₂) - a - n₂) * y ^ n₂) := by rw [mul_comm (y ^ n₂)]
          _ = x ^ a * y ^ (2 * (n₁ + n₂) - a - n₂) * y ^ n₂ := by rw [mul_assoc]
      rw [hsplit]
      exact mulL J₀ (x ^ a * y ^ (2 * (n₁ + n₂) - a - n₂)) hn₂
  exact hle_S (hspan_pow (2 * (n₁ + n₂)) r hr)

/-- Helper: for any ideal `mA = maximalIdeal A` in a local Noetherian ring `A`,
`Module.length A (A ⧸ mA ^ k) ≠ ⊤`. -/
private theorem length_quotient_pow_ne_top {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (mA : Ideal A) (hmA_eq : mA = maximalIdeal A) (k : ℕ) :
    Module.length A (A ⧸ mA ^ k) ≠ ⊤ := by
  induction k with
  | zero =>
    have htop : mA ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
    have h0 : Module.length A (A ⧸ mA ^ 0) = 0 :=
      Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr htop)
    rw [h0]; exact WithTop.zero_ne_top
  | succ k ih =>
    have hadd := length_quotient_ideal_add (R := A) (I := mA ^ (k + 1)) (J := mA ^ k)
      (Ideal.pow_le_pow_right (Nat.le_succ k))
    have hfg : (mA ^ k).FG := IsNoetherian.noetherian _
    have hann : ∀ (u : A) (x : ↥(mA ^ k) ⧸ (mA ^ (k + 1)).submoduleOf _),
        u ∈ mA → u • x = 0 := by
      intro u x hu
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      change Submodule.Quotient.mk (⟨u • a.1, (mA ^ k).smul_mem u a.2⟩ : ↥(mA ^ k)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (by
        change u * a.1 ∈ mA ^ (k + 1)
        rw [pow_succ, mul_comm]
        exact Ideal.mul_mem_mul hu a.2)
    have hfg_q : (⊤ : Submodule A (↥(mA ^ k) ⧸ (mA ^ (k + 1)).submoduleOf _)).FG := by
      classical
      have hfg_top : (⊤ : Submodule A ↥(mA ^ k)).FG := IsNoetherian.noetherian ⊤
      obtain ⟨s, hs⟩ := hfg_top
      let mkQ : ↥(mA ^ k) →ₗ[A] (↥(mA ^ k) ⧸ (mA ^ (k + 1)).submoduleOf _) :=
        ((mA ^ (k + 1)).submoduleOf (mA ^ k)).mkQ
      refine ⟨s.image mkQ, ?_⟩
      rw [eq_top_iff]; intro q _
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
      have ha_mem : a ∈ Submodule.span A (s : Set (↥(mA ^ k))) := hs.symm ▸ Submodule.mem_top
      refine Submodule.span_induction
        (p := fun x _ => mkQ x ∈ Submodule.span A ((s.image mkQ : Finset _) : Set _))
        ?_ ?_ ?_ ?_ ha_mem
      · intro x hx
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem mkQ hx))
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ ihx ihy
        rw [map_add]; exact Submodule.add_mem _ ihx ihy
      · intro c x _ ihx
        rw [map_smul]; exact Submodule.smul_mem _ c ihx
    have hq_fin : Module.length A (↥(mA ^ k) ⧸ (mA ^ (k + 1)).submoduleOf _) ≠ ⊤ :=
      (Submodule.topEquiv (R := A) (M := ↥(mA ^ k) ⧸ (mA ^ (k + 1)).submoduleOf _)).length_eq ▸
        length_ne_top_of_fg_annihilated (A := A) (mA := mA) hmA_eq.symm.le hann hfg_q
    rw [hadd]
    exact WithTop.add_ne_top.mpr ⟨ih, hq_fin⟩

/-- Helper: `Module.length R (R ⧸ (q ⊔ Ideal.span {z})) ≠ ⊤` when `q` is prime and `m^N ≤ q ⊔ span {z}`. -/
private theorem length_quotient_sup_singleton_ne_top {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {q : Ideal R} (hq_prime : q.IsPrime) (hq_le_m : q ≤ maximalIdeal R)
    {z : R} {N : ℕ} (hN : maximalIdeal R ^ N ≤ q ⊔ Ideal.span {z}) :
    Module.length R (R ⧸ (q ⊔ Ideal.span {z})) ≠ ⊤ := by
  let J : Ideal R := q ⊔ Ideal.span {z}
  let A := R ⧸ q
  have : IsNoetherianRing A := isNoetherianRing_of_surjective R A (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  rw [← length_quotient_map_eq (q := q) (I := J) le_sup_left]
  let mA : Ideal A := Ideal.map (Ideal.Quotient.mk q) (maximalIdeal R)
  have hmA_le : mA ≤ maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    refine Ideal.mem_comap.mpr ?_
    change Ideal.Quotient.mk q a ∈ maximalIdeal A
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, hu⟩ := hu
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A)
    have hsub : a * b - 1 ∈ q := by
      have h1 : Ideal.Quotient.mk q (a * b - 1) = 0 := by
        rw [map_sub, map_mul, map_one, ← hu, hb, Units.mul_inv, sub_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hm1 : a * b - 1 ∈ maximalIdeal R := hq_le_m hsub
    have h1m : (1 : R) ∈ maximalIdeal R := by
      have : (1 : R) = a * b - (a * b - 1) := by ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ ha) hm1
    exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  have hmA_ge : maximalIdeal A ≤ mA := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ham : a ∈ maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((IsLocalRing.mem_maximalIdeal (Ideal.Quotient.mk q a)).mp hx) (hu.map _)
    exact Ideal.mem_map_of_mem _ ham
  have hmA_eq : mA = maximalIdeal A := le_antisymm hmA_le hmA_ge
  have hJA_eq : Ideal.map (Ideal.Quotient.mk q) J = Ideal.span ({Ideal.Quotient.mk q z} : Set A) := by
    dsimp only [J]
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    have hq0 : Ideal.map (Ideal.Quotient.mk q) q = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact (Submodule.mem_bot A).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    rw [hq0, bot_sup_eq]
  have hpow_le_JA : mA ^ N ≤ Ideal.map (Ideal.Quotient.mk q) J := by
    change (Ideal.map (Ideal.Quotient.mk q) (maximalIdeal R)) ^ N ≤ Ideal.map (Ideal.Quotient.mk q) J
    rw [← Ideal.map_pow]
    exact Ideal.map_mono hN
  have hle : Module.length A (A ⧸ Ideal.map (Ideal.Quotient.mk q) J) ≤
      Module.length A (A ⧸ mA ^ N) := by
    rw [Module.length_quotient, Module.length_quotient]
    exact Order.coheight_anti hpow_le_JA
  exact ne_top_of_le_ne_top (length_quotient_pow_ne_top mA hmA_eq N) hle

/-- Helper: double quotient `(A ⧸ J') ⧸ map (mk J') K'` has the same `Module.length` as `A ⧸ (K' ⊔ J')`. -/
private theorem length_quotient_submodule_eq_quotient_sup {A : Type*} [CommRing A] (K' J' : Ideal A) :
    Module.length A ((A ⧸ J') ⧸ Submodule.map (Ideal.Quotient.mkₐ A J').toLinearMap K') =
      Module.length A (A ⧸ (K' ⊔ J')) := by
  let mkq : A →ₗ[A] (A ⧸ J') := (Ideal.Quotient.mkₐ A J').toLinearMap
  let S : Submodule A (A ⧸ J') := Submodule.map mkq K'
  let toLin : (A ⧸ J') →ₗ[A] (A ⧸ (K' ⊔ J')) :=
    Submodule.liftQ J' (Ideal.Quotient.mkₐ A (K' ⊔ J')).toLinearMap (fun a ha => by
      rw [LinearMap.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right ha))
  let e : ((A ⧸ J') ⧸ S) ≃ₗ[A] (A ⧸ (K' ⊔ J')) :=
    { toFun := Submodule.liftQ S toLin (by
        rintro _ ⟨x, hx, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hx))
      invFun := Submodule.liftQ (K' ⊔ J') (S.mkQ.comp mkq) (fun a ha => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change mkq a ∈ S
        rw [Submodule.mem_map]
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
        have hsub : x + y - x ∈ J' := by simpa [add_sub_cancel_left] using hy
        refine ⟨x, hx, ?_⟩
        change Ideal.Quotient.mk J' x = Ideal.Quotient.mk J' (x + y)
        rw [← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by convert J'.neg_mem hsub using 1; abel))
      left_inv := fun y => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      right_inv := fun y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact e.length_eq

/-- **Non-proper / curve valuations have linear colength and zero volume**:
if there exists `h : R` with `h ≠ 0` and `v h = ⊤`, then `colength v (n : ℝ) = n * C` for all `n`,
hence `HasVolume hdim hm v 0`. -/
theorem vol_eq_zero_of_exists_top [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) {h : R} (hh0 : h ≠ 0) (hhtop : v h = ⊤) :
    HasVolume hdim hm v 0 := by
  let q : Ideal R := v.toRealVal.topIdeal
  have hq_prime : q.IsPrime := v.toRealVal.topIdeal_isPrime
  have hq_ne_bot : q ≠ ⊥ := fun hbot =>
    hh0 ((Submodule.mem_bot R).mp (hbot ▸ hhtop))
  have hx_m : x ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert x {y})
  have hy_m : y ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hz_ex : ∃ z ∈ maximalIdeal R, v z = 1 := by
    rcases v.norm with hvx | hvy
    · exact ⟨x, hx_m, hvx⟩
    · exact ⟨y, hy_m, hvy⟩
  obtain ⟨z, hz_m, hvz⟩ := hz_ex
  have hz_not_q : z ∉ q := by
    intro hzq
    change v.toRealVal z = ⊤ at hzq
    rw [show v.toRealVal z = 1 from hvz] at hzq
    exact WithTop.one_ne_top hzq
  have hrad : (q ⊔ Ideal.span {z}).radical = maximalIdeal R :=
    radical_sup_singleton_eq_maximalIdeal hdim hm hq_prime hq_ne_bot hz_m hz_not_q
  obtain ⟨N, hN⟩ := pow_maximalIdeal_le_sup_singleton hm hrad
  let J : Ideal R := q ⊔ Ideal.span {z}
  let A := R ⧸ q
  have : IsDomain A := (Ideal.Quotient.isDomain_iff_prime q).mpr hq_prime
  let b : A := Ideal.Quotient.mk q z
  let Jq : ℝ → Ideal A := fun t => Ideal.map (Ideal.Quotient.mk q) (idealGe v.toRealVal t)
  have hq_le_It : ∀ t : ℝ, q ≤ idealGe v.toRealVal t := fun t a ha => by
    change (t : WithTop ℝ) ≤ v.toRealVal a
    have htop : v.toRealVal a = ⊤ := ha
    rw [htop]; exact le_top
  have hlen_quot_eq : ∀ t : ℝ, Module.length A (A ⧸ Jq t) = colength v.toRealVal t := fun t =>
    length_quotient_map_eq (hq_le_It t)
  have hlen_J_eq : Module.length A (A ⧸ Ideal.map (Ideal.Quotient.mk q) J) = Module.length R (R ⧸ J) :=
    length_quotient_map_eq le_sup_left
  have hJ_fin : Module.length R (R ⧸ J) ≠ ⊤ :=
    length_quotient_sup_singleton_ne_top hq_prime v.toRealVal.topIdeal_le_maximalIdeal hN
  have hstep_col : ∀ t : ℝ, colength v.toRealVal (t + 1) ≤ colength v.toRealVal t + Module.length R (R ⧸ J) := by
    intro t
    have hfin_t : Module.length A (A ⧸ Jq t) ≠ ⊤ := by
      rw [hlen_quot_eq t]; exact colength_ne_top hdim hm v t
    have : IsFiniteLength A (A ⧸ Jq t) := Module.length_ne_top_iff.mp hfin_t
    let f₁ : A →ₗ[A] (A ⧸ Jq (t + 1)) :=
      { toFun := fun a => Ideal.Quotient.mk (Jq (t + 1)) (b * a)
        map_add' := fun a₁ a₂ => by rw [mul_add, map_add]
        map_smul' := fun c a => by
          change Ideal.Quotient.mk (Jq (t + 1)) (b * (c * a)) =
            c • Ideal.Quotient.mk (Jq (t + 1)) (b * a)
          rw [Algebra.smul_def, map_mul]
          change Ideal.Quotient.mk (Jq (t + 1)) b * (Ideal.Quotient.mk (Jq (t + 1)) c * Ideal.Quotient.mk (Jq (t + 1)) a) =
            Ideal.Quotient.mk (Jq (t + 1)) c * (Ideal.Quotient.mk (Jq (t + 1)) b * Ideal.Quotient.mk (Jq (t + 1)) a)
          ring }
    have hf₁_ker : ∀ a ∈ Jq t, f₁ a = 0 := fun a ha => by
      change Ideal.Quotient.mk (Jq (t + 1)) (b * a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      refine Ideal.mem_map_of_mem _ ?_
      rw [mem_idealGe_iff]
      change ((t + 1 : ℝ) : WithTop ℝ) ≤ v.toRealVal (z * r)
      have h1_coe : ((1 : ℝ) : WithTop ℝ) = 1 := rfl
      rw [v.toRealVal.map_mul, add_comm (v.toRealVal z) (v.toRealVal r),
        show v.toRealVal z = 1 from hvz, WithTop.coe_add, h1_coe]
      exact add_le_add hr (le_refl (1 : WithTop ℝ))
    let fb : (A ⧸ Jq t) →ₗ[A] (A ⧸ Jq (t + 1)) := Submodule.liftQ (Jq t) f₁ hf₁_ker
    have hfb_inj : Function.Injective fb := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro qbar hqbar
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (Jq t) qbar
      have h0 : Ideal.Quotient.mk (Jq (t + 1)) (b * a) = 0 := hqbar
      have hmem : b * a ∈ Jq (t + 1) := Ideal.Quotient.eq_zero_iff_mem.mp h0
      have ha_lift : ∀ (u : A), b * u ∈ Jq (t + 1) → u ∈ Jq t := by
        intro u hu
        obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective u
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hu
        obtain ⟨s, hs, hqs⟩ := hu
        have hqs' : Ideal.Quotient.mk q (z * r₀) = Ideal.Quotient.mk q s := by
          rw [map_mul, hr₀]; exact hqs.symm
        have hsub_q : z * r₀ - s ∈ q := Ideal.Quotient.eq.mp hqs'
        have hsub_top : v.toRealVal (z * r₀ - s) = ⊤ := hsub_q
        by_cases hr₀q : r₀ ∈ q
        · rw [← hr₀, Ideal.Quotient.eq_zero_iff_mem.mpr hr₀q]
          exact Submodule.zero_mem _
        have hne_top : v.toRealVal (z * r₀) ≠ ⊤ := by
          rw [v.toRealVal.map_mul, show v.toRealVal z = 1 from hvz]
          exact WithTop.add_ne_top.mpr ⟨WithTop.one_ne_top, hr₀q⟩
        have hval_eq : v.toRealVal (z * r₀) = v.toRealVal s := by
          have heq : z * r₀ = s + (z * r₀ - s) := by ring
          rw [heq]
          rcases eq_or_ne (v.toRealVal s) ⊤ with hst | hst
          · exfalso
            have htop_sum : v.toRealVal (s + (z * r₀ - s)) = ⊤ := by
              have h1 : min (v.toRealVal s) (v.toRealVal (z * r₀ - s)) ≤ v.toRealVal (s + (z * r₀ - s)) :=
                v.toRealVal.map_add s (z * r₀ - s)
              rw [hst, hsub_top, min_self] at h1
              exact top_unique h1
            rw [← heq] at htop_sum
            exact hne_top htop_sum
          · have hmin : min (v.toRealVal s) (v.toRealVal (z * r₀ - s)) = v.toRealVal s := by
              rw [hsub_top]; exact min_top_right _
            have hadd_eq := v.toRealVal.v.map_add_of_distinct_val (x := s) (y := z * r₀ - s)
              (by intro heq; exact hst (heq.trans hsub_top))
            change v.toRealVal.v (s + (z * r₀ - s)) = _
            rw [hadd_eq]
            change min (v.toRealVal s) (v.toRealVal (z * r₀ - s)) = v.toRealVal s
            exact hmin
        have hr₀_ge : (t : WithTop ℝ) ≤ v.toRealVal r₀ := by
          have h1 : ((t + 1 : ℝ) : WithTop ℝ) ≤ v.toRealVal (z * r₀) := hval_eq.symm ▸ hs
          rw [v.toRealVal.map_mul, show v.toRealVal z = 1 from hvz, WithTop.coe_add] at h1
          have h1' : ((1 : ℝ) : WithTop ℝ) = 1 := rfl
          rw [h1', add_comm (1 : WithTop ℝ) (v.toRealVal r₀)] at h1
          exact (WithTop.add_le_add_iff_right WithTop.one_ne_top).mp h1
        rw [← hr₀]
        exact Ideal.mem_map_of_mem _ hr₀_ge
      exact (Submodule.Quotient.mk_eq_zero (Jq t)).mpr (ha_lift a hmem)
    let Rfb : Submodule A (A ⧸ Jq (t + 1)) := LinearMap.range fb
    let mkQRfb : (A ⧸ Jq (t + 1)) →ₗ[A] ((A ⧸ Jq (t + 1)) ⧸ Rfb) := Rfb.mkQ
    have hfb_exact : Function.Exact fb mkQRfb := fun y => by
      constructor
      · intro hy
        have hy_mem : y ∈ Rfb := (Submodule.Quotient.mk_eq_zero Rfb).mp hy
        exact hy_mem
      · rintro ⟨x, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero Rfb).mpr ⟨x, rfl⟩
    have hlen_fb := Module.length_eq_add_of_exact fb mkQRfb hfb_inj
      (Submodule.mkQ_surjective Rfb) hfb_exact
    let K' : Ideal A := Ideal.map (Ideal.Quotient.mk q) J
    let mkq : A →ₗ[A] (A ⧸ Jq (t + 1)) := (Ideal.Quotient.mkₐ A (Jq (t + 1))).toLinearMap
    let S : Submodule A (A ⧸ Jq (t + 1)) := Submodule.map mkq K'
    have hrange_eq : Rfb = S := by
      ext y
      change (∃ qbar : A ⧸ Jq t, fb qbar = y) ↔
        ∃ x ∈ K', Ideal.Quotient.mk (Jq (t + 1)) x = y
      constructor
      · rintro ⟨qbar, rfl⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qbar
        refine ⟨b * a, ?_, rfl⟩
        have hKz : Ideal.span ({b} : Set A) ≤ K' :=
          (Ideal.span_singleton_le_iff_mem (I := K')).mpr
            (Ideal.mem_map_of_mem _ ((le_sup_right : Ideal.span ({z} : Set R) ≤ J) (Ideal.subset_span rfl)))
        exact hKz (Ideal.mem_span_singleton'.mpr ⟨a, mul_comm a b⟩)
      · rintro ⟨x, hx, rfl⟩
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hr
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw
        have hq_eq : Ideal.Quotient.mk q (u + c * z) = b * Ideal.Quotient.mk q c := by
          have hu0 : Ideal.Quotient.mk q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
          rw [map_add, hu0, zero_add, map_mul]
          dsimp only [b]; ring
        refine ⟨Ideal.Quotient.mk (Jq t) (Ideal.Quotient.mk q c), ?_⟩
        change Ideal.Quotient.mk (Jq (t + 1)) (b * Ideal.Quotient.mk q c) =
          Ideal.Quotient.mk (Jq (t + 1)) (Ideal.Quotient.mk q (u + c * z))
        rw [hq_eq]
    have hcoker_le : Module.length A ((A ⧸ Jq (t + 1)) ⧸ Rfb) ≤
        Module.length A (A ⧸ K') := by
      rw [show Module.length A ((A ⧸ Jq (t + 1)) ⧸ Rfb) =
          Module.length A ((A ⧸ Jq (t + 1)) ⧸ S) from congrArg (fun T : Submodule A (A ⧸ Jq (t + 1)) =>
            Module.length A ((A ⧸ Jq (t + 1)) ⧸ T)) hrange_eq]
      rw [length_quotient_submodule_eq_quotient_sup K' (Jq (t + 1)),
        Module.length_quotient, Module.length_quotient]
      exact Order.coheight_anti (le_sup_left : K' ≤ K' ⊔ Jq (t + 1))
    calc colength v.toRealVal (t + 1)
        = Module.length A (A ⧸ Jq (t + 1)) := (hlen_quot_eq (t + 1)).symm
      _ = Module.length A (A ⧸ Jq t) + Module.length A ((A ⧸ Jq (t + 1)) ⧸ Rfb) := hlen_fb
      _ = colength v.toRealVal t + Module.length A ((A ⧸ Jq (t + 1)) ⧸ Rfb) := by rw [hlen_quot_eq t]
      _ ≤ colength v.toRealVal t + Module.length A (A ⧸ K') := add_le_add le_rfl hcoker_le
      _ = colength v.toRealVal t + Module.length R (R ⧸ J) := by rw [hlen_J_eq]
  have hlin : ∀ n : ℕ, colength v.toRealVal (n : ℝ) ≤ (n : ℕ∞) * Module.length R (R ⧸ J) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      have htop : idealGe v.toRealVal 0 = ⊤ := by
        ext r; simp only [Submodule.mem_top, iff_true, mem_idealGe_iff, WithTop.coe_zero]
        exact v.toRealVal.nn r
      have hsub : Subsingleton (R ⧸ idealGe v.toRealVal 0) := by
        rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      exact (Module.length_eq_zero_iff.mpr hsub).le
    | succ n ih =>
      calc colength v.toRealVal ((n + 1 : ℕ) : ℝ)
          ≤ colength v.toRealVal (n : ℝ) + Module.length R (R ⧸ J) := by
            simpa [Nat.cast_add, Nat.cast_one] using hstep_col (n : ℝ)
        _ ≤ (n : ℕ∞) * Module.length R (R ⧸ J) + Module.length R (R ⧸ J) := add_le_add ih le_rfl
        _ = ((n + 1 : ℕ) : ℕ∞) * Module.length R (R ⧸ J) := by push_cast; ring
  obtain ⟨C, hC⟩ := WithTop.ne_top_iff_exists.mp hJ_fin
  have hC_lim : Tendsto (fun n : ℕ => (C : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (C : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfin_n := colength_ne_top hdim hm v (n : ℝ)
    have hle_n : (colength v.toRealVal (n : ℝ)).toNat ≤ n * C := by
      have h1 : ((colength v.toRealVal (n : ℝ)).toNat : ℕ∞) ≤ ((n * C : ℕ) : ℕ∞) := by
        rw [ENat.natCast_toNat hfin_n]
        calc colength v.toRealVal (n : ℝ)
            ≤ (n : ℕ∞) * Module.length R (R ⧸ J) := hlin n
          _ = (n : ℕ∞) * (C : ℕ∞) := by rw [← hC]; rfl
          _ = ((n * C : ℕ) : ℕ∞) := by rw [ENat.natCast_mul]
      exact WithTop.coe_le_coe.mp h1
    have hreal : colengthReal v.toRealVal (n : ℝ) ≤ (n : ℝ) * (C : ℝ) := by
      change ((colength v.toRealVal (n : ℝ)).toNat : ℝ) ≤ (n : ℝ) * (C : ℝ)
      rw [← Nat.cast_mul]
      exact_mod_cast hle_n
    have hdiv : colengthReal v.toRealVal (n : ℝ) / (n : ℝ) ^ 2 ≤ (n : ℝ) * (C : ℝ) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hreal (by positivity)
    have heq_div : (n : ℝ) * (C : ℝ) / (n : ℝ) ^ 2 = (C : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    exact heq_div ▸ hdiv

/-- **Zero-volume dichotomy for non-proper centered valuations**:
if `¬ IsProperVal v` (`∃ h ≠ 0, v h = ⊤`), then `HasVolume hdim hm v 0`;
if `IsProperVal v` has positive volume `V > 0`, then `colengthReal v n / n → +∞`. -/
theorem exists_volume_zero_of_not_proper [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (v : CenteredVal R x y) :
    (∃ h : R, h ≠ 0 ∧ v h = ⊤ ∧ HasVolume hdim hm v 0) ∨
      (IsProperVal v ∧ ∀ V : ℝ, HasVolume hdim hm v V → 0 < V →
        Tendsto (fun n : ℕ => colengthReal v.toRealVal (n : ℝ) / (n : ℝ)) atTop atTop) := by
  by_cases hv : IsProperVal v
  · exact Or.inr ⟨hv, fun V hV hpos => colength_div_nat_tendsto_atTop_of_pos_volume hdim hm v hV hpos⟩
  · have hex : ∃ h : R, h ≠ 0 ∧ v h = ⊤ := by
      by_contra hall; push Not at hall
      apply hv; rw [IsProperVal, eq_bot_iff]; intro a ha
      rw [RealVal.mem_topIdeal_iff] at ha
      by_contra ha0; exact hall a ha0 ha
    obtain ⟨h, hh0, hhtop⟩ := hex
    exact Or.inl ⟨h, hh0, hhtop, vol_eq_zero_of_exists_top hdim hm v hh0 hhtop⟩

/-- **Volume skewness inequality**: for any `v ∈ V₁`, if `HasVolume hdim hm v.1 V` and
`HasVolume hdim hm (pushVal φ x y hm h2 hφx hφy v) W`, then `c(g, v)^2 * V ≤ d^2 * W`. -/
theorem skewness_volume_ineq [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (φ : R →+* R) (hflat : RingHom.Flat φ)
    (hdim : embeddingDim R = 2)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    {d : ℕ} (hlen : Module.length R (R ⧸ (maximalIdeal R).map φ) = (d : ℕ∞) ^ 2)
    (v : ProperCenteredVal R x y) {V W : ℝ}
    (hV : HasVolume hdim hm v.1 V) (hW : HasVolume hdim hm (pushVal φ x y hm h2 hφx hφy v) W) :
    (attractionReal φ x y hm h2 hφx hφy v) ^ 2 * V ≤ (d : ℝ) ^ 2 * W := by
  let c : ℝ := attractionReal φ x y hm h2 hφx hφy v
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (attractionReal_ge_two φ x y hm h2 hφx hφy v)
  let w : CenteredVal R x y := pushVal φ x y hm h2 hφx hφy v
  have hscale := tendsto_volume_scale hdim hm v.1 hc_pos hV
  have hrhs : Tendsto (fun n : ℕ => (d : ℝ) ^ 2 * (colengthReal w.toRealVal (n : ℝ) / ((n : ℝ) ^ 2)))
      atTop (𝓝 ((d : ℝ) ^ 2 * W)) := tendsto_const_nhds.mul hW
  refine le_of_tendsto_of_tendsto (hscale.const_mul (c ^ 2)) hrhs ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hskew := colength_skew φ hflat hm h2 hφx hφy hlen v n
  have hfin_c := colength_ne_top hdim hm v.1 (c * (n : ℝ))
  have hfin_n := colength_ne_top hdim hm w (n : ℝ)
  rw [← ENat.natCast_toNat hfin_c, ← ENat.natCast_toNat hfin_n, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.cast_le] at hskew
  have hreal : colengthReal v.1.toRealVal (c * (n : ℝ)) ≤
      (d : ℝ) ^ 2 * colengthReal w.toRealVal (n : ℝ) := by
    change ((colength v.1.toRealVal (c * (n : ℝ))).toNat : ℝ) ≤
      (d : ℝ) ^ 2 * ((colength w.toRealVal (n : ℝ)).toNat : ℝ)
    exact_mod_cast hskew
  have hdiv := div_le_div_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
  have heq : c ^ 2 * (colengthReal v.1.toRealVal (c * (n : ℝ)) / ((c * (n : ℝ)) ^ 2)) =
      colengthReal v.1.toRealVal (c * (n : ℝ)) / ((n : ℝ) ^ 2) := by
    field_simp [hc_pos.ne', hn_pos.ne']
  rw [heq]
  simpa [mul_div_assoc] using hdiv

/-- **Skewness inequality (`eq:skew`, `main.tex` line 1441)**:
`c(f, ν)^2 * α(f_• ν) ≤ d^2 * α(ν)` where `α(ν) = V⁻¹`. -/
theorem skewness_ineq [IsDomain R] [IsRegularLocalRing R] {x y : R}
    (φ : R →+* R) (hflat : RingHom.Flat φ)
    (hdim : embeddingDim R = 2)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    {d : ℕ} (hlen : Module.length R (R ⧸ (maximalIdeal R).map φ) = (d : ℕ∞) ^ 2)
    (v : ProperCenteredVal R x y) {V W : ℝ}
    (hV : HasVolume hdim hm v.1 V)
    (hW : HasVolume hdim hm (pushVal φ x y hm h2 hφx hφy v) W)
    (hV_pos : 0 < V) :
    (attractionReal φ x y hm h2 hφx hφy v) ^ 2 * W⁻¹ ≤ (d : ℝ) ^ 2 * V⁻¹ := by
  have hskew := skewness_volume_ineq φ hflat hdim hm h2 hφx hφy hlen v hV hW
  have hW_nn : 0 ≤ W := by
    refine ge_of_tendsto hW (Eventually.of_forall fun n => div_nonneg (colengthReal_bounds hdim hm _ n).1 (by positivity))
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · rw [← hW0, inv_zero, mul_zero]
    exact mul_nonneg (sq_nonneg (d : ℝ)) (inv_nonneg.mpr hV_pos.le)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hW_pos hV_pos]
  linarith

/-- Bridge to the negative-definite exceptional pairing Cauchy–Schwarz skewness inequality
in `ExceptionalPairing.lean` (`main.tex`, lines 1429–1442). -/
theorem exceptional_skew_bridge {ι : Type} [Fintype ι] (B : ExceptionalForm ι)
    (x y : ι → ℝ) {c d α β : ℝ} (hb : 0 < β)
    (hx : B.pair x x = α) (hy : B.pair y y = d ^ 2 * β) (hxy : B.pair x y = c * β) :
    c ^ 2 * β ≤ d ^ 2 * α :=
  B.skew x y hb hx hy hxy

/-! ## Part 5: Monotonicity of volume and non-quasimonomial end exclusion -/

/-- **Monotonicity of algebraic volume (`u ≤ v → vol v ≤ vol u`)**:
if `u ≤ v` pointwise on `CenteredVal R x y`, then `idealGe v t ≤ idealGe u t` for every `t`,
hence `colength v n ≤ colength u n` and `W ≤ V`. -/
theorem vol_le_of_le [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    {u v : CenteredVal R x y} (huv : u ≤ v)
    {V W : ℝ} (hV : HasVolume hdim hm u V) (hW : HasVolume hdim hm v W) :
    W ≤ V := by
  refine le_of_tendsto_of_tendsto hW hV (Eventually.of_forall fun n => ?_)
  have hle : idealGe u.toRealVal (n : ℝ) ≤ idealGe v.toRealVal (n : ℝ) := fun a ha =>
    (show ((n : ℝ) : WithTop ℝ) ≤ u.v a from ha).trans (huv a)
  have hcol : colengthReal v.toRealVal (n : ℝ) ≤ colengthReal u.toRealVal (n : ℝ) := by
    have hfin_v := colength_ne_top hdim hm v (n : ℝ)
    have hfin_u := colength_ne_top hdim hm u (n : ℝ)
    have h1 : colength v.toRealVal (n : ℝ) ≤ colength u.toRealVal (n : ℝ) := by
      change Module.length R (R ⧸ idealGe v.toRealVal (n : ℝ)) ≤
        Module.length R (R ⧸ idealGe u.toRealVal (n : ℝ))
      rw [Module.length_quotient, Module.length_quotient]
      exact Order.coheight_anti hle
    rw [← ENat.natCast_toNat hfin_v, ← ENat.natCast_toNat hfin_u, Nat.cast_le] at h1
    change ((colength v.toRealVal (n : ℝ)).toNat : ℝ) ≤
      ((colength u.toRealVal (n : ℝ)).toNat : ℝ)
    exact_mod_cast h1
  exact div_le_div_of_nonneg_right hcol (by positivity)

/-- **Strict anti-monotonicity under a linear colength bound**:
if there exists `C > 1` such that `colength v (C * n) ≤ colength u n` for all `n`,
and `0 < V`, then `W * C ^ 2 ≤ V` and `W < V` strictly. -/
theorem vol_strict_anti_of_linear_bound [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    {u v : CenteredVal R x y} {C : ℝ} (hC : 1 < C)
    {V W : ℝ} (hV : HasVolume hdim hm u V) (hV_pos : 0 < V)
    (hW : HasVolume hdim hm v W)
    (hbound : ∀ n : ℕ, colength v.toRealVal (C * (n : ℝ)) ≤ colength u.toRealVal (n : ℝ)) :
    W * C ^ 2 ≤ V ∧ W < V := by
  have hC_pos : 0 < C := lt_trans zero_lt_one hC
  have hscale := tendsto_volume_scale hdim hm v hC_pos hW
  have hWC : W * C ^ 2 ≤ V := by
    rw [mul_comm W (C ^ 2)]
    refine le_of_tendsto_of_tendsto (hscale.const_mul (C ^ 2)) hV ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfin_v := colength_ne_top hdim hm v (C * (n : ℝ))
    have hfin_u := colength_ne_top hdim hm u (n : ℝ)
    have h1 := hbound n
    rw [← ENat.natCast_toNat hfin_v, ← ENat.natCast_toNat hfin_u, Nat.cast_le] at h1
    have hreal : colengthReal v.toRealVal (C * (n : ℝ)) ≤ colengthReal u.toRealVal (n : ℝ) := by
      change ((colength v.toRealVal (C * (n : ℝ))).toNat : ℝ) ≤ ((colength u.toRealVal (n : ℝ)).toNat : ℝ)
      exact_mod_cast h1
    have hdiv := div_le_div_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    have heq : C ^ 2 * (colengthReal v.toRealVal (C * (n : ℝ)) / ((C * (n : ℝ)) ^ 2)) =
        colengthReal v.toRealVal (C * (n : ℝ)) / ((n : ℝ) ^ 2) := by
      field_simp [hC_pos.ne', hn_pos.ne']
    rw [heq]
    exact hdiv
  have hW_nn : 0 ≤ W :=
    ge_of_tendsto hW (Eventually.of_forall fun n => div_nonneg (colengthReal_bounds hdim hm v n).1 (by positivity))
  refine ⟨hWC, ?_⟩
  have hC2 : 1 < C ^ 2 := by nlinarith
  nlinarith [hV_pos, hC2, hW_nn]

/-- **Strict anti-monotonicity for multiplicatively separated valuations (`∀ a, lam * u a ≤ v a`)**:
if `1 < lam`, `∀ a, (lam : WithTop ℝ) * u a ≤ v a`, and `0 < V`, then `W * lam ^ 2 ≤ V` and `W < V` strictly. -/
theorem vol_strict_anti_of_scaled [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (hdim : embeddingDim R = 2) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    {u v : CenteredVal R x y} {lam : ℝ} (hlam : 1 < lam)
    {V W : ℝ} (hV : HasVolume hdim hm u V) (hV_pos : 0 < V)
    (hW : HasVolume hdim hm v W)
    (hsep : ∀ a : R, (lam : WithTop ℝ) * u a ≤ v a) :
    W * lam ^ 2 ≤ V ∧ W < V := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hbound : ∀ n : ℕ, colength v.toRealVal (lam * (n : ℝ)) ≤ colength u.toRealVal (n : ℝ) := by
    intro n
    have hle : idealGe u.toRealVal (n : ℝ) ≤ idealGe v.toRealVal (lam * (n : ℝ)) := by
      intro a ha
      rw [mem_idealGe_iff] at ha ⊢
      have h1 : ((n : ℝ) : WithTop ℝ) ≤ u a := ha
      have h2 : (lam : WithTop ℝ) * ((n : ℝ) : WithTop ℝ) ≤ (lam : WithTop ℝ) * u a := by
        cases hu : u a with
        | top =>
          rw [WithTop.mul_top (ne_of_gt (WithTop.coe_lt_coe.mpr hlam_pos))]
          exact le_top
        | coe r =>
          rw [hu] at h1
          rw [← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_le_coe]
          exact mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp h1) hlam_pos.le
      exact h2.trans (hsep a)
    change Module.length R (R ⧸ idealGe v.toRealVal (lam * (n : ℝ))) ≤
      Module.length R (R ⧸ idealGe u.toRealVal (n : ℝ))
    rw [Module.length_quotient, Module.length_quotient]
    exact Order.coheight_anti hle
  exact vol_strict_anti_of_linear_bound hdim hm hlam hV hV_pos hW hbound

/-- **Non-quasimonomial end exclusion (`main.tex`, lines 1443–1444)**:
if `v ∈ V₁` has `c(g, v) = d` and `vol (g_• v) < vol v`, then contradiction from `eq:skew`! -/
theorem no_increasing_maximal_segment [IsDomain R] {x y : R} [IsRegularLocalRing R]
    (φ : R →+* R) (hflat : RingHom.Flat φ)
    (hdim : embeddingDim R = 2)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    {d : ℕ}
    (hlen : Module.length R (R ⧸ (maximalIdeal R).map φ) = (d : ℕ∞) ^ 2)
    (v : ProperCenteredVal R x y) {V W : ℝ}
    (hV : HasVolume hdim hm v.1 V) (hW : HasVolume hdim hm (pushVal φ x y hm h2 hφx hφy v) W)
    (hc : attractionReal φ x y hm h2 hφx hφy v = (d : ℝ))
    (hlt : W < V) :
    False := by
  have hskew := skewness_volume_ineq φ hflat hdim hm h2 hφx hφy hlen v hV hW
  rw [hc] at hskew
  have hV_nn : 0 ≤ V :=
    ge_of_tendsto hV (Eventually.of_forall fun n => div_nonneg (colengthReal_bounds hdim hm v.1 n).1 (by positivity))
  have hW_nn : 0 ≤ W :=
    ge_of_tendsto hW (Eventually.of_forall fun n => div_nonneg (colengthReal_bounds hdim hm _ n).1 (by positivity))
  have hd2 : 2 ≤ (d : ℝ) := hc ▸ attractionReal_ge_two φ x y hm h2 hφx hφy v
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- **Non-quasimonomial end exclusion from the negative-definite exceptional pairing**
(`ExceptionalPairing.lean`, `ExceptionalForm.no_increasing_image`, `main.tex` lines 1429–1444):
if `B : ExceptionalForm ι` is negative definite and `x, y : ι → ℝ` satisfy `B.pair x x = α > 0`,
`B.pair y y = d^2 * β > 0`, `B.pair x y = d * β` with `0 < β < α`, then contradiction. -/
theorem exceptional_no_increasing {ι : Type} [Fintype ι] (B : ExceptionalForm ι)
    (x y : ι → ℝ) {d α β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hx : B.pair x x = α) (hy : B.pair y y = d ^ 2 * β) (hxy : B.pair x y = d * β)
    (hαβ : α < β) : False :=
  B.no_increasing_image x y hd hβ hx hy hxy hαβ

end VolumeAndSkew

/-! ## Part 6: Existence of a maximal-attraction valuation & Order-preserving tree fixed point -/

section MaximalAttractionExistence

open DML.ProjectivePlane
/-- **Existence of a maximal-attraction valuation (`c(g, v_*) = d`) on a compact invariant subset
`S ⊆ V₁`**: if `S ⊆ ProperCenteredVal R x y` is nonempty, compact, invariant under `pushProper`,
and its iterates satisfy `∀ k ≥ 1, (∀ v ∈ S, attractionReal (φ^k) v ≤ d^k) ∧ (∃ v ∈ S, d^k ≤ attractionReal (φ^k) v)`
with `d > 0`, then by compactness of `S` and the cocycle identity `attractionReal_pow_succ`,
there exists `v_* ∈ S` achieving `c(φ, v_*) = d`. -/
theorem exists_attraction_eq_degree {R : Type*} [CommRing R] [IsLocalRing R] {x y : R}
    (φ : R →+* R) (hφ_inj : Function.Injective φ)
    (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (h2 : (maximalIdeal R).map φ ≤ maximalIdeal R ^ 2)
    (hφx : φ x ≠ 0) (hφy : φ y ≠ 0)
    {d : ℕ} (hd : 0 < d)
    (S : Set (ProperCenteredVal R x y)) (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (hS_inv : ∀ v ∈ S, pushProper φ hφ_inj x y hm h2 hφx hφy v ∈ S)
    (hupper : ∀ (k : ℕ) (hk : 1 ≤ k) (v : ProperCenteredVal R x y), v ∈ S →
      attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v ≤ (d : ℝ) ^ k)
    (hlower : ∀ (k : ℕ) (hk : 1 ≤ k), ∃ v ∈ S,
      (d : ℝ) ^ k ≤ attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) :
    ∃ v ∈ S,
      attractionReal φ x y hm h2 hφx hφy v = (d : ℝ) := by
  obtain ⟨v_max, hv_max_S, hv_max⟩ := hS_comp.exists_isMaxOn hS_ne
    (continuous_attractionReal φ x y hm h2 hφx hφy).continuousOn
  let M : ℝ := attractionReal φ x y hm h2 hφx hφy v_max
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hM_nn : 0 ≤ M := le_trans (by norm_num) (attractionReal_ge_two φ x y hm h2 hφx hφy v_max)
  have hpow1_max : attractionReal (φ ^ 1) x y hm (map_pow_le_sq φ hm h2 1 le_rfl)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) 1)
      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) 1) v_max = M := by
    change WithTop.untop (rawMin φ x y v_max.1) _ = M
    rfl
  have hpush_eq : ∀ (k : ℕ) (hk : 1 ≤ k) (v : ProperCenteredVal R x y) (a : R),
      pushVal (φ ^ (k + 1)) x y hm (map_pow_le_sq φ hm h2 (k + 1) (by omega))
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) (k + 1))
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) (k + 1)) v a =
      pushVal φ x y hm h2 hφx hφy
        (pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) a := by
    intro k hk v a
    rw [pushVal_apply, pushVal_apply]
    change WithTop.map _ (v.1 ((φ ^ (k + 1)) a)) = WithTop.map _ (pushVal (φ ^ k) _ _ hm _ _ _ v (φ a))
    rw [pushVal_apply]
    have hc_pos : 0 < attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v :=
      lt_of_lt_of_le (by norm_num) (attractionReal_ge_two (φ ^ k) x y hm _ _ _ v)
    have hc_ne0 : (attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v : WithTop ℝ) ≠ 0 :=
      ne_of_gt (WithTop.coe_lt_coe.mpr hc_pos)
    have hcomp : v.1 ((φ ^ (k + 1)) a) = v.1 ((φ ^ k) (φ a)) := by rw [pow_succ]; rfl
    rw [hcomp]
    set c_k := attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v
    cases hvz : v.1 ((φ ^ k) (φ a)) with
    | top =>
      rw [WithTop.map_top]
      exact (WithTop.map_top _).symm
    | coe r =>
      simp only [WithTop.map_coe, WithTop.coe_inj]
      set d_φ := attractionReal φ x y hm h2 hφx hφy (pushProper (φ ^ k)
        (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v)
      have hd_pos : 0 < d_φ := lt_of_lt_of_le (by norm_num) (attractionReal_ge_two φ x y hm h2 hφx hφy _)
      have hcoc_real : attractionReal (φ ^ (k + 1)) x y hm (map_pow_le_sq φ hm h2 (k + 1) (by omega))
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) (k + 1))
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) (k + 1)) v =
          c_k * d_φ :=
        attractionReal_pow_succ φ hφ_inj x y hm h2 hφx hφy k hk v
      rw [hcoc_real]
      field_simp [hc_pos.ne', hd_pos.ne']
  have hS_inv_pow : ∀ (k : ℕ) (hk : 1 ≤ k) (v : ProperCenteredVal R x y), v ∈ S →
      pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
        (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v ∈ S := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro v hvS
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · change pushProper φ hφ_inj x y hm h2 hφx hφy v ∈ S
        exact hS_inv v hvS
      · have hk1 : 1 ≤ k := hk_pos
        have hv' : pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm
            (map_pow_le_sq φ hm h2 k hk1)
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v ∈ S :=
          ih hk1 v hvS
        have hstep := hS_inv _ hv'
        have heq : pushProper (φ ^ (k + 1)) (ringHom_pow_injective hφ_inj (k + 1)) x y hm
            (map_pow_le_sq φ hm h2 (k + 1) (by omega))
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) (k + 1))
            (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) (k + 1)) v =
          pushProper φ hφ_inj x y hm h2 hφx hφy
            (pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk1)
              (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
              (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) := by
          ext a
          exact hpush_eq k hk1 v a
        rwa [heq]
  have hM_le : M ≤ (d : ℝ) := by
    have h1 := hupper 1 le_rfl v_max hv_max_S
    rw [hpow1_max, pow_one] at h1
    exact h1
  have hM_ge : (d : ℝ) ≤ M := by
    by_contra hlt
    push Not at hlt
    have hiter : ∀ (k : ℕ) (hk : 1 ≤ k) (v : ProperCenteredVal R x y), v ∈ S →
        attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
          (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v ≤ M ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro v hvS
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have h1 : attractionReal (φ ^ 1) x y hm (map_pow_le_sq φ hm h2 1 le_rfl)
              (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) 1)
              (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) 1) v ≤ M :=
            hv_max hvS
          simpa using h1
        · have hk1 : 1 ≤ k := hk_pos
          have hcoc := attractionReal_pow_succ φ hφ_inj x y hm h2 hφx hφy k hk1 v
          calc attractionReal (φ ^ (k + 1)) x y hm (map_pow_le_sq φ hm h2 (k + 1) (by omega))
                (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) (k + 1))
                (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) (k + 1)) v
              = attractionReal (φ ^ k) x y hm (map_pow_le_sq φ hm h2 k hk1)
                  (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
                  (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v *
                  attractionReal φ x y hm h2 hφx hφy
                    (pushProper (φ ^ k) (ringHom_pow_injective hφ_inj k) x y hm (map_pow_le_sq φ hm h2 k hk1)
                      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφx (by rw [h0, map_zero])) k)
                      (ringHom_pow_ne_zero hφ_inj (fun h0 => hφy (by rw [h0, map_zero])) k) v) := hcoc
            _ ≤ M ^ k * M :=
                mul_le_mul (ih hk1 v hvS) (hv_max (hS_inv_pow k hk1 v hvS))
                  (le_trans (by norm_num) (attractionReal_ge_two φ x y hm h2 hφx hφy _))
                  (pow_nonneg hM_nn k)
            _ = M ^ (k + 1) := (pow_succ M k).symm
    obtain ⟨v_d, hv_dS, hv_d⟩ := hlower 2 (by decide)
    have hle_M2 := hv_d.trans (hiter 2 (by decide) v_d hv_dS)
    have hM2_lt : M ^ 2 < (d : ℝ) ^ 2 := pow_lt_pow_left₀ hlt hM_nn (by decide : 2 ≠ 0)
    linarith
  exact ⟨v_max, hv_max_S, le_antisymm hM_le hM_ge⟩

/-! Every continuous self-map `f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1` has a fixed point. -/
theorem fixed_point_Icc (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (hf : Continuous f) :
    ∃ t : Set.Icc (0 : ℝ) 1, f t = t := by
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc (0 : ℝ) 1 (by norm_num)
  have hclamp_cont : Continuous clamp := continuous_projIcc
  let G : ℝ → ℝ := fun t => clamp t - (f (clamp t)).1
  have hG_cont : Continuous G :=
    (continuous_subtype_val.comp hclamp_cont).sub (continuous_subtype_val.comp (hf.comp hclamp_cont))
  have hG0 : G 0 ≤ 0 := by
    dsimp only [G, clamp]
    have h0 : (Set.projIcc (0 : ℝ) 1 (by norm_num) 0).1 = 0 := by simp
    rw [h0, sub_nonpos]
    exact (f (clamp 0)).2.1
  have hG1 : 0 ≤ G 1 := by
    dsimp only [G, clamp]
    have h1 : (Set.projIcc (0 : ℝ) 1 (by norm_num) 1).1 = 1 := by simp
    rw [h1, sub_nonneg]
    exact (f (clamp 1)).2.2
  have hmem : (0 : ℝ) ∈ Set.Icc (G 0) (G 1) := ⟨hG0, hG1⟩
  have h0_mem : (0 : ℝ) ∈ G '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hG_cont.continuousOn hmem
  obtain ⟨t, _, hGt⟩ := h0_mem
  refine ⟨clamp t, ?_⟩
  ext
  dsimp only [G] at hGt
  linarith

/-- **Fixed-point theorem on a continuously parameterized invariant segment in a compact tree**:
if `γ : Set.Icc (0 : ℝ) 1 → T` is continuous, `F : T → T` maps `γ` into `γ` via a continuous
retraction `s : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1` (`F (γ t) = γ (s t)`), then `F` has a
fixed point `F (γ t_*) = γ t_*`. -/
theorem fixed_point_of_invariant_segment {T : Type*} [TopologicalSpace T]
    (F : T → T) (γ : Set.Icc (0 : ℝ) 1 → T)
    (s : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (hs : Continuous s)
    (hinv : ∀ t : Set.Icc (0 : ℝ) 1, F (γ t) = γ (s t)) :
    ∃ x : T, F x = x := by
  obtain ⟨t, ht⟩ := fixed_point_Icc s hs
  exact ⟨γ t, by rw [hinv t, ht]⟩

end MaximalAttractionExistence

end DML.ValuationTree










