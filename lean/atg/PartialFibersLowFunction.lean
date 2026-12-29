import DML.Sparse
import Overlap
import NormalizedChain
import FibrationHeight
import PrimeChainExclusion
import PrimeIntersectionSign
import EffectivePrimePresentation
import DivisorFrame
import SurfaceIntersectionPairing
import AmpleIntersection
import FixedCoverGalois
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Functions on a finite cover (`lem:lowfunction`, §17.1)

Formalizes §17.1 (`main.tex` lines 3615–3693):
Under `eq:growing` (`D_i → ∞` and `m_i → ∞`) on a `NormalizedChain π f` for a polarized
surface endomorphism `f : X ⟶ X` (`f^* H ≅ H^δ`, `δ > 1`), for a fixed dominant generically
finite cover `p : W ⟶ X` (with `[W.Fn : X.Fn] < ∞`) and a nonconstant rational function
`u ∈ W.Fn \ K`, and any fixed degree bound `M : ℕ`, the set of indices `i` for which some
smooth projective curve `Γ_i` over `C_i` dominating `C_i` has
`funcDegree K Γ_i.Fn (ψ_i.mapFn u) ≤ M` (counting constant maps as degree `0`) has upper
Banach density zero (`DML.Sparse`).

Structure:
1. `funcDegree`, extension monotonicity, and bounded-bidegree polynomial relations on `(ℙ¹)²`
   (`exists_bivariate_rel_of_funcDegree_le`).
2. Case 1 (Independence on an ambient component `Z`): finite-free algebra model `B / A`,
   multiplication-matrix determinant expansion in a fixed finite-dimensional subspace of `K(X)`,
   nonvanishing by independence, vanishing along `C_{i+k}` on a sheet, and uniform pole-degree
   bound via `effective_prime_presentation` and surface intersection pairing contradicting
   `D_i → ∞` (`fixed_subspace_principal_degree_bound`, `independence_contradicts_growing_reg`,
   `independence_contradicts_growing`).
3. Case 2 (Dependence on `Z`): Stein factorization `K(u) ⊆ K(B_u) ⊆ K(W)`, parameter base
   `K(B)`, preservation under `(f^k)^*`, incidence field `K(J) = K(X) · K(B_u)`,
   uniform fiber degree bound `≤ d₂ * M`, and lifted degree growth contradicting
   `lem:baseprojection` (`q = 1` via `CurveBaseTrace.tendsto_of_q_eq_one`, `q > 1` via
   `baseProjection_q_gt_one_dml` / height excess).
4. Main theorem `lem_lowfunction` and finite-family corollary `lem_lowfunction_finite_family`.
-/

noncomputable section

namespace DML.PartialFibers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard DML.FibrationHeight IsLocalRing

/-! ### Section 1: Function degree and bounded-bidegree polynomial relations on `(ℙ¹)²` -/

section FunctionDegree

/-- Swapping variables `X₁ ↔ X₂` on `k[X₁][X₂]`. -/
def swapBiv {k : Type*} [CommRing k] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial k) :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

private theorem swapBiv_monomial {k : Type*} [CommRing k] (n : ℕ) (q : Polynomial k) :
    swapBiv (Polynomial.monomial n q) =
      q.eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X * (Polynomial.C Polynomial.X) ^ n := by
  simp only [swapBiv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]

theorem swapBiv_eval₂ {k K₀ : Type*} [CommRing k] [CommRing K₀] [Algebra k K₀]
    (P : Polynomial (Polynomial k)) (b c : K₀) :
    (swapBiv P).eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) c) b =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) b) c := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    have hadd : swapBiv (p₁ + p₂) = swapBiv p₁ + swapBiv p₂ := map_add swapBiv p₁ p₂
    rw [hadd, Polynomial.eval₂_add, h₁, h₂, ← Polynomial.eval₂_add]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      have hm : Polynomial.monomial n (q₁ + q₂) =
          Polynomial.monomial n q₁ + Polynomial.monomial n q₂ := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_add, add_mul]
      have hm' : swapBiv (Polynomial.monomial n (q₁ + q₂)) =
          swapBiv (Polynomial.monomial n q₁) + swapBiv (Polynomial.monomial n q₂) := by
        rw [hm, map_add]
      rw [hm', Polynomial.eval₂_add, h₁, h₂]
      conv_rhs => rw [hm, Polynomial.eval₂_add]
    | monomial i a =>
      simp only [swapBiv_monomial, Polynomial.eval₂_monomial, RingHom.comp_apply,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem swapBiv_involutive {k : Type*} [CommRing k] :
    Function.Involutive (@swapBiv k _) := by
  intro P
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    have hadd1 : swapBiv (p₁ + p₂) = swapBiv p₁ + swapBiv p₂ := map_add swapBiv p₁ p₂
    have hadd2 : swapBiv (swapBiv p₁ + swapBiv p₂) = swapBiv (swapBiv p₁) + swapBiv (swapBiv p₂) :=
      map_add swapBiv _ _
    rw [hadd1, hadd2, h₁, h₂]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      have hm : Polynomial.monomial n (q₁ + q₂) =
          Polynomial.monomial n q₁ + Polynomial.monomial n q₂ := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_add, add_mul]
      have hm1 : swapBiv (Polynomial.monomial n (q₁ + q₂)) =
          swapBiv (Polynomial.monomial n q₁) + swapBiv (Polynomial.monomial n q₂) := by
        rw [hm, map_add]
      rw [hm1, map_add, h₁, h₂, hm]
    | monomial i a =>
      have hL : swapBiv (Polynomial.monomial n (Polynomial.monomial i a)) =
          Polynomial.C (Polynomial.C a) * Polynomial.X ^ i * (Polynomial.C Polynomial.X) ^ n := by
        simp only [swapBiv_monomial, Polynomial.eval₂_monomial, RingHom.comp_apply,
          Polynomial.C_mul_X_pow_eq_monomial]
      rw [hL, map_mul, map_mul, map_pow, map_pow]
      have hCa : swapBiv (Polynomial.C (Polynomial.C a)) = Polynomial.C (Polynomial.C a) := by
        simp [swapBiv]
      have hX1 : swapBiv (Polynomial.X : Polynomial (Polynomial k)) = Polynomial.C Polynomial.X := by
        simp [swapBiv]
      have hX2 : swapBiv (Polynomial.C Polynomial.X : Polynomial (Polynomial k)) = Polynomial.X := by
        simp [swapBiv]
      rw [hCa, hX1, hX2]
      rw [← Polynomial.C_pow, ← map_mul, ← Polynomial.C_mul_X_pow_eq_monomial (n := n)]
      congr 1
      rw [Polynomial.C_mul_X_pow_eq_monomial]

/-- Swapping variables `X₁ ↔ X₂` on `k[X₁][X₂]` preserves irreducibility. -/
theorem swapBiv_irreducible {k : Type*} [CommRing k]
    {P : Polynomial (Polynomial k)} (hP : Irreducible P) :
    Irreducible (swapBiv P) := by
  have hmul : ∀ a b : Polynomial (Polynomial k), swapBiv (a * b) = swapBiv a * swapBiv b :=
    fun a b => map_mul swapBiv a b
  have h1 : swapBiv (1 : Polynomial (Polynomial k)) = 1 := map_one swapBiv
  have hunit : ∀ u : Polynomial (Polynomial k), IsUnit u → IsUnit (swapBiv u) := by
    rintro u ⟨v, rfl⟩
    have hvv' : swapBiv (v : Polynomial (Polynomial k)) *
        swapBiv (v⁻¹ : (Polynomial (Polynomial k))ˣ).1 = 1 := by
      rw [← hmul, Units.mul_inv, h1]
    exact isUnit_iff_exists_inv.mpr ⟨swapBiv (v⁻¹ : (Polynomial (Polynomial k))ˣ).1, hvv'⟩
  refine ⟨fun hu => hP.not_isUnit ?_, fun a b hab => ?_⟩
  · rcases hu with ⟨v, hv⟩
    have hv1 : swapBiv (swapBiv P) * swapBiv (v⁻¹ : (Polynomial (Polynomial k))ˣ).1 = 1 := by
      rw [← hv, ← hmul, Units.mul_inv, h1]
    rw [swapBiv_involutive] at hv1
    exact isUnit_iff_exists_inv.mpr ⟨swapBiv (v⁻¹ : (Polynomial (Polynomial k))ˣ).1, hv1⟩
  · have hab' : P = swapBiv a * swapBiv b := by
      rw [← hmul, ← hab, swapBiv_involutive]
    rcases hP.isUnit_or_isUnit hab' with ha | hb
    · exact Or.inl (swapBiv_involutive a ▸ hunit _ ha)
    · exact Or.inr (swapBiv_involutive b ▸ hunit _ hb)

private theorem swapBiv_coeff_coeff {k : Type*} [CommRing k]
    (P : Polynomial (Polynomial k)) (d q : ℕ) :
    ((swapBiv P).coeff d).coeff q = (P.coeff q).coeff d := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, h₁, h₂]
  | monomial n r =>
    rw [swapBiv_monomial, ← Polynomial.C_pow, Polynomial.coeff_mul_C]
    have h2 : ∀ p : Polynomial k,
        (p.eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X).coeff d =
          Polynomial.C (p.coeff d) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [Polynomial.eval₂_add, Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂, map_add]
      | monomial m a =>
        rw [Polynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        split_ifs with hdm
        · subst hdm; simp
        · simp [Polynomial.coeff_monomial, Ne.symm hdm]
    rw [h2 r, Polynomial.coeff_C_mul, Polynomial.coeff_monomial]
    split_ifs with hn
    · subst hn; simp
    · simp [Ne.symm hn]

/-- For any `P ∈ k[X₁][X₂]` and any `q : ℕ`, the `X₁`-degree of the `X₂^q`-coefficient of `P`
is bounded above by the `X`-degree of `swapBiv P`. -/
theorem coeff_natDegree_le_swapBiv_natDegree {k : Type*} [CommRing k]
    (P : Polynomial (Polynomial k)) (q : ℕ) :
    (P.coeff q).natDegree ≤ (swapBiv P).natDegree := by
  by_cases hq : P.coeff q = 0
  · rw [hq, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · let d := (P.coeff q).natDegree
    suffices hne : (swapBiv P).coeff d ≠ 0 from Polynomial.le_natDegree_of_ne_zero hne
    intro hzero
    have hcoeff0 : ((swapBiv P).coeff d).coeff q = 0 := by rw [hzero, Polynomial.coeff_zero]
    rw [swapBiv_coeff_coeff] at hcoeff0
    exact Polynomial.leadingCoeff_ne_zero.mpr hq hcoeff0

private theorem swapBiv_C_coeff {k : Type*} [CommRing k] (Q₀ : Polynomial k) (m : ℕ) :
    (swapBiv (Polynomial.C Q₀)).coeff m = Polynomial.C (Q₀.coeff m) := by
  induction Q₀ using Polynomial.induction_on' generalizing m with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, hp m, hq m]
  | monomial i a =>
    have h1 : Polynomial.C (Polynomial.monomial i a) =
        Polynomial.C (Polynomial.C a) * (Polynomial.C Polynomial.X) ^ i := by
      rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [h1, map_mul, map_pow]
    have hCa : swapBiv (Polynomial.C (Polynomial.C a)) = Polynomial.C (Polynomial.C a) := by
      simp [swapBiv]
    have hX : swapBiv (Polynomial.C Polynomial.X : Polynomial (Polynomial k)) = Polynomial.X := by
      simp [swapBiv]
    rw [hCa, hX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm, Ne.symm hm]

/-- If `P ∈ k[X₁][X₂]` is nonzero, `P(u₁, u₂) = 0`, and `u₂` is transcendental
over `k`, then `(swapBiv P).natDegree > 0`. -/
theorem swapBiv_natDegree_pos_of_transcendental {k L : Type*} [CommRing k] [Field L]
    [Algebra k L] {P : Polynomial (Polynomial k)} (hP_ne : P ≠ 0)
    {u₁ u₂ : L} (htr₂ : ∀ q : Polynomial k, q ≠ 0 → q.eval₂ (algebraMap k L) u₂ ≠ 0)
    (hP_ev : P.eval₂ (Polynomial.eval₂RingHom (algebraMap k L) u₁) u₂ = 0) :
    0 < (swapBiv P).natDegree := by
  by_contra h0
  have hz : (swapBiv P).natDegree = 0 := Nat.le_zero.mp (not_lt.mp h0)
  let Q₀ : Polynomial k := (swapBiv P).coeff 0
  have hC : swapBiv P = Polynomial.C Q₀ := Polynomial.eq_C_of_natDegree_eq_zero hz
  have hP_eq : P = swapBiv (Polynomial.C Q₀) := by
    calc P = swapBiv (swapBiv P) := (swapBiv_involutive P).symm
      _ = swapBiv (Polynomial.C Q₀) := congrArg swapBiv hC
  have hP_eq_sum : P = ∑ m ∈ Finset.range (Q₀.natDegree + 1),
      Polynomial.monomial m (Polynomial.C (Q₀.coeff m)) := by
    apply Polynomial.ext
    intro m
    rw [hP_eq, swapBiv_C_coeff, Polynomial.finsetSum_coeff]
    by_cases hm : m ≤ Q₀.natDegree
    · rw [Finset.sum_eq_single m]
      · rw [Polynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      · intro r _ hrm; simp [Polynomial.coeff_monomial, hrm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      · intro r hr
        have hrm : r ≠ m := fun h => hm (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        simp [Polynomial.coeff_monomial, hrm]
  have hQ₀_ev : Q₀.eval₂ (algebraMap k L) u₂ = 0 := by
    have h1 := hP_ev
    rw [hP_eq_sum, Polynomial.eval₂_finsetSum] at h1
    rw [Polynomial.eval₂_eq_sum_range]
    convert h1 using 2 with m
    simp only [Polynomial.eval₂_monomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro hQ0
    apply hP_ne
    rw [hP_eq, hQ0, map_zero, map_zero]
  exact htr₂ Q₀ hQ₀_ne hQ₀_ev

/-- Every irreducible polynomial in `R[X]` over a UFD of positive degree is primitive. -/
theorem isPrimitive_of_irreducible_natDegree_pos {R : Type*} [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] {p : Polynomial R}
    (hirr : Irreducible p) (hdeg : 0 < p.natDegree) : p.IsPrimitive := by
  refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr ?_
  intro r hr
  rcases hr with ⟨q, hq⟩
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact Polynomial.isUnit_C.mp hu
  · exfalso
    rcases hu with ⟨u, rfl⟩
    have hpu : p = Polynomial.C r * (u : Polynomial R) := hq
    have hu_ne : (u : Polynomial R) ≠ 0 := u.ne_zero
    have hC_ne : (Polynomial.C r : Polynomial R) ≠ 0 := left_ne_zero_of_mul (hpu ▸ hirr.ne_zero)
    have hdeg_u : 0 < (u : Polynomial R).natDegree := by
      have hmul : p.natDegree = (Polynomial.C r).natDegree + (u : Polynomial R).natDegree := by
        rw [hpu, Polynomial.natDegree_mul hC_ne hu_ne]
      rw [Polynomial.natDegree_C, zero_add] at hmul
      omega
    rcases isUnit_iff_exists_inv.mp u.isUnit with ⟨v, hv⟩
    have hv_ne : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
    have hdeg_v : (u : Polynomial R).natDegree + v.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hu_ne hv_ne, hv, Polynomial.natDegree_one]
    omega

/-- A transcendental element `u` over `K` induces an injective evaluation `Polynomial.aeval u`. -/
theorem aeval_injective_of_transcendental {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : L} (htr : Transcendental K u) :
    Function.Injective (Polynomial.aeval u : Polynomial K →ₐ[K] L) := by
  intro p q hpq
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  apply htr
  exact ⟨p - q, hsub, by simp [map_sub, hpq]⟩

/-- Canonical `K(u)`-algebra structure on `L` for `u : L`. -/
@[instance_reducible]
def adjoinAlg (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] (u : L) :
    Algebra (IntermediateField.adjoin K ({u} : Set L)) L :=
  (IntermediateField.adjoin K ({u} : Set L)).val.toAlgebra

/-- Degree of a rational function `u ∈ L` over a base field `K`, counting constants
(`u ∈ Set.range (algebraMap K L)`) as degree `0`, and nonconstants as `[L : K(u)]`. -/
def funcDegree (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] (u : L) : ℕ := by
  classical
  exact if u ∈ Set.range (algebraMap K L) then 0
    else
      letI : Algebra (IntermediateField.adjoin K ({u} : Set L)) L := adjoinAlg K u
      Module.finrank (IntermediateField.adjoin K ({u} : Set L)) L

theorem funcDegree_of_mem_range {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : L} (hu : u ∈ Set.range (algebraMap K L)) : funcDegree K u = 0 := by
  classical
  unfold funcDegree
  simp [hu]

theorem funcDegree_eq_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : L} (hu : u ∉ Set.range (algebraMap K L)) :
    funcDegree K u =
      @Module.finrank (IntermediateField.adjoin K ({u} : Set L)) L _ _
        (@Algebra.toModule (IntermediateField.adjoin K ({u} : Set L)) L _ _ (adjoinAlg K u)) := by
  classical
  unfold funcDegree
  simp [hu]
  rfl

private theorem finrank_eq_of_ringEquiv_smul {E₁ E₂ L₁ L₂ : Type*}
    [Field E₁] [Field E₂] [AddCommGroup L₁] [AddCommGroup L₂]
    [Module E₁ L₁] [Module E₂ L₂]
    (isoE : E₁ ≃+* E₂) (e : L₁ ≃+ L₂)
    (hsmul : ∀ (a : E₁) (x : L₁), e (a • x) = isoE a • e x) :
    Module.finrank E₁ L₁ = Module.finrank E₂ L₂ := by
  classical
  by_cases hfin : Module.Finite E₁ L₁
  · let b₁ := Module.finBasis E₁ L₁
    let v₂ : Fin (Module.finrank E₁ L₁) → L₂ := fun i => e (b₁ i)
    have hli : LinearIndependent E₂ v₂ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg1 : ∑ j : Fin (Module.finrank E₁ L₁), isoE.symm (g j) • b₁ j = 0 := by
        apply e.injective
        rw [map_sum, map_zero]
        refine (Finset.sum_congr rfl fun j _ => (hsmul (isoE.symm (g j)) (b₁ j)).trans ?_).trans hg
        rw [isoE.apply_symm_apply]
      have h0 := (Fintype.linearIndependent_iff.mp b₁.linearIndependent) _ hg1 i
      exact isoE.symm.injective (by simpa using h0)
    have hsp : ⊤ ≤ Submodule.span E₂ (Set.range v₂) := by
      intro y _
      have hy : e.symm y = ∑ j, b₁.repr (e.symm y) j • b₁ j := (b₁.sum_repr (e.symm y)).symm
      have hy' : y = ∑ j, isoE (b₁.repr (e.symm y) j) • v₂ j := by
        calc y = e (e.symm y) := (e.apply_symm_apply y).symm
          _ = e (∑ j, b₁.repr (e.symm y) j • b₁ j) := congrArg e hy
          _ = ∑ j, e (b₁.repr (e.symm y) j • b₁ j) := map_sum e _ _
          _ = ∑ j, isoE (b₁.repr (e.symm y) j) • v₂ j :=
              Finset.sum_congr rfl fun j _ => hsmul _ _
      rw [hy']
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    let b₂ : Module.Basis (Fin (Module.finrank E₁ L₁)) E₂ L₂ := Module.Basis.mk hli hsp
    have hcard := Module.finrank_eq_card_basis b₂
    simpa using hcard.symm
  · have h0 : Module.finrank E₁ L₁ = 0 := Module.finrank_of_not_finite hfin
    by_cases hfin2 : Module.Finite E₂ L₂
    · let b₂ := Module.finBasis E₂ L₂
      have hsp : ⊤ ≤ Submodule.span E₁ (Set.range (fun i => e.symm (b₂ i))) := by
        intro x _
        have hx : e x = ∑ j, b₂.repr (e x) j • b₂ j := (b₂.sum_repr (e x)).symm
        have hx' : x = ∑ j, isoE.symm (b₂.repr (e x) j) • e.symm (b₂ j) := by
          apply e.injective
          rw [map_sum]
          calc e x = ∑ j, b₂.repr (e x) j • b₂ j := hx
            _ = ∑ j, e (isoE.symm (b₂.repr (e x) j) • e.symm (b₂ j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hsmul, isoE.apply_symm_apply, e.apply_symm_apply]
        rw [hx']
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      let fset : Finset L₁ := Finset.univ.image (fun i => e.symm (b₂ i))
      have hfset : Submodule.span E₁ (fset : Set L₁) = ⊤ := by
        simpa [fset] using hsp
      have hfin1' : Module.Finite E₁ L₁ :=
        Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨fset, Set.toFinite (fset : Set L₁), hfset⟩)
      exact (hfin hfin1').elim
    · rw [h0, Module.finrank_of_not_finite hfin2]

/-- Under a `K`-algebra isomorphism `e : L₁ ≃ₐ[K] L₂`, `funcDegree` is preserved. -/
theorem funcDegree_algEquiv {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] (e : L₁ ≃ₐ[K] L₂) (u : L₁) :
    funcDegree K (e u) = funcDegree K u := by
  classical
  by_cases hu : u ∈ Set.range (algebraMap K L₁)
  · obtain ⟨c, rfl⟩ := hu
    rw [funcDegree_of_mem_range ⟨c, rfl⟩, funcDegree_of_mem_range ⟨c, (e.commutes c).symm⟩]
  · have heu : e u ∉ Set.range (algebraMap K L₂) := by
      rintro ⟨c, hc⟩
      apply hu
      refine ⟨c, e.injective ?_⟩
      rw [e.commutes, hc]
    rw [funcDegree_eq_finrank hu, funcDegree_eq_finrank heu]
    let E₁ := IntermediateField.adjoin K ({u} : Set L₁)
    let E₂ := IntermediateField.adjoin K ({e u} : Set L₂)
    have hmap : E₁.map e.toAlgHom = E₂ := by
      dsimp [E₁, E₂]
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    let congE : E₁.map e.toAlgHom ≃+* E₂ :=
      { toFun := fun x => ⟨x.1, hmap ▸ x.2⟩
        invFun := fun x => ⟨x.1, hmap.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    let isoE : E₁ ≃+* E₂ := (IntermediateField.equivMap E₁ e.toAlgHom).toRingEquiv.trans congE
    let φ₁ : E₁ →+* L₂ := e.toRingHom.comp E₁.val.toRingHom
    let : Algebra E₁ L₂ := φ₁.toAlgebra
    let : Module E₁ L₁ := @Algebra.toModule E₁ L₁ _ _ (adjoinAlg K u)
    let : Module E₁ L₂ := inferInstance
    have hsmul : ∀ (a : E₁) (x : L₁), e.toAddEquiv (a • x) = isoE a • e.toAddEquiv x := by
      intro a x
      change e (a.1 * x) = e a.1 * e x
      exact map_mul e a.1 x
    exact (finrank_eq_of_ringEquiv_smul isoE e.toAddEquiv hsmul).symm

private lemma finrank_adjoin_eq_mul {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [Algebra L₁ L₂] [IsScalarTower K L₁ L₂]
    [FiniteDimensional L₁ L₂] (u : L₁) :
    @Module.finrank (IntermediateField.adjoin K ({algebraMap L₁ L₂ u} : Set L₂)) L₂ _ _
      (@Algebra.toModule _ _ _ _ (adjoinAlg K (algebraMap L₁ L₂ u))) =
    @Module.finrank (IntermediateField.adjoin K ({u} : Set L₁)) L₁ _ _
      (@Algebra.toModule _ _ _ _ (adjoinAlg K u)) * Module.finrank L₁ L₂ := by
  classical
  let E₁ := IntermediateField.adjoin K ({u} : Set L₁)
  let E₂ := IntermediateField.adjoin K ({algebraMap L₁ L₂ u} : Set L₂)
  let ι : L₁ →ₐ[K] L₂ := IsScalarTower.toAlgHom K L₁ L₂
  have hmap : E₁.map ι = E₂ := by
    dsimp [E₁, E₂]
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let congE : E₁.map ι ≃+* E₂ :=
    { toFun := fun x => ⟨x.1, hmap ▸ x.2⟩
      invFun := fun x => ⟨x.1, hmap.symm ▸ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let isoE : E₁ ≃+* E₂ := (E₁.equivMap ι).toRingEquiv.trans congE
  have hfin_eq : @Module.finrank E₂ L₂ _ _ (@Algebra.toModule E₂ L₂ _ _ (adjoinAlg K (algebraMap L₁ L₂ u))) =
      Module.finrank E₁ L₂ :=
    (finrank_eq_of_ringEquiv_smul isoE (AddEquiv.refl L₂) (fun a x => by
      simp only [AddEquiv.refl_apply, Algebra.smul_def]
      rfl)).symm
  rw [hfin_eq]
  have htower : IsScalarTower E₁ L₁ L₂ := ⟨fun a x y => by
    simp only [Algebra.smul_def]
    change ι (a.1 * x) * y = ι a.1 * (ι x * y)
    rw [map_mul, mul_assoc]⟩
  exact (Module.finrank_mul_finrank E₁ L₁ L₂).symm

/-- Under a finite field extension `L₂ / L₁` over `K`, `funcDegree` multiplies by at most
`Module.finrank L₁ L₂`. -/
theorem funcDegree_comp_le {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [Algebra L₁ L₂] [IsScalarTower K L₁ L₂]
    [FiniteDimensional L₁ L₂] (u : L₁) :
    funcDegree K (algebraMap L₁ L₂ u) ≤ Module.finrank L₁ L₂ * funcDegree K u := by
  classical
  by_cases hu : u ∈ Set.range (algebraMap K L₁)
  · obtain ⟨c, rfl⟩ := hu
    rw [← IsScalarTower.algebraMap_apply K L₁ L₂, funcDegree_of_mem_range ⟨c, rfl⟩,
      funcDegree_of_mem_range ⟨c, rfl⟩, mul_zero]
  · have hιu : algebraMap L₁ L₂ u ∉ Set.range (algebraMap K L₂) := by
      rintro ⟨c, hc⟩
      apply hu
      refine ⟨c, (IsScalarTower.toAlgHom K L₁ L₂).injective ?_⟩
      change (IsScalarTower.toAlgHom K L₁ L₂) (algebraMap K L₁ c) = (IsScalarTower.toAlgHom K L₁ L₂) u
      rw [AlgHom.commutes]
      exact hc
    rw [funcDegree_eq_finrank hu, funcDegree_eq_finrank hιu, finrank_adjoin_eq_mul u, Nat.mul_comm]

private theorem isFractionRing_poly_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : L} (htr : Transcendental K u) :
    let E := IntermediateField.adjoin K ({u} : Set L)
    let ev : Polynomial K →ₐ[K] L := Polynomial.aeval u
    let algP : Polynomial K →+* E :=
      RingHom.codRestrict ev.toRingHom E.toSubring (fun p => by
        change ev p ∈ E
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
        | monomial n a =>
          rw [Polynomial.aeval_monomial]
          exact E.mul_mem (E.algebraMap_mem a)
            (Subalgebra.pow_mem E.toSubalgebra (IntermediateField.mem_adjoin_simple_self K u) n))
    let : Algebra (Polynomial K) E := algP.toAlgebra
    IsFractionRing (Polynomial K) E := by
  classical
  intro E ev algP
  let : Algebra (Polynomial K) E := algP.toAlgebra
  have halg_inj : Function.Injective (algebraMap (Polynomial K) E) := fun p q hpq =>
    aeval_injective_of_transcendental htr (congrArg Subtype.val hpq)
  have : FaithfulSMul (Polynomial K) E :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial K) E).mpr halg_inj
  refine
    { map_units := fun y => ?_
      surj := fun x => ?_
      exists_of_eq := fun {a b} hab => ?_ }
  · rcases y with ⟨q, hq⟩
    rw [mem_nonZeroDivisors_iff_ne_zero] at hq
    exact IsUnit.mk0 _ (fun h0 => hq (halg_inj (by simpa using h0)))
  · rcases x with ⟨x_val, hx⟩
    have hrep : ∃ p q : Polynomial K, q ≠ 0 ∧ x_val * ev q = ev p := by
      induction hx using IntermediateField.adjoin_induction with
      | mem z hz =>
        have hzu : z = u := Set.mem_singleton_iff.mp hz
        subst hzu
        exact ⟨Polynomial.X, 1, one_ne_zero, by simp [ev]⟩
      | algebraMap c =>
        exact ⟨Polynomial.C c, 1, one_ne_zero, by simp [ev]⟩
      | add a b _ _ ha hb =>
        obtain ⟨pa, qa, hqa, ha⟩ := ha
        obtain ⟨pb, qb, hqb, hb⟩ := hb
        refine ⟨pa * qb + pb * qa, qa * qb, mul_ne_zero hqa hqb, ?_⟩
        calc (a + b) * ev (qa * qb)
            = (a * ev qa) * ev qb + (b * ev qb) * ev qa := by
              simp only [map_mul, ev]; ring
          _ = ev pa * ev qb + ev pb * ev qa := by rw [ha, hb]
          _ = ev (pa * qb + pb * qa) := by simp only [map_add, map_mul, ev]
      | mul a b _ _ ha hb =>
        obtain ⟨pa, qa, hqa, ha⟩ := ha
        obtain ⟨pb, qb, hqb, hb⟩ := hb
        refine ⟨pa * pb, qa * qb, mul_ne_zero hqa hqb, ?_⟩
        calc (a * b) * ev (qa * qb)
            = (a * ev qa) * (b * ev qb) := by simp only [map_mul, ev]; ring
          _ = ev pa * ev pb := by rw [ha, hb]
          _ = ev (pa * pb) := by simp only [map_mul, ev]
      | inv a _ ha =>
        by_cases ha_ne : a = 0
        · exact ⟨0, 1, one_ne_zero, by simp [ha_ne]⟩
        · obtain ⟨pa, qa, hqa, ha⟩ := ha
          have hpa : pa ≠ 0 := by
            intro h0
            rw [h0, map_zero] at ha
            have hq_ne : ev qa ≠ 0 := fun hq =>
              hqa (aeval_injective_of_transcendental htr (by simpa using hq))
            have : a * ev qa = 0 := by simpa using ha.symm
            rcases mul_eq_zero.mp this with h1 | h2
            · exact ha_ne h1
            · exact hq_ne h2
          refine ⟨qa, pa, hpa, ?_⟩
          have ha' : ev qa = a⁻¹ * ev pa := by
            calc ev qa = a⁻¹ * (a * ev qa) := by field_simp [ha_ne]
              _ = a⁻¹ * ev pa := by rw [ha]
          exact ha'.symm
    obtain ⟨p, q, hq, hpq⟩ := hrep
    refine ⟨⟨p, ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩⟩, ?_⟩
    apply Subtype.ext
    change x_val * ev q = ev p
    exact hpq
  · refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact halg_inj hab

private lemma exists_primitive_part {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {g : Polynomial R} (hg0 : g ≠ 0) :
    ∃ (d : R) (g₁ : Polynomial R), d ≠ 0 ∧ g₁.IsPrimitive ∧ g₁.natDegree = g.natDegree ∧
      g₁ ∣ g := by
  have hd_ne : g.content ≠ 0 := by
    intro h0
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hdvd : g.content ∣ g.coeff g.natDegree := Polynomial.content_dvd_coeff g.natDegree
    rw [h0, zero_dvd_iff] at hdvd
    exact h1 hdvd
  exact ⟨g.content, Polynomial.primPart g, hd_ne, Polynomial.isPrimitive_primPart g,
    Polynomial.natDegree_primPart g, Polynomial.primPart_dvd g⟩

private lemma exists_pos_deg_irreducible_factor_poly {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {g : Polynomial R} (hg0 : g ≠ 0) (hgdeg : 0 < g.natDegree) :
    ∃ P : Polynomial R, Irreducible P ∧ P ∣ g ∧ 0 < P.natDegree := by
  classical
  have hprim_irr : ∀ (n : ℕ) (h : Polynomial R), h.IsPrimitive → h.natDegree = n →
      0 < h.natDegree → ∃ P : Polynomial R, Irreducible P ∧ P ∣ h ∧ 0 < P.natDegree := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h hprim hn hdeg
      have hh0 : h ≠ 0 := fun h0 => by
        have hz : h.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
        exact lt_irrefl 0 (hdeg.trans_eq hz)
      have hnu : ¬ IsUnit h := fun hu => by
        have h0 : h.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hlt : (0 : ℕ) < 0 := hdeg.trans_eq h0
        exact lt_irrefl (0 : ℕ) hlt
      by_cases hirr : Irreducible h
      · exact ⟨h, hirr, dvd_rfl, hn ▸ hdeg⟩
      · have hsplit : ∃ a b : Polynomial R, h = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
          by_contra hno
          exact hirr ⟨hnu, fun a b hab => by
            by_contra hboth
            exact hno ⟨a, b, hab, fun ha => hboth (Or.inl ha), fun hb => hboth (Or.inr hb)⟩⟩
        obtain ⟨a, b, hab, hau, hbu⟩ := hsplit
        have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hh0)
        have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hh0)
        have hsum : n = a.natDegree + b.natDegree := by
          rw [← hn, hab, Polynomial.natDegree_mul ha0 hb0]
        have ha_pos : 0 < a.natDegree := by
          by_contra ha_z
          have hz : a.natDegree = 0 := Nat.le_zero.mp (Nat.not_lt.mp ha_z)
          have hCa := Polynomial.eq_C_of_natDegree_eq_zero hz
          have ha_dvd : Polynomial.C (a.coeff 0) ∣ h := ⟨b, by conv_lhs => rw [hab, hCa]⟩
          have hu0 : IsUnit (a.coeff 0) :=
            (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) (a.coeff 0) ha_dvd
          have hua : IsUnit a := by
            rw [hCa]
            exact (Polynomial.isUnit_C (x := a.coeff 0)).mpr hu0
          exact hau hua
        have hb_pos : 0 < b.natDegree := by
          by_contra hb_z
          have hz : b.natDegree = 0 := Nat.le_zero.mp (Nat.not_lt.mp hb_z)
          have hCb := Polynomial.eq_C_of_natDegree_eq_zero hz
          have hb_dvd : Polynomial.C (b.coeff 0) ∣ h := ⟨a, by conv_lhs => rw [hab, hCb, mul_comm]⟩
          have hu0 : IsUnit (b.coeff 0) :=
            (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) (b.coeff 0) hb_dvd
          have hub : IsUnit b := by
            rw [hCb]
            exact (Polynomial.isUnit_C (x := b.coeff 0)).mpr hu0
          exact hbu hub
        have hb_lt : b.natDegree < n := by
          rw [hsum]
          exact Nat.lt_add_of_pos_left ha_pos
        have hb_prim : b.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc =>
          (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) c
            (hc.trans ⟨a, by rw [hab, mul_comm]⟩)
        obtain ⟨P, hP_irr, hPb, hPpos⟩ := ih b.natDegree hb_lt b hb_prim rfl hb_pos
        exact ⟨P, hP_irr, hPb.trans ⟨a, by rw [hab, mul_comm]⟩, hPpos⟩
  obtain ⟨_, g₁, _, hg₁_prim, hg₁_deg, hg₁_dvd⟩ := exists_primitive_part hg0
  obtain ⟨P, hP_irr, hP_dvd, hP_pos⟩ := hprim_irr g₁.natDegree g₁ hg₁_prim rfl (hg₁_deg ▸ hgdeg)
  exact ⟨P, hP_irr, hP_dvd.trans hg₁_dvd, hP_pos⟩

/-- Clearing denominators for an irreducible polynomial over a fraction field of a Euclidean domain:
given an irreducible polynomial `f ∈ E[X]` of positive degree over `E = Frac(R)` (`R` a Euclidean domain),
there exists an irreducible `P ∈ R[X]` with `P.natDegree = f.natDegree` and `P.map (algebraMap R E)`
associated to `f` in `E[X]`. -/
private theorem exists_irreducible_of_fraction {R E : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [UniqueFactorizationMonoid R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    {f : Polynomial E} (hf_irr : Irreducible f) (hf_deg : 0 < f.natDegree) :
    ∃ P : Polynomial R, Irreducible P ∧ P.natDegree = f.natDegree ∧
      Associated (P.map (algebraMap R E)) f := by
  classical
  have hR_inj : Function.Injective (algebraMap R E) := IsFractionRing.injective R E
  have hcoeff : ∀ k : ℕ, ∃ a b : R, b ≠ 0 ∧ algebraMap R E b * f.coeff k = algebraMap R E a := by
    intro k
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors R) (f.coeff k)
    have hb_ne : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    exact ⟨a, b.1, hb_ne, by simpa [mul_comm] using hb⟩
  choose a b hb_ne hcoeff_eq using hcoeff
  let d : R := ∏ k ∈ Finset.range (f.natDegree + 1), b k
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hb_ne k
  have hdE_ne : algebraMap R E d ≠ 0 := fun h0 => hd_ne (hR_inj (by simpa using h0))
  let Q₀ : Polynomial R :=
    ∑ k ∈ Finset.range (f.natDegree + 1),
      Polynomial.monomial k (a k * ∏ j ∈ (Finset.range (f.natDegree + 1)).erase k, b j)
  have hQ₀_map : Q₀.map (algebraMap R E) = Polynomial.C (algebraMap R E d) * f := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < f.natDegree + 1
    · have hmem : k ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr hk
      rw [Finset.sum_eq_single k]
      · simp only [ite_true, map_mul]
        have hd_split : algebraMap R E d =
            algebraMap R E (∏ j ∈ (Finset.range (f.natDegree + 1)).erase k, b j) *
              algebraMap R E (b k) := by
          rw [← map_mul]
          congr 1
          rw [mul_comm]
          exact (Finset.mul_prod_erase (Finset.range (f.natDegree + 1)) b hmem).symm
        rw [hd_split, ← hcoeff_eq k]
        ring
      · intro m _ hmk; simp [hmk]
      · intro hnot; exact (hnot hmem).elim
    · rw [Finset.sum_eq_zero]
      · rw [map_zero]
        have hgt : f.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · intro m hm
        have hmk : m ≠ k := by
          intro h; subst h; exact hk (Finset.mem_range.mp hm)
        simp [hmk]
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hQ₀_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hdE_ne) hf_irr.ne_zero hQ₀_map.symm
  obtain ⟨P, hP_irr, hP_dvd, hP_deg_pos⟩ := exists_pos_deg_irreducible_factor_poly hQ₀_ne (by
    by_contra h0
    have hz : Q₀.natDegree = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    have hdeg0 : (Q₀.map (algebraMap R E)).natDegree = f.natDegree := by
      rw [hQ₀_map, Polynomial.natDegree_C_mul hdE_ne]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.map_C, Polynomial.natDegree_C] at hdeg0
    exact (lt_irrefl 0 (hdeg0.symm ▸ hf_deg)).elim)
  have hP_prim : P.IsPrimitive := isPrimitive_of_irreducible_natDegree_pos hP_irr hP_deg_pos
  have hP_map_irr : Irreducible (P.map (algebraMap R E)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hP_irr
  have hP_map_dvd_prod : P.map (algebraMap R E) ∣ Polynomial.C (algebraMap R E d) * f := by
    rw [← hQ₀_map]
    rcases hP_dvd with ⟨r, hr⟩
    exact ⟨r.map (algebraMap R E), by rw [hr, Polynomial.map_mul]⟩
  have hP_map_dvd_f : P.map (algebraMap R E) ∣ f := by
    have hprime : Prime (P.map (algebraMap R E)) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_map_irr
    rcases hprime.dvd_or_dvd hP_map_dvd_prod with h1 | h2
    · exfalso
      rcases h1 with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 =>
        mul_ne_zero (Polynomial.C_ne_zero.mpr hdE_ne) hf_irr.ne_zero
          (by rw [hq, h0, mul_zero, zero_mul])
      have hmul := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hP_map_irr.ne_zero hq_ne] at hmul
      have hPpos : 0 < (P.map (algebraMap R E)).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective hR_inj]; exact hP_deg_pos
      omega
    · exact h2
  have hassoc : Associated (P.map (algebraMap R E)) f := by
    rcases hP_map_dvd_f with ⟨q, hq⟩
    rcases hf_irr.isUnit_or_isUnit hq with hu | hu
    · exact (hP_map_irr.not_isUnit hu).elim
    · have hu_eq : (↑hu.unit : Polynomial E) = q := hu.unit_spec.symm
      exact ⟨hu.unit, (congrArg (P.map (algebraMap R E) * ·) hu_eq).trans hq.symm⟩
  have hdeg_eq : P.natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hR_inj]
    rcases hassoc with ⟨u, hu⟩
    have hu_deg : (u : Polynomial E).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [← hu, Polynomial.natDegree_mul hP_map_irr.ne_zero u.ne_zero, hu_deg, add_zero]
  exact ⟨P, hP_irr, hdeg_eq, hassoc⟩

/-- **Bounded-bidegree polynomial relation on `(ℙ¹)²` (`main.tex`, lines 3641–3643)**:
Over an algebraically closed field `K`, any two elements `u₁, u₂` in a field extension `L / K`
(with `L / K(u₁)` and `L / K(u₂)` finite when `u₁, u₂` are nonconstant) with `funcDegree K u₁ ≤ M₁`
and `funcDegree K u₂ ≤ M₂` (`1 ≤ M₁`, `1 ≤ M₂`) satisfy a nonzero bivariate polynomial relation
`P(u₁, u₂) = 0` where `P ∈ K[X₁][X₂]` has `X₂`-degree `≤ M₁` and every `X₁`-coefficient of
`X₁`-degree `≤ M₂`. -/
theorem exists_bivariate_rel_of_funcDegree_le {K L : Type*} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] {u₁ u₂ : L} {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hd₁ : funcDegree K u₁ ≤ M₁) (hd₂ : funcDegree K u₂ ≤ M₂)
    (hfin₁ : u₁ ∉ Set.range (algebraMap K L) →
      let _ : Algebra (IntermediateField.adjoin K ({u₁} : Set L)) L := adjoinAlg K u₁
      FiniteDimensional (IntermediateField.adjoin K ({u₁} : Set L)) L)
    (hfin₂ : u₂ ∉ Set.range (algebraMap K L) →
      let _ : Algebra (IntermediateField.adjoin K ({u₂} : Set L)) L := adjoinAlg K u₂
      FiniteDimensional (IntermediateField.adjoin K ({u₂} : Set L)) L) :
    ∃ P : Polynomial (Polynomial K), P ≠ 0 ∧ P.natDegree ≤ M₁ ∧
      (∀ q : ℕ, (P.coeff q).natDegree ≤ M₂) ∧
      Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K L) u₁) u₂ P = 0 := by
  classical
  by_cases hu₁ : u₁ ∈ Set.range (algebraMap K L)
  · obtain ⟨c₁, hc₁⟩ := hu₁
    refine ⟨Polynomial.C (Polynomial.X - Polynomial.C c₁), ?_, ?_, ?_, ?_⟩
    · simp only [ne_eq, Polynomial.C_eq_zero, Polynomial.X_sub_C_ne_zero, not_false_eq_true]
    · simp only [Polynomial.natDegree_C, Nat.zero_le]
    · intro q
      rw [Polynomial.coeff_C]
      split_ifs with hq
      · subst hq; rw [Polynomial.natDegree_X_sub_C]; exact hM₂
      · simp only [Polynomial.natDegree_zero, Nat.zero_le]
    · simp only [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, ← hc₁, sub_self]
  by_cases hu₂ : u₂ ∈ Set.range (algebraMap K L)
  · obtain ⟨c₂, hc₂⟩ := hu₂
    refine ⟨Polynomial.X - Polynomial.C (Polynomial.C c₂), ?_, ?_, ?_, ?_⟩
    · exact Polynomial.X_sub_C_ne_zero (Polynomial.C c₂)
    · rw [Polynomial.natDegree_X_sub_C]; exact hM₁
    · intro q
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      by_cases hq1 : q = 1
      · subst hq1; simp
      · by_cases hq0 : q = 0
        · subst hq0; simp
        · simp [hq0, Ne.symm hq1]
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
        Polynomial.coe_eval₂RingHom, hc₂, sub_self]
  have htr₁ : Transcendental K u₁ :=
    DML.FixedCoverGalois.transcendental_of_isAlgClosed_of_not_mem
      (by simpa [IntermediateField.mem_bot] using hu₁)
  have htr₂ : Transcendental K u₂ :=
    DML.FixedCoverGalois.transcendental_of_isAlgClosed_of_not_mem
      (by simpa [IntermediateField.mem_bot] using hu₂)
  let E₁ := IntermediateField.adjoin K ({u₁} : Set L)
  let E₂ := IntermediateField.adjoin K ({u₂} : Set L)
  let ev₁ : Polynomial K →ₐ[K] L := Polynomial.aeval u₁
  have hev₁_inj : Function.Injective ev₁ := aeval_injective_of_transcendental htr₁
  let algP₁ : Polynomial K →+* E₁ :=
    RingHom.codRestrict ev₁.toRingHom E₁.toSubring fun p => by
      change ev₁ p ∈ E₁
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E₁.add_mem h₁ h₂
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact E₁.mul_mem (E₁.algebraMap_mem a)
          (Subalgebra.pow_mem E₁.toSubalgebra (IntermediateField.mem_adjoin_simple_self K u₁) n)
  let : Algebra (Polynomial K) E₁ := algP₁.toAlgebra
  have : IsFractionRing (Polynomial K) E₁ := isFractionRing_poly_adjoin htr₁
  have hfin_e1 : @Module.finrank E₁ L _ _ (@Algebra.toModule E₁ L _ _ (adjoinAlg K u₁)) ≤ M₁ := by
    rw [← funcDegree_eq_finrank hu₁]; exact hd₁
  have : FiniteDimensional E₁ L := hfin₁ hu₁
  have hint₂ : IsIntegral E₁ u₂ := Algebra.IsIntegral.isIntegral u₂
  have hmin₂_irr : Irreducible (minpoly E₁ u₂) := minpoly.irreducible hint₂
  have hmin₂_deg_pos : 0 < (minpoly E₁ u₂).natDegree := minpoly.natDegree_pos hint₂
  have hmin₂_deg : (minpoly E₁ u₂).natDegree ≤ M₁ := by
    have h1 : (minpoly E₁ u₂).natDegree = Module.finrank E₁ (IntermediateField.adjoin E₁ ({u₂} : Set L)) :=
      (IntermediateField.adjoin.finrank hint₂).symm
    let : Algebra (IntermediateField.adjoin E₁ ({u₂} : Set L)) L :=
      (IntermediateField.adjoin E₁ ({u₂} : Set L)).val.toAlgebra
    have : IsScalarTower E₁ (IntermediateField.adjoin E₁ ({u₂} : Set L)) L :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hle : Module.finrank E₁ (IntermediateField.adjoin E₁ ({u₂} : Set L)) ≤ Module.finrank E₁ L :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (IntermediateField.adjoin E₁ ({u₂} : Set L)).val.toLinearMap)
        (IntermediateField.adjoin E₁ ({u₂} : Set L)).val.injective
    exact (h1.le.trans hle).trans hfin_e1
  have : NormalizedGCDMonoid (Polynomial K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Polynomial K)
  obtain ⟨P, hP_irr, hP_deg_eq, hP_assoc⟩ :=
    exists_irreducible_of_fraction (R := Polynomial K) (E := E₁) hmin₂_irr hmin₂_deg_pos
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hP_natDeg₁ : P.natDegree ≤ M₁ := hP_deg_eq.le.trans hmin₂_deg
  have hP_ev : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K L) u₁) u₂ P = 0 := by
    have hmin_ev : Polynomial.aeval u₂ (minpoly E₁ u₂) = 0 := minpoly.aeval E₁ u₂
    rcases hP_assoc with ⟨u, hu⟩
    have hP_eq_mul : P.map (algebraMap (Polynomial K) E₁) = minpoly E₁ u₂ * (↑u⁻¹ : Polynomial E₁) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    have hP_aeval : Polynomial.aeval u₂ (P.map (algebraMap (Polynomial K) E₁)) = 0 := by
      rw [hP_eq_mul, map_mul, hmin_ev, zero_mul]
    have hP_eq_eval : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K L) u₁) u₂ P =
        Polynomial.aeval u₂ (P.map (algebraMap (Polynomial K) E₁)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap E₁ L).comp (algebraMap (Polynomial K) E₁) =
          Polynomial.eval₂RingHom (algebraMap K L) u₁ := by
        apply Polynomial.ringHom_ext'
        · ext c; rfl
        · rfl
      rw [hcomp]
    rw [hP_eq_eval, hP_aeval]
  let Qswap := swapBiv P
  have hQswap_irr : Irreducible Qswap := swapBiv_irreducible hP_irr
  have hQswap_deg_pos : 0 < Qswap.natDegree :=
    swapBiv_natDegree_pos_of_transcendental hP_ne
      (fun q hq h0 => hq (aeval_injective_of_transcendental htr₂ (by simpa [Polynomial.aeval_def] using h0)))
      hP_ev
  have hQswap_prim : Qswap.IsPrimitive :=
    isPrimitive_of_irreducible_natDegree_pos hQswap_irr hQswap_deg_pos
  let ev₂ : Polynomial K →ₐ[K] L := Polynomial.aeval u₂
  have hev₂_inj : Function.Injective ev₂ := aeval_injective_of_transcendental htr₂
  let algP₂ : Polynomial K →+* E₂ :=
    RingHom.codRestrict ev₂.toRingHom E₂.toSubring fun p => by
      change ev₂ p ∈ E₂
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E₂.add_mem h₁ h₂
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact E₂.mul_mem (E₂.algebraMap_mem a)
          (Subalgebra.pow_mem E₂.toSubalgebra (IntermediateField.mem_adjoin_simple_self K u₂) n)
  let : Algebra (Polynomial K) E₂ := algP₂.toAlgebra
  have : IsFractionRing (Polynomial K) E₂ := isFractionRing_poly_adjoin htr₂
  have halg₂_inj : Function.Injective (algebraMap (Polynomial K) E₂) := fun p q hpq =>
    hev₂_inj (congrArg Subtype.val hpq)
  have hQswap_map_irr : Irreducible (Qswap.map (algebraMap (Polynomial K) E₂)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQswap_prim).mp hQswap_irr
  have hQswap_map_ev : Polynomial.aeval u₁ (Qswap.map (algebraMap (Polynomial K) E₂)) = 0 := by
    have h1 : Qswap.eval₂ (Polynomial.eval₂RingHom (algebraMap K L) u₂) u₁ = 0 :=
      (swapBiv_eval₂ P u₁ u₂).trans hP_ev
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap E₂ L).comp (algebraMap (Polynomial K) E₂) =
        Polynomial.eval₂RingHom (algebraMap K L) u₂ := by
      apply Polynomial.ringHom_ext'
      · ext c; rfl
      · rfl
    rw [hcomp]
    exact h1
  have hfin_e2 : @Module.finrank E₂ L _ _ (@Algebra.toModule E₂ L _ _ (adjoinAlg K u₂)) ≤ M₂ := by
    rw [← funcDegree_eq_finrank hu₂]; exact hd₂
  have : FiniteDimensional E₂ L := hfin₂ hu₂
  have hint₁ : IsIntegral E₂ u₁ := Algebra.IsIntegral.isIntegral u₁
  have hmin₁_deg : (minpoly E₂ u₁).natDegree ≤ M₂ := by
    have h1 : (minpoly E₂ u₁).natDegree = Module.finrank E₂ (IntermediateField.adjoin E₂ ({u₁} : Set L)) :=
      (IntermediateField.adjoin.finrank hint₁).symm
    let : Algebra (IntermediateField.adjoin E₂ ({u₁} : Set L)) L :=
      (IntermediateField.adjoin E₂ ({u₁} : Set L)).val.toAlgebra
    have : IsScalarTower E₂ (IntermediateField.adjoin E₂ ({u₁} : Set L)) L :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hle : Module.finrank E₂ (IntermediateField.adjoin E₂ ({u₁} : Set L)) ≤ Module.finrank E₂ L :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (IntermediateField.adjoin E₂ ({u₁} : Set L)).val.toLinearMap)
        (IntermediateField.adjoin E₂ ({u₁} : Set L)).val.injective
    exact (h1.le.trans hle).trans hfin_e2
  have hQswap_assoc : Associated (Qswap.map (algebraMap (Polynomial K) E₂)) (minpoly E₂ u₁) := by
    have hdvd1 : minpoly E₂ u₁ ∣ Qswap.map (algebraMap (Polynomial K) E₂) :=
      minpoly.dvd E₂ u₁ hQswap_map_ev
    rcases hdvd1 with ⟨r, hr⟩
    rcases hQswap_map_irr.isUnit_or_isUnit hr with hu | hu
    · exfalso; exact (minpoly.irreducible hint₁).not_isUnit hu
    · have hu_eq : (↑hu.unit : Polynomial E₂) = r := hu.unit_spec.symm
      have hmul1 : r * (↑hu.unit⁻¹ : Polynomial E₂) = 1 :=
        (congrArg (· * (↑hu.unit⁻¹ : Polynomial E₂)) hu_eq.symm).trans hu.unit.mul_inv
      exact ⟨hu.unit⁻¹, by rw [hr, mul_assoc, hmul1, mul_one]⟩
  have hQswap_deg : Qswap.natDegree ≤ M₂ := by
    rw [← Polynomial.natDegree_map_eq_of_injective halg₂_inj]
    rcases hQswap_assoc with ⟨u, hu⟩
    have hu_deg : (u : Polynomial E₂).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    calc (Qswap.map (algebraMap (Polynomial K) E₂)).natDegree
        = (Qswap.map (algebraMap (Polynomial K) E₂) * ↑u).natDegree := by
            rw [Polynomial.natDegree_mul hQswap_map_irr.ne_zero u.ne_zero, hu_deg, add_zero]
      _ = (minpoly E₂ u₁).natDegree := by rw [hu]
      _ ≤ M₂ := hmin₁_deg
  refine ⟨P, hP_ne, hP_natDeg₁, fun q => ?_, hP_ev⟩
  exact (coeff_natDegree_le_swapBiv_natDegree P q).trans hQswap_deg

end FunctionDegree

/-! ### Section 2: Case 1 (Independence on `Z`) — Determinant expansion & Principal-divisor bound -/

section IndependenceCase

/-- Given a finite field extension `L / K₀` over `K`, a `K₀`-basis `b : Fin n → L`, and finitely
many elements `m : ι → L`, there exist a finitely generated `K`-subalgebra `A ≤ K₀` and
coordinates `c : ι → Fin n → A`, structure constants `μ : Fin n → Fin n → Fin n → A` such that
`m α = ∑ r, (c α r) • b r` and `b r * b s = ∑ t, (μ r s t) • b t`. -/
theorem exists_free_model_of_finite_ext {K K₀ L ι : Type*} [Field K] [Field K₀] [Algebra K K₀]
    [Field L] [Algebra K₀ L] [Algebra K L] [IsScalarTower K K₀ L] [Fintype ι] {n : ℕ}
    (b : Module.Basis (Fin n) K₀ L) (R₀ : Subalgebra K K₀) (hfrac : IsFractionRing R₀ K₀)
    (m : ι → L) :
    ∃ (A : Subalgebra K K₀) (c : ι → Fin n → A) (μ : Fin n → Fin n → Fin n → A),
      (∀ α : ι, m α = ∑ r : Fin n, algebraMap A K₀ (c α r) • b r) ∧
      (∀ r s : Fin n, b r * b s = ∑ t : Fin n, algebraMap A K₀ (μ r s t) • b t) := by
  classical
  have hcoord : ∀ x : K₀, ∃ num den : R₀, den ≠ 0 ∧ x = algebraMap R₀ K₀ num / algebraMap R₀ K₀ den := by
    intro x
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors R₀) x
    have hden_ne : den.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
    have hdenK_ne : algebraMap R₀ K₀ den.1 ≠ 0 := fun h0 =>
      hden_ne (IsFractionRing.injective R₀ K₀ (by simp [h0]))
    refine ⟨num, den.1, hden_ne, eq_div_of_mul_eq hdenK_ne hden⟩
  have hcoordM : ∀ (α : ι) (r : Fin n), ∃ num den : R₀, den ≠ 0 ∧
      b.repr (m α) r = algebraMap R₀ K₀ num / algebraMap R₀ K₀ den :=
    fun α r => hcoord (b.repr (m α) r)
  choose num_m den_m hden_m hm_repr using hcoordM
  have hcoordμ : ∀ (r s t : Fin n), ∃ num den : R₀, den ≠ 0 ∧
      b.repr (b r * b s) t = algebraMap R₀ K₀ num / algebraMap R₀ K₀ den :=
    fun r s t => hcoord (b.repr (b r * b s) t)
  choose num_μ den_μ hden_μ hμ_repr using hcoordμ
  let allDen : Finset R₀ :=
    (Finset.univ.image (fun p : ι × Fin n => den_m p.1 p.2)) ∪
    (Finset.univ.image (fun p : Fin n × Fin n × Fin n => den_μ p.1 p.2.1 p.2.2))
  let q : R₀ := ∏ d ∈ allDen, d
  have hq_ne : q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun d hd => ?_
    rcases Finset.mem_union.mp hd with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨⟨α, r⟩, _, rfl⟩; exact hden_m α r
    · rcases Finset.mem_image.mp h2 with ⟨⟨r, s, t⟩, _, rfl⟩; exact hden_μ r s t
  have hqK_ne : algebraMap R₀ K₀ q ≠ 0 := fun h0 =>
    hq_ne (IsFractionRing.injective R₀ K₀ (by simp [h0]))
  let A : Subalgebra K K₀ :=
    Algebra.adjoin K (insert (algebraMap R₀ K₀ q)⁻¹ (algebraMap R₀ K₀ '' (Set.univ : Set R₀)))
  have hR₀_le : ∀ x : R₀, algebraMap R₀ K₀ x ∈ A := fun x =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨x, trivial, rfl⟩)
  have hqinv : (algebraMap R₀ K₀ q)⁻¹ ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hdiv_mem : ∀ (num den : R₀), den ∈ allDen →
      algebraMap R₀ K₀ num / algebraMap R₀ K₀ den ∈ A := by
    intro num den hden
    have hden_ne : den ≠ 0 := by
      rcases Finset.mem_union.mp hden with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨α, r⟩, _, rfl⟩; exact hden_m α r
      · rcases Finset.mem_image.mp h2 with ⟨⟨r, s, t⟩, _, rfl⟩; exact hden_μ r s t
    have hdenK_ne : algebraMap R₀ K₀ den ≠ 0 := fun h0 =>
      hden_ne (IsFractionRing.injective R₀ K₀ (by simp [h0]))
    have hprod : algebraMap R₀ K₀ q =
        algebraMap R₀ K₀ den * algebraMap R₀ K₀ (∏ d ∈ allDen.erase den, d) := by
      rw [← map_mul]
      congr 1
      exact (Finset.mul_prod_erase allDen id hden).symm
    have hrest_ne : algebraMap R₀ K₀ (∏ d ∈ allDen.erase den, d) ≠ 0 := by
      intro h0
      have hprod0 : (∏ d ∈ allDen.erase den, d) = 0 :=
        IsFractionRing.injective R₀ K₀ (by rw [map_zero]; exact h0)
      exact Finset.prod_ne_zero_iff.mpr (fun d hd => by
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hd) with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨α, r⟩, _, rfl⟩; exact hden_m α r
        · rcases Finset.mem_image.mp h2 with ⟨⟨r, s, t⟩, _, rfl⟩; exact hden_μ r s t) hprod0
    have hinv : (algebraMap R₀ K₀ den)⁻¹ =
        algebraMap R₀ K₀ (∏ d ∈ allDen.erase den, d) * (algebraMap R₀ K₀ q)⁻¹ := by
      rw [hprod, mul_inv]
      field_simp [hdenK_ne, hqK_ne, hrest_ne]
    rw [div_eq_mul_inv, hinv]
    exact A.mul_mem (hR₀_le num) (A.mul_mem (hR₀_le _) hqinv)
  refine ⟨A, fun α r => ⟨algebraMap R₀ K₀ (num_m α r) / algebraMap R₀ K₀ (den_m α r),
      hdiv_mem (num_m α r) (den_m α r)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(α, r), Finset.mem_univ _, rfl⟩))⟩,
    fun r s t => ⟨algebraMap R₀ K₀ (num_μ r s t) / algebraMap R₀ K₀ (den_μ r s t),
      hdiv_mem (num_μ r s t) (den_μ r s t)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, s, t), Finset.mem_univ _, rfl⟩))⟩,
    ?_, ?_⟩
  · intro α
    calc m α = ∑ r : Fin n, b.repr (m α) r • b r := (b.sum_repr (m α)).symm
      _ = ∑ r : Fin n, algebraMap A K₀ _ • b r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hm_repr α r]; rfl
  · intro r s
    calc b r * b s = ∑ t : Fin n, b.repr (b r * b s) t • b t := (b.sum_repr (b r * b s)).symm
      _ = ∑ t : Fin n, algebraMap A K₀ _ • b t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hμ_repr r s t]; rfl

/-- Multiplication-matrix determinant expansion in a fixed finite-dimensional subspace of `K₀`
(`main.tex`, lines 3648–3655):
- If `v = ∑ α, λ α • m α ≠ 0` in `L`, then `det (M_mat λ) ≠ 0` in `K₀`.
- `det (M_mat λ)` lies in the fixed finite-dimensional `K`-subspace spanned by `{hCoeff f | f : Fin n → ι}`.
- If `φ : L →ₐ[K₀] L'` maps `v` to `0`, then `φ (algebraMap K₀ L (det (M_mat λ))) = 0`. -/
theorem mulMatrix_det_properties {K K₀ L L' ι : Type*} [Field K] [Field K₀] [Algebra K K₀]
    [Field L] [Algebra K₀ L] [Algebra K L] [IsScalarTower K K₀ L]
    [Field L'] [Algebra K₀ L'] [Fintype ι]
    {n : ℕ} (b : Module.Basis (Fin n) K₀ L) (m : ι → L)
    (c : ι → Fin n → K₀) (μ : Fin n → Fin n → Fin n → K₀)
    (hm : ∀ α, m α = ∑ r, c α r • b r)
    (hμ : ∀ r s, b r * b s = ∑ t, μ r s t • b t) :
    let M_entry : ι → Fin n → Fin n → K₀ := fun α s t => ∑ r, c α r * μ r s t
    let M_mat : (ι → K) → Matrix (Fin n) (Fin n) K₀ :=
      fun lam => Matrix.of fun s t => ∑ α, algebraMap K K₀ (lam α) * M_entry α s t
    let hCoeff : (Fin n → ι) → K₀ := fun f =>
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ t : Fin n, M_entry (f t) (σ t) t
    (∀ lam : ι → K, (∑ α, algebraMap K L (lam α) * m α ≠ 0) → (M_mat lam).det ≠ 0) ∧
    (∀ lam : ι → K, (M_mat lam).det =
      ∑ f : Fin n → ι, (∏ t : Fin n, algebraMap K K₀ (lam (f t))) * hCoeff f) ∧
    (∀ (lam : ι → K) (φ : L →ₐ[K₀] L'),
      φ (∑ α, algebraMap K L (lam α) * m α) = 0 →
        φ (algebraMap K₀ L (M_mat lam).det) = 0) := by
  classical
  intro M_entry M_mat hCoeff
  have hmul_mat : ∀ (lam : ι → K) (s : Fin n),
      (∑ α, algebraMap K L (lam α) * m α) * b s =
        ∑ t : Fin n, (M_mat lam s t) • b t := by
    intro lam s
    have hstep1 : ∀ α : ι, (algebraMap K L (lam α) * m α) * b s =
        ∑ r : Fin n, ∑ t : Fin n, (algebraMap K K₀ (lam α) * (c α r * μ r s t)) • b t := by
      intro α
      rw [hm α, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.smul_def, ← mul_assoc (algebraMap K L (lam α)),
        mul_assoc (algebraMap K L (lam α) * algebraMap K₀ L (c α r)), hμ r s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc,
        IsScalarTower.algebraMap_apply K K₀ L]
      simp only [map_mul]
      ring
    calc (∑ α, algebraMap K L (lam α) * m α) * b s
        = ∑ α, (algebraMap K L (lam α) * m α) * b s := Finset.sum_mul _ _ _
      _ = ∑ α, ∑ r : Fin n, ∑ t : Fin n, (algebraMap K K₀ (lam α) * (c α r * μ r s t)) • b t :=
          Finset.sum_congr rfl fun α _ => hstep1 α
      _ = ∑ α, ∑ t : Fin n, ∑ r : Fin n, (algebraMap K K₀ (lam α) * (c α r * μ r s t)) • b t :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ t : Fin n, ∑ α : ι, ∑ r : Fin n, (algebraMap K K₀ (lam α) * (c α r * μ r s t)) • b t :=
          Finset.sum_comm
      _ = ∑ t : Fin n, (M_mat lam s t) • b t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [M_mat, M_entry, Matrix.of_apply]
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
  have hprop1 : ∀ lam : ι → K, (∑ α, algebraMap K L (lam α) * m α ≠ 0) → (M_mat lam).det ≠ 0 := by
    intro lam hv
    let v := ∑ α, algebraMap K L (lam α) * m α
    let N : Matrix (Fin n) (Fin n) K₀ := Matrix.of fun u t => b.repr (v⁻¹ * b t) u
    have hNT : N * (M_mat lam).transpose = 1 := by
      ext u w
      rw [Matrix.mul_apply, Matrix.one_apply]
      let M_val : Fin n → Fin n → K₀ := fun s t => ∑ α, algebraMap K K₀ (lam α) * M_entry α s t
      have hM_eq : ∀ s t : Fin n, M_mat lam s t = M_val s t := fun _ _ => rfl
      have hb_w : b w = ∑ t : Fin n, (M_val w t) • (v⁻¹ * b t) := by
        calc b w = v⁻¹ * (v * b w) := (inv_mul_cancel_left₀ hv (b w)).symm
          _ = v⁻¹ * ∑ t : Fin n, (M_val w t) • b t := by rw [hmul_mat lam w]; rfl
          _ = ∑ t : Fin n, (M_val w t) • (v⁻¹ * b t) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => Algebra.mul_smul_comm _ _ _
      have hrepr_smul : ∀ (a : K₀) (x : L) (z : Fin n), b.repr (a • x) z = a * b.repr x z := by
        intro a x z; simp
      have hrepr_sum : ∀ (S : Finset (Fin n)) (g : Fin n → L) (z : Fin n),
          b.repr (∑ t ∈ S, g t) z = ∑ t ∈ S, b.repr (g t) z := by
        intro S g z; simp
      have h1 : b.repr (b w) u = if u = w then 1 else 0 := by
        rw [b.repr_self, Finsupp.single_apply]
        by_cases huw : u = w
        · subst huw; simp
        · simp [huw, Ne.symm huw]
      have h2 : ∑ j : Fin n, b.repr (v⁻¹ * b j) u * M_val w j = b.repr (b w) u := by
        calc ∑ j : Fin n, b.repr (v⁻¹ * b j) u * M_val w j
            = ∑ j : Fin n, M_val w j * b.repr (v⁻¹ * b j) u :=
                Finset.sum_congr rfl fun j _ => mul_comm _ _
          _ = b.repr (∑ j : Fin n, (M_val w j) • (v⁻¹ * b j)) u := by
                rw [hrepr_sum]
                refine Finset.sum_congr rfl fun j _ => (hrepr_smul _ _ _).symm
          _ = b.repr (b w) u := by rw [← hb_w]
      have hsum_eq : ∑ j : Fin n, b.repr (v⁻¹ * b j) u * M_mat lam w j = if u = w then 1 else 0 := by
        simp_rw [hM_eq]
        rw [h2, h1]
      simpa [N, Matrix.transpose_apply, Matrix.of_apply] using hsum_eq
    have hdet : N.det * (M_mat lam).det = 1 := by
      rw [← Matrix.det_transpose (M_mat lam), ← Matrix.det_mul, hNT, Matrix.det_one]
    exact right_ne_zero_of_mul (hdet ▸ one_ne_zero)
  have hprop2 : ∀ lam : ι → K, (M_mat lam).det =
      ∑ f : Fin n → ι, (∏ t : Fin n, algebraMap K K₀ (lam (f t))) * hCoeff f := by
    intro lam
    rw [Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin n),
        ∏ t : Fin n, M_mat lam (σ t) t =
          ∑ f : Fin n → ι, (∏ t : Fin n, algebraMap K K₀ (lam (f t))) *
            ∏ t : Fin n, M_entry (f t) (σ t) t := by
      intro σ
      have h1 : ∀ t : Fin n, M_mat lam (σ t) t =
          ∑ α : ι, algebraMap K K₀ (lam α) * M_entry α (σ t) t := fun _ => rfl
      simp_rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [hCoeff]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    ring
  have hprop3 : ∀ (lam : ι → K) (φ : L →ₐ[K₀] L'),
      φ (∑ α, algebraMap K L (lam α) * m α) = 0 →
        φ (algebraMap K₀ L (M_mat lam).det) = 0 := by
    intro lam φ hφ0
    by_cases hn0 : n = 0
    · subst hn0
      exfalso
      have h1 : (1 : L) = 0 := by
        have hsp := b.span_eq
        have : (1 : L) ∈ Submodule.span K₀ (Set.range b) := hsp ▸ Submodule.mem_top
        rw [Submodule.mem_span_range_iff_exists_fun] at this
        obtain ⟨g, hg⟩ := this
        simpa using hg.symm
      exact one_ne_zero h1
    · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hv_exp : ∑ α, algebraMap K L (lam α) * m α =
          ∑ r : Fin n, (∑ α : ι, algebraMap K K₀ (lam α) * c α r) • b r := by
        simp_rw [hm, Finset.mul_sum, Algebra.smul_def, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_mul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_mul, ← IsScalarTower.algebraMap_apply K K₀ L]
      rw [hv_exp, map_sum] at hφ0
      have hφ_inj : Function.Injective φ.toLinearMap := φ.injective
      have hli : LinearIndependent K₀ (fun r : Fin n => φ (b r)) :=
        b.linearIndependent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr hφ_inj)
      have hcoeff0_K₀ : ∀ r : Fin n, (∑ α : ι, algebraMap K K₀ (lam α) * c α r) = 0 := by
        have hsum0 : ∑ r : Fin n, (∑ α : ι, algebraMap K K₀ (lam α) * c α r) • φ (b r) = 0 := by
          convert hφ0 using 2 with r
          rw [map_smul]
        exact fun r => (Fintype.linearIndependent_iff.mp hli) _ hsum0 r
      have hdet_map : φ (algebraMap K₀ L (M_mat lam).det) =
          ((M_mat lam).map (φ.toRingHom.comp (algebraMap K₀ L))).det :=
        RingHom.map_det (φ.toRingHom.comp (algebraMap K₀ L)) (M_mat lam)
      rw [hdet_map]
      refine Matrix.det_eq_zero_of_row_eq_zero i0 fun t => ?_
      simp only [Matrix.map_apply, M_mat, M_entry, Matrix.of_apply, RingHom.comp_apply,
        map_sum, map_mul]
      change ∑ α : ι,
          φ (algebraMap K₀ L (algebraMap K K₀ (lam α))) *
            ∑ r : Fin n, φ (algebraMap K₀ L (c α r)) * φ (algebraMap K₀ L (μ r i0 t)) = 0
      have hsum_eq : ∀ s : Fin n,
          ∑ α : ι,
            φ (algebraMap K₀ L (algebraMap K K₀ (lam α))) *
              ∑ r : Fin n, φ (algebraMap K₀ L (c α r)) * φ (algebraMap K₀ L (μ r s t)) =
          ∑ r : Fin n, (∑ α : ι, φ (algebraMap K₀ L (algebraMap K K₀ (lam α) * c α r))) *
              φ (algebraMap K₀ L (μ r s t)) := by
        intro s
        calc ∑ α : ι,
              φ (algebraMap K₀ L (algebraMap K K₀ (lam α))) *
                ∑ r : Fin n, φ (algebraMap K₀ L (c α r)) * φ (algebraMap K₀ L (μ r s t))
            = ∑ α : ι, ∑ r : Fin n,
                φ (algebraMap K₀ L (algebraMap K K₀ (lam α) * c α r)) *
                  φ (algebraMap K₀ L (μ r s t)) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [map_mul, map_mul, mul_assoc]
          _ = ∑ r : Fin n, ∑ α : ι,
                φ (algebraMap K₀ L (algebraMap K K₀ (lam α) * c α r)) *
                  φ (algebraMap K₀ L (μ r s t)) := Finset.sum_comm
          _ = ∑ r : Fin n, (∑ α : ι, φ (algebraMap K₀ L (algebraMap K K₀ (lam α) * c α r))) *
                φ (algebraMap K₀ L (μ r s t)) := by
                refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
      rw [hsum_eq i0]
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : (∑ α : ι, φ (algebraMap K₀ L (algebraMap K K₀ (lam α) * c α r))) = 0 := by
        rw [← map_sum, ← map_sum, hcoeff0_K₀ r, map_zero, map_zero]
      rw [h0, zero_mul]
  exact ⟨hprop1, hprop2, hprop3⟩

private theorem dvr_associated_pow_irreducible_unique {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {m n : ℕ}
    (h : Associated (ϖ ^ m) (ϖ ^ n)) : m = n := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero] at h
    cases n with
    | zero => rfl
    | succ n' =>
      have hu : IsUnit (ϖ ^ (n' + 1)) := h.symm.isUnit_iff.mpr isUnit_one
      rw [pow_succ'] at hu
      exact (hϖ.not_isUnit (isUnit_of_mul_isUnit_left hu)).elim
  | succ m' ih =>
    cases n with
    | zero =>
      rw [pow_zero] at h
      have hu : IsUnit (ϖ ^ (m' + 1)) := h.isUnit_iff.mpr isUnit_one
      rw [pow_succ'] at hu
      exact (hϖ.not_isUnit (isUnit_of_mul_isUnit_left hu)).elim
    | succ n' =>
      have h1 : ϖ * ϖ ^ m' = ϖ ^ (m' + 1) := (pow_succ' ϖ m').symm
      have h2 : ϖ * ϖ ^ n' = ϖ ^ (n' + 1) := (pow_succ' ϖ n').symm
      have hmul : Associated (ϖ * ϖ ^ m') (ϖ * ϖ ^ n') := h1 ▸ h2 ▸ h
      rcases hmul with ⟨u, hu⟩
      have hassoc : Associated (ϖ ^ m') (ϖ ^ n') :=
        ⟨u, mul_left_cancel₀ hϖ.ne_zero (by rw [← mul_assoc]; exact hu)⟩
      have heq := ih hassoc
      omega

private theorem weight_one_prime {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] {x : X} (hx : Order.height x = 1) :
    weight (1 : X.Line) x = 0 := by
  have h := weight_mul_prime π hx (1 : X.Line) 1
  rw [one_mul] at h
  omega

private theorem weight_congr_prime_iso {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] {x : X} (hx : Order.height x = 1)
    {L₁ L₂ : X.Line} (h : L₁.Isomorphic L₂) : weight L₁ x = weight L₂ x := by
  have hsym : (L₁ * L₂⁻¹).Isomorphic 1 := by
    obtain ⟨u, hu⟩ := h
    refine ⟨u, ?_⟩
    rw [← mul_assoc, hu, mul_inv_cancel]
  have hcongr := weight_congr_prime π hx hsym
  have hinv := weight_zpow_prime π hx L₂ (-1)
  rw [zpow_neg_one] at hinv
  rw [weight_mul_prime π hx, weight_one_prime π hx] at hcongr
  omega

set_option maxHeartbeats 800000 in
/-- Strengthened `effective_prime_presentation` also recording that `P.a x` equals the exact
DVR valuation `ord_x(s)` for every `x ∈ P.F`. -/
private theorem effective_prime_presentation_exponent {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {L : X.Line} {s : X.Raw} (hs : L.Reg s) (hn : s ≠ 0) :
    ∃ P : PrimePresentation L, ∀ x : X, Order.height x = 1 →
      (x ∈ P.F ↔ ¬ IsUnit (s x)) ∧ (x ∈ P.F → 0 < P.a x) ∧
      (x ∈ P.F → Associated (s x) ((primeEquation x x) ^ (Int.toNat (P.a x)))) := by
  classical
  have h2 : SmoothN π 2 := rank_two π dim
  have ha : X.atGen s ≠ 0 := (gen_unit_of_ne hs hn).ne_zero
  have hfin := finite_frame π dim L ha
  let T := hfin.toFinset
  have hT (x : X) : x ∈ T ↔ Order.height x = 1 ∧ ¬ IsUnit (s x) := by
    rw [Set.Finite.mem_toFinset]
    change (Order.height x = 1 ∧ ¬ LocalUnit x (L.coeff x * X.atGen s)) ↔ _
    rw [← (hs x).toFn]
    constructor
    · rintro ⟨hh, hu⟩
      exact ⟨hh, fun he => hu (LocalUnit.of_unit he)⟩
    · rintro ⟨hh, hu⟩
      refine ⟨hh, ?_⟩
      rintro ⟨u, hu'⟩
      exact hu (X.toFn_injective x hu' ▸ u.isUnit)
  have hparam (x : X) (hx : x ∈ T) :
      ∃ n : ℕ, 0 < n ∧ Associated (s x) ((primeEquation x x) ^ n) := by
    have hx' := (hT x).mp hx
    have := dvr_prime h2 x hx'.1
    obtain ⟨n, hn'⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      ((reg_ne_zero_iff hs x).mp hn) (prime_parameter π dim hx'.1)
    have hp : 0 < n := by
      by_contra! hz
      rw [show n = 0 by omega, pow_zero] at hn'
      exact hx'.2 (hn'.isUnit_iff.mpr isUnit_one)
    exact ⟨n, hp, hn'⟩
  choose n hpos hpow using hparam
  let m (x : X) := if hx : x ∈ T then n x hx else 0
  let M := ∏ x ∈ T, (primeLine x) ^ (m x)
  let a := X.atGen s / ∏ x ∈ T, (X.atGen (primeEquation x)) ^ (m x)
  have ha0 : a ≠ 0 := div_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun x hx =>
    pow_ne_zero _ (prime_equation_ne h2 ((hT x).mp hx).1 _))
  have hcoeff (F : Finset X) (z : X) :
      (∏ x ∈ F, (primeLine x) ^ (m x)).coeff z = ∏ x ∈ F, ((primeLine x).coeff z) ^ (m x) := by
    induction F using Finset.induction_on with
    | empty => simp [coeff_one]
    | @insert x F hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, coeff_mul, coeff_pow, ih]
  have hratio (z : X) : ((L / M).coeff z) * a =
      X.toFn z (s z) / ∏ x ∈ T, (X.toFn z (primeEquation x z)) ^ (m x) := by
    dsimp [M, a]
    rw [coeff_div, hcoeff, div_mul_div_comm, ← Finset.prod_mul_distrib, ← (hs z).toFn]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    rw [← mul_pow, ← ((prime_curve_cut π dim x ((hT x).mp hx).1).reg z).toFn]
  have hu_prod (F : Finset X) (z : X) (hz : Order.height z = 1) (hF : F ⊆ T) (hne : z ∉ F) :
      LocalUnit z (∏ x ∈ F, (X.toFn z (primeEquation x z)) ^ (m x)) := by
    induction F using Finset.induction_on with
    | empty => exact .one z
    | @insert x F hx ih =>
      rw [Finset.prod_insert hx]
      have hxt := hF (Finset.mem_insert_self ..)
      have hnz : x ≠ z := fun e => hne (e ▸ Finset.mem_insert_self ..)
      have hu := (prime_equation_unit h2 ((hT x).mp hxt).1 z).mpr
        (fun he => hnz (prime_eq_of_mem ((hT x).mp hxt).1 hz he).symm)
      have hh := (LocalUnit.of_unit hu).zpow (m x : ℤ)
      rw [zpow_natCast] at hh
      exact hh.mul (ih (fun i hi => hF (Finset.mem_insert_of_mem hi))
        (fun e => hne (Finset.mem_insert_of_mem e)))
  have hiso : M.Isomorphic L := by
    apply frame_iso π dim ha0
    intro z hz
    rw [hratio]
    by_cases he : z ∈ T
    · rw [← Finset.insert_erase he, Finset.prod_insert (by simp : z ∉ T.erase z), ← div_div]
      have hm : Associated (s z) ((primeEquation z z) ^ (m z)) := by simpa [m, he] using hpow z he
      obtain ⟨u, hu⟩ := hm.symm
      have hh : X.toFn z (s z) / (X.toFn z (primeEquation z z)) ^ (m z) = X.toFn z (u : X.Os z) := by
        apply (div_eq_iff (pow_ne_zero _ ((map_ne_zero_iff _ (X.toFn_injective z)).mpr
          (prime_equation_ne h2 hz z)))).mpr
        rw [← map_pow, ← map_mul, mul_comm]
        exact congrArg (X.toFn z) hu.symm
      rw [hh, div_eq_mul_inv]
      exact (LocalUnit.of_unit u.isUnit).mul
        (hu_prod (T.erase z) z hz (Finset.erase_subset ..) (by simp)).inv
    · rw [div_eq_mul_inv]
      exact (LocalUnit.of_unit (of_not_not fun hu => he ((hT z).mpr ⟨hz, hu⟩))).mul
        (hu_prod T z hz Subset.rfl he).inv
  refine ⟨⟨T, fun x => (m x : ℤ), fun x hx => ((hT x).mp hx).1, ?_⟩, ?_⟩
  · simpa only [zpow_natCast] using hiso
  · intro x hx
    exact ⟨⟨fun ht => ((hT x).mp ht).2, fun hnu => (hT x).mpr ⟨hx, hnu⟩⟩,
      fun ht => by
        change (0 : ℤ) < (m x : ℤ)
        exact_mod_cast (show 0 < m x by simpa [m, ht] using hpos x ht),
      fun ht => by
        change Associated (s x) ((primeEquation x x) ^ m x)
        have hmx : m x = n x ht := by simp [m, ht]
        rw [hmx]
        exact hpow x ht⟩

/-- **Sheet vanishing on a finite free cover (`main.tex`, lines 3649–3654)**:
Let `R` be a commutative ring, `S` a free `R`-algebra with basis `b : Module.Basis (Fin n) R S`,
`m : ι → S` a finite family with `m α = ∑ r, c α r • b r` and `b r * b s = ∑ t, μ r s t • b t`.
If `φ : S →+* κ` is a ring homomorphism to a field `κ` and `v = ∑ α, φ_R (lam α) • m α` satisfies
`φ v = 0` at a sheet, then the multiplication-matrix determinant `det (M_mat lam)` satisfies
`φ (algebraMap R S (M_mat lam).det) = 0`. -/
theorem free_cover_det_vanishes_at_point {R κ ι : Type*} [CommRing R] [Field κ]
    [Algebra R κ] [Fintype ι]
    {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (b : Module.Basis (Fin n) R S) (m : ι → S)
    (c : ι → Fin n → R) (μ : Fin n → Fin n → Fin n → R)
    (hm : ∀ α, m α = ∑ r, c α r • b r)
    (hμ : ∀ r s, b r * b s = ∑ t, μ r s t • b t)
    (φ : S →+* κ) (hφR : ∀ r : R, φ (algebraMap R S r) = algebraMap R κ r)
    (lam : ι → R)
    (hv0 : φ (∑ α : ι, lam α • m α) = 0) :
    let M_mat : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun s t => ∑ α : ι, lam α * ∑ r : Fin n, c α r * μ r s t
    algebraMap R κ M_mat.det = 0 := by
  classical
  intro M_mat
  have hmul_mat : ∀ s : Fin n,
      (∑ α : ι, lam α • m α) * b s = ∑ t : Fin n, (M_mat s t) • b t := by
    intro s
    have hstep1 : ∀ α : ι, (lam α • m α) * b s =
        ∑ r : Fin n, ∑ t : Fin n, (lam α * (c α r * μ r s t)) • b t := by
      intro α
      rw [hm α, Finset.smul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrearr : (algebraMap R S) (lam α) * ((algebraMap R S) (c α r) * b r) * b s =
          ((algebraMap R S) (lam α) * (algebraMap R S) (c α r)) * (b r * b s) := by ring
      rw [Algebra.smul_def, Algebra.smul_def, hrearr, hμ r s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Algebra.smul_def (μ r s t), Algebra.smul_def (lam α * (c α r * μ r s t))]
      have h2 : (algebraMap R S) (lam α) * (algebraMap R S) (c α r) *
            ((algebraMap R S) (μ r s t) * b t) =
          (algebraMap R S) (lam α * (c α r * μ r s t)) * b t := by
        rw [map_mul (algebraMap R S) (lam α), map_mul (algebraMap R S) (c α r)]
        ring
      exact h2
    calc (∑ α : ι, lam α • m α) * b s
        = ∑ α : ι, (lam α • m α) * b s := Finset.sum_mul _ _ _
      _ = ∑ α : ι, ∑ r : Fin n, ∑ t : Fin n, (lam α * (c α r * μ r s t)) • b t :=
          Finset.sum_congr rfl fun α _ => hstep1 α
      _ = ∑ α : ι, ∑ t : Fin n, ∑ r : Fin n, (lam α * (c α r * μ r s t)) • b t :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ t : Fin n, ∑ α : ι, ∑ r : Fin n, (lam α * (c α r * μ r s t)) • b t :=
          Finset.sum_comm
      _ = ∑ t : Fin n, (M_mat s t) • b t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [M_mat, Matrix.of_apply]
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
  let φ_lin : S →ₗ[R] κ :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun r x => by simp [Algebra.smul_def, hφR r] }
  let Mκ : Matrix (Fin n) (Fin n) κ := M_mat.map (algebraMap R κ)
  have hrow0 : ∀ s : Fin n, ∑ t : Fin n, Mκ s t * φ (b t) = 0 := by
    intro s
    have h1 := congrArg φ (hmul_mat s)
    rw [map_mul, hv0, zero_mul, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.smul_def, map_mul, hφR (M_mat s t)]
    rfl
  have hdet0 : algebraMap R κ M_mat.det = 0 := by
    by_contra hne
    have hMκ_det : Mκ.det ≠ 0 := by
      change ((algebraMap R κ).mapMatrix M_mat).det ≠ 0
      rw [← RingHom.map_det]
      exact hne
    have hmul_vec : Mκ.mulVec (fun t => φ (b t)) = 0 := by
      ext s
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      exact hrow0 s
    have hinv_mul : Mκ⁻¹ * Mκ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMκ_det)
    have hvec0 : (fun t => φ (b t)) = 0 := by
      calc (fun t => φ (b t)) = (1 : Matrix (Fin n) (Fin n) κ).mulVec (fun t => φ (b t)) :=
            (Matrix.one_mulVec _).symm
        _ = (Mκ⁻¹ * Mκ).mulVec (fun t => φ (b t)) := by rw [hinv_mul]
        _ = Mκ⁻¹.mulVec (Mκ.mulVec (fun t => φ (b t))) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul_vec, Matrix.mulVec_zero]
    have hφb0 : ∀ t : Fin n, φ (b t) = 0 := fun t => congrFun hvec0 t
    have hφ_all : ∀ x : S, φ x = 0 := by
      intro x
      rw [← b.sum_repr x, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      have h1 : φ ((b.repr x t) • b t) = (b.repr x t) • φ (b t) := φ_lin.map_smul _ _
      rw [h1, Algebra.smul_def, hφb0 t, mul_zero]
    have h10 : φ (1 : S) = 0 := hφ_all 1
    rw [map_one] at h10
    exact one_ne_zero h10
  exact hdet0

set_option maxHeartbeats 800000 in
/-- **Case 1 principal-divisor Bézout weight bound (`main.tex`, lines 3653–3656)**:
If `s₀ ≠ 0` and `F ≠ 0` are regular sections of `(H ^ m) ^ d` (`H` ample on the smooth projective
surface `X`), `s₀` is a unit at `c.x j`, and `F` is not a unit at `c.x j`, then
`weight H (c.x j) ≤ (m : ℤ) * (d : ℤ) * intersection π dim H H` (which together with
`weight H (c.x j) ≤ c.deg H j` contradicts `c.deg H j → ∞`). -/
theorem fixed_subspace_principal_weight_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsAmple) {m d : ℕ}
    {s₀ F : X.Raw} (hs₀_reg : LineBundle.Reg ((H ^ m) ^ d) s₀) (hs₀_ne : s₀ ≠ 0)
    (hF_reg : LineBundle.Reg ((H ^ m) ^ d) F) (hF_ne : F ≠ 0)
    (f : X ⟶ X) (c : NormalizedChain π f) {j : ℕ}
    (hs₀_unit : IsUnit (s₀ (c.x j)))
    (hF_not_unit : ¬ IsUnit (F (c.x j))) :
    weight H (c.x j) ≤ (m : ℤ) * (d : ℤ) * intersection π dim H H := by
  classical
  have h2 : SmoothN π 2 := rank_two π dim
  obtain ⟨P₀, hP₀⟩ := effective_prime_presentation_exponent π dim hs₀_reg hs₀_ne
  obtain ⟨P₁, hP₁⟩ := effective_prime_presentation_exponent π dim hF_reg hF_ne
  have hx0 : c.x j ∉ P₀.F := fun h => (hP₀ (c.x j) (c.prime j)).1.mp h hs₀_unit
  have hx1 : c.x j ∈ P₁.F := (hP₁ (c.x j) (c.prime j)).1.mpr hF_not_unit
  -- Step 1: `Lpos * Lneg⁻¹ ≅ 1`.
  let S : Finset X := P₁.F ∪ P₀.F
  let a : X → ℤ := fun x => (if x ∈ P₁.F then P₁.a x else 0) - (if x ∈ P₀.F then P₀.a x else 0)
  have hL_iso : LineBundle.Isomorphic (∏ x ∈ P₁.F, primeLine x ^ P₁.a x)
      (∏ x ∈ P₀.F, primeLine x ^ P₀.a x) :=
    P₁.iso.trans P₀.iso.symm
  have hS_prod : LineBundle.Isomorphic (∏ x ∈ S, primeLine x ^ a x) 1 := by
    have hprod_eq : ∀ (Q : Finset X) (g : X → ℤ),
        Q ⊆ S → (∀ x ∈ S, x ∉ Q → g x = 0) →
          ∏ x ∈ S, primeLine x ^ g x = ∏ x ∈ Q, primeLine x ^ g x := by
      intro Q g hQS hzero
      symm
      refine Finset.prod_subset hQS fun x hxS hxQ => ?_
      rw [hzero x hxS hxQ, zpow_zero]
    have hP1_eq : (∏ x ∈ S, primeLine x ^ (if x ∈ P₁.F then P₁.a x else 0)) =
        ∏ x ∈ P₁.F, primeLine x ^ P₁.a x := by
      rw [hprod_eq P₁.F (fun x => if x ∈ P₁.F then P₁.a x else 0) Finset.subset_union_left
        (fun x _ hx => ite_eq_right_iff.mpr fun h => (hx h).elim)]
      exact Finset.prod_congr rfl fun x hx => by simp [hx]
    have hP0_eq : (∏ x ∈ S, primeLine x ^ (if x ∈ P₀.F then P₀.a x else 0)) =
        ∏ x ∈ P₀.F, primeLine x ^ P₀.a x := by
      rw [hprod_eq P₀.F (fun x => if x ∈ P₀.F then P₀.a x else 0) Finset.subset_union_right
        (fun x _ hx => ite_eq_right_iff.mpr fun h => (hx h).elim)]
      exact Finset.prod_congr rfl fun x hx => by simp [hx]
    have h1 : (∏ x ∈ S, primeLine x ^ a x) =
        (∏ x ∈ P₁.F, primeLine x ^ P₁.a x) * (∏ x ∈ P₀.F, primeLine x ^ P₀.a x)⁻¹ := by
      have hsub : (∏ x ∈ S, primeLine x ^ a x) =
          ∏ x ∈ S, (primeLine x ^ (if x ∈ P₁.F then P₁.a x else 0)) *
            (primeLine x ^ (if x ∈ P₀.F then P₀.a x else 0))⁻¹ := by
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [← zpow_sub]
      rw [hsub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hP1_eq, hP0_eq]
    rw [h1]
    obtain ⟨u, hu⟩ := hL_iso
    refine ⟨u, ?_⟩
    rw [← mul_assoc, hu, mul_inv_cancel]
  let Spos : Finset X := {x ∈ S | 0 < a x}
  let Sneg : Finset X := {x ∈ S | a x < 0}
  let S0 : Finset X := {x ∈ S | ¬ 0 < a x ∧ ¬ a x < 0}
  let Lpos : X.Line := ∏ x ∈ Spos, primeLine x ^ a x
  let Lneg : X.Line := ∏ x ∈ Sneg, primeLine x ^ (-a x)
  have hS_split : Lpos * Lneg⁻¹ = ∏ x ∈ S, primeLine x ^ a x := by
    have hneg_inv : Lneg⁻¹ = ∏ x ∈ Sneg, primeLine x ^ a x := by
      have hcomm : (∏ x ∈ Sneg, primeLine x ^ (-a x)) * (∏ x ∈ Sneg, primeLine x ^ a x) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun x _ => ?_
        rw [← zpow_add, neg_add_cancel, zpow_zero]
      exact (eq_inv_of_mul_eq_one_right hcomm).symm
    have hzero_prod : (∏ x ∈ S0, primeLine x ^ a x) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      have h0 : a x = 0 := le_antisymm (not_lt.mp hx'.1) (not_lt.mp hx'.2)
      rw [h0, zpow_zero]
    have hpart1 : Lpos * Lneg⁻¹ = (∏ x ∈ Spos, primeLine x ^ a x) * (∏ x ∈ Sneg, primeLine x ^ a x) := by
      rw [hneg_inv]
    rw [hpart1]
    have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    rw [← Finset.prod_union hdisj]
    have hdisj0 : Disjoint (Spos ∪ Sneg) S0 := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1a).2
      · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1b).2
    have hun : (Spos ∪ Sneg) ∪ S0 = S := by
      ext x
      simp only [Spos, Sneg, S0, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        by_cases h1 : 0 < a x
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : a x < 0
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
          · exact Or.inr ⟨hx, h1, h2⟩
    rw [← hun, Finset.prod_union hdisj0, hzero_prod, mul_one]
  -- Step 2: `c.x j ∈ Spos` (i.e. `0 < a (c.x j)`).
  have hx_mem_Spos : c.x j ∈ Spos := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx1, ?_⟩
    simp only [a, hx1, hx0, ite_true, ite_false, sub_zero]
    exact (hP₁ (c.x j) (c.prime j)).2.1 hx1
  -- Step 3: Intersect `Lpos * Lneg⁻¹ ≅ 1` with `H`.
  have hint_zero : intersection π dim (Lpos * Lneg⁻¹) H = 0 := by
    rw [hS_split, intersection_comm, intersection_numeric π dim (∏ x ∈ S, primeLine x ^ a x) 1 H
      fun x hx => weight_congr_prime_iso π hx hS_prod]
    rw [intersection_eq_of_presentation π dim (primePresentation π dim H) 1]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [weight_one_prime π ((primePresentation π dim H).prime x hx), mul_zero]
  have hint_eq : intersection π dim Lpos H = intersection π dim Lneg H := by
    have hmul := intersection_mul π dim H Lpos Lneg⁻¹
    have hinv : intersection π dim H Lneg⁻¹ = -intersection π dim H Lneg := by
      have hz := intersection_zpow π dim H Lneg (-1)
      simpa [zpow_neg_one] using hz
    rw [intersection_comm π dim H (Lpos * Lneg⁻¹), hint_zero, hinv,
      intersection_comm π dim H Lpos, intersection_comm π dim H Lneg] at hmul
    omega
  let Ppos : PrimePresentation Lpos :=
    ⟨Spos, a, fun x hx =>
      (Finset.mem_union.mp (Finset.mem_filter.mp hx).1).elim (fun h1 => P₁.prime x h1) (fun h0 => P₀.prime x h0),
      LineBundle.Isomorphic.refl Lpos⟩
  let Pneg : PrimePresentation Lneg :=
    ⟨Sneg, fun x => -a x, fun x hx =>
      (Finset.mem_union.mp (Finset.mem_filter.mp hx).1).elim (fun h1 => P₁.prime x h1) (fun h0 => P₀.prime x h0),
      LineBundle.Isomorphic.refl Lneg⟩
  have hLpos_ge : weight H (c.x j) ≤ intersection π dim Lpos H := by
    rw [intersection_eq_of_presentation π dim Ppos H]
    have hmem : c.x j ∈ Ppos.F := hx_mem_Spos
    have hall : ∀ x ∈ Ppos.F, 0 ≤ a x * weight H x := fun x hx =>
      mul_nonneg (Finset.mem_filter.mp hx).2.le (weight_pos x π (Ppos.prime x hx) hH).le
    have hsingle := Finset.single_le_sum (f := fun x => a x * weight H x) hall hmem
    have ha_ge1 : 1 ≤ a (c.x j) := (Finset.mem_filter.mp hx_mem_Spos).2
    have hw_pos : 0 < weight H (c.x j) := weight_pos (c.x j) π (c.prime j) hH
    have h1 : weight H (c.x j) ≤ a (c.x j) * weight H (c.x j) := by nlinarith
    exact h1.trans hsingle
  have hLneg_le : intersection π dim Lneg H ≤ (m : ℤ) * (d : ℤ) * intersection π dim H H := by
    rw [intersection_eq_of_presentation π dim Pneg H]
    have hSneg_sub_P0 : Sneg ⊆ P₀.F := by
      intro x hx
      have hlt : a x < 0 := (Finset.mem_filter.mp hx).2
      by_contra hx0
      have hp1z : (0 : ℤ) ≤ (if x ∈ P₁.F then P₁.a x else 0) := by
        split_ifs with h1
        · exact ((hP₁ x (P₁.prime x h1)).2.1 h1).le
        · exact le_rfl
      have ha_nonneg : 0 ≤ a x := by
        simp only [a, hx0, ite_false, sub_zero]
        exact hp1z
      linarith
    have hterm : ∀ x ∈ Sneg, (-a x) * weight H x ≤ P₀.a x * weight H x := by
      intro x hx
      have hx0 : x ∈ P₀.F := hSneg_sub_P0 hx
      have hle : -a x ≤ P₀.a x := by
        by_cases hx1 : x ∈ P₁.F
        · have hp1 : 0 ≤ P₁.a x := ((hP₁ x (P₁.prime x hx1)).2.1 hx1).le
          simp only [a, hx1, hx0, ite_true]
          omega
        · simp only [a, hx1, hx0, ite_false, ite_true]
          omega
      exact mul_le_mul_of_nonneg_right hle (weight_pos x π (P₀.prime x hx0) hH).le
    have hsum1 : ∑ x ∈ Sneg, (-a x) * weight H x ≤ ∑ x ∈ Sneg, P₀.a x * weight H x :=
      Finset.sum_le_sum hterm
    have hsum2 : ∑ x ∈ Sneg, P₀.a x * weight H x ≤ ∑ x ∈ P₀.F, P₀.a x * weight H x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hSneg_sub_P0 fun x hx _ =>
        mul_nonneg ((hP₀ x (P₀.prime x hx)).2.1 hx).le (weight_pos x π (P₀.prime x hx) hH).le
    have hsum3 : ∑ x ∈ P₀.F, P₀.a x * weight H x = (m : ℤ) * (d : ℤ) * intersection π dim H H := by
      have hP0_iso := P₀.iso
      have hH_eq : intersection π dim H ((H ^ m) ^ d) = (m : ℤ) * (d : ℤ) * intersection π dim H H := by
        rw [← pow_mul, ← zpow_natCast H (m * d), intersection_zpow]
        push_cast
        ring
      rw [← intersection_eq_of_presentation π dim P₀ H, intersection_comm]
      exact hH_eq
    exact hsum1.trans (hsum2.trans hsum3.le)
  exact hLpos_ge.trans (hint_eq.le.trans hLneg_le)

/-- A `NormalizedChain` with `weight H (c.x j) → ∞` also has `c.deg H j → ∞` (by `CurveModel.degree_ge`). -/
theorem deg_tendsto_of_weight_tendsto {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    {H : X.Line} (hH : H.IsAmple) (f : X ⟶ X) (c : NormalizedChain π f)
    (hW : Tendsto (fun j : ℕ => (weight H (c.x j) : ℝ)) atTop atTop) :
    Tendsto (fun j : ℕ => (c.deg H j : ℝ)) atTop atTop := by
  rw [tendsto_atTop] at hW ⊢
  intro b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hW b)
  exact eventually_atTop.mpr ⟨N, fun j hj => le_trans (hN j hj) (by
    have h1 : weight H (c.x j) ≤ c.deg H j := (c.curves j).degree_ge (c.prime j) hH
    exact_mod_cast h1)⟩

/-- **Case 1 contradiction with `eq:growing` (`main.tex`, lines 3647–3656)**:
Given fixed regular sections `s₀ ≠ 0` and `h : Fin N → X.Raw` of `(H ^ m) ^ d`, if for every
`n : ℕ` there exists `j ≥ n`, a point `p ∈ closure {c.x j}`, and `coeffs : Fin N → K` such that
`F_fn := (∑ r, π.spFn (coeffs r) * X.atGen (h r)) / X.atGen s₀ ≠ 0` and `F_fn` vanishes at `p`
(i.e., `F_fn` is a non-unit at `p`, equivalently `F_raw` vanishes at a closed point `p` of `C_{c.x j}`
when `s₀` is a unit at `p`), then `weight H (c.x j)` cannot tend to `+∞`. -/
theorem independence_contradicts_growing_sheet {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsAmple) {m d : ℕ}
    {s₀ : X.Raw} (hs₀_reg : LineBundle.Reg ((H ^ m) ^ d) s₀) (hs₀_ne : s₀ ≠ 0)
    {N : ℕ} (h : Fin N → X.Raw) (hreg : ∀ i, LineBundle.Reg ((H ^ m) ^ d) (h i))
    (f : X ⟶ X) (c : NormalizedChain π f)
    (hW : Tendsto (fun j : ℕ => (weight H (c.x j) : ℝ)) atTop atTop)
    (hvanish : ∀ n : ℕ, ∃ j ≥ n, ∃ coeffs : Fin N → K,
      (∑ r : Fin N, π.spFn (coeffs r) * X.atGen (h r) ≠ 0) ∧
      ∀ p ∈ closure ({c.x j} : Set X), IsUnit (s₀ p) →
        ¬ IsUnit ((∑ r : Fin N, π.spCoord (coeffs r) * h r) p)) :
    False := by
  classical
  have hs₀_gen : X.atGen s₀ ≠ 0 := (gen_unit_of_ne hs₀_reg hs₀_ne).ne_zero
  rw [tendsto_atTop] at hW
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hW (((m : ℝ) * (d : ℝ) * (intersection π dim H H : ℝ)) + 1))
  obtain ⟨j, hj_ge, coeffs, hsum_ne, hnot_unit⟩ := hvanish N₀
  let F_raw : X.Raw := ∑ r : Fin N, π.spCoord (coeffs r) * h r
  have hF_reg : LineBundle.Reg ((H ^ m) ^ d) F_raw :=
    fun x => LineBundle.regAt_sum fun r _ =>
      (hreg r x).left_mul (π.regAt_spCoord (coeffs r) x).to𝒪
  have hF_atGen : X.atGen F_raw = ∑ r : Fin N, π.spFn (coeffs r) * X.atGen (h r) := by
    simp only [F_raw, map_sum, map_mul, Scheme.Hom.spFn_apply]
  have hF_ne_gen : X.atGen F_raw ≠ 0 := hF_atGen ▸ hsum_ne
  have hF_ne : F_raw ≠ 0 := fun h0 => hF_ne_gen (by rw [h0, map_zero])
  have hw_bound : weight H (c.x j) ≤ (m : ℤ) * (d : ℤ) * intersection π dim H H := by
    by_cases hs₀_unit : IsUnit (s₀ (c.x j))
    · have hF_not_unit : ¬ IsUnit (F_raw (c.x j)) :=
        hnot_unit (c.x j) (subset_closure (Set.mem_singleton (c.x j))) hs₀_unit
      exact fixed_subspace_principal_weight_bound π dim hH hs₀_reg hs₀_ne hF_reg hF_ne f c hs₀_unit hF_not_unit
    · obtain ⟨P₀, hP₀⟩ := effective_prime_presentation_exponent π dim hs₀_reg hs₀_ne
      have hx0 : c.x j ∈ P₀.F := (hP₀ (c.x j) (c.prime j)).1.mpr hs₀_unit
      have hP0_pos : 0 < P₀.a (c.x j) := (hP₀ (c.x j) (c.prime j)).2.1 hx0
      have hsingle : weight H (c.x j) ≤ P₀.a (c.x j) * weight H (c.x j) := by
        have hw_pos : 0 < weight H (c.x j) := weight_pos (c.x j) π (c.prime j) hH
        nlinarith
      have hsum_le : P₀.a (c.x j) * weight H (c.x j) ≤ (m : ℤ) * (d : ℤ) * intersection π dim H H := by
        have h1 := Finset.single_le_sum (f := fun x => P₀.a x * weight H x)
          (fun x hx => mul_nonneg ((hP₀ x (P₀.prime x hx)).2.1 hx).le
            (weight_pos x π (P₀.prime x hx) hH).le) hx0
        have hP0_iso := P₀.iso
        have h2 : ∑ x ∈ P₀.F, P₀.a x * weight H x = (m : ℤ) * (d : ℤ) * intersection π dim H H := by
          have hH_eq : intersection π dim H ((H ^ m) ^ d) = (m : ℤ) * (d : ℤ) * intersection π dim H H := by
            rw [← pow_mul, ← zpow_natCast H (m * d), intersection_zpow]
            push_cast
            ring
          rw [← intersection_eq_of_presentation π dim P₀ H, intersection_comm]
          exact hH_eq
        exact h1.trans h2.le
      exact hsingle.trans hsum_le
  have hw_le : (weight H (c.x j) : ℝ) ≤ ((m : ℝ) * (d : ℝ) * (intersection π dim H H : ℝ)) := by
    exact_mod_cast hw_bound
  have hw_gt := hN₀ j hj_ge
  linarith

/-- **Case 1 contradiction with `eq:growing`, subspace form (`main.tex`, lines 3647–3656)**:
Given a fixed finite-dimensional `K`-subspace `V` of `X.Fn` spanned by `hCoeff : Fin N → X.Fn`
whose elements are ratios of regular sections of `(H ^ m) ^ d`, if for every `n : ℕ` there
exists `j ≥ n` and a nonzero element `F ∈ V` that is a non-unit at `c.x j`, then `False`
(contradicting `weight H (c.x j) → ∞`). -/
theorem independence_contradicts_growing {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsAmple)
    (f : X ⟶ X) (c : NormalizedChain π f)
    (hW : Tendsto (fun j : ℕ => (weight H (c.x j) : ℝ)) atTop atTop)
    {N : ℕ} (hCoeff : Fin N → X.Fn)
    {m d : ℕ} {s₀ : X.Raw} (hs₀_reg : LineBundle.Reg ((H ^ m) ^ d) s₀) (hs₀_ne : s₀ ≠ 0)
    (h : Fin N → X.Raw) (hreg : ∀ i, LineBundle.Reg ((H ^ m) ^ d) (h i))
    (hdiv : ∀ i, X.atGen (h i) / X.atGen s₀ = hCoeff i)
    (hvanish : ∀ n : ℕ, ∃ j ≥ n, ∃ lam : Fin N → K,
      (∑ r : Fin N, π.spFn (lam r) * hCoeff r ≠ 0) ∧
      ¬ IsUnit ((∑ r : Fin N, π.spCoord (lam r) * h r) (c.x j))) :
    False := by
  classical
  rw [tendsto_atTop] at hW
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hW (((m : ℝ) * (d : ℝ) * (intersection π dim H H : ℝ)) + 1))
  obtain ⟨j, hj_ge, lam, hsum_ne, hF_not_unit⟩ := hvanish N₀
  let F_raw : X.Raw := ∑ r : Fin N, π.spCoord (lam r) * h r
  have hF_reg : LineBundle.Reg ((H ^ m) ^ d) F_raw :=
    fun x => LineBundle.regAt_sum fun r _ =>
      (hreg r x).left_mul (π.regAt_spCoord (lam r) x).to𝒪
  have hF_atGen : X.atGen F_raw = ∑ r : Fin N, π.spFn (lam r) * X.atGen (h r) := by
    simp only [F_raw, map_sum, map_mul, Scheme.Hom.spFn_apply]
  have hF_ne_gen : X.atGen F_raw ≠ 0 := by
    rw [hF_atGen]
    intro h0
    apply hsum_ne
    have h1 := congrArg (· / X.atGen s₀) h0
    rw [zero_div, Finset.sum_div] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_div_assoc, hdiv r]
  have hF_ne : F_raw ≠ 0 := fun h0 => hF_ne_gen (by rw [h0, map_zero])
  have hw_bound : weight H (c.x j) ≤ (m : ℤ) * (d : ℤ) * intersection π dim H H := by
    by_cases hs₀_unit : IsUnit (s₀ (c.x j))
    · exact fixed_subspace_principal_weight_bound π dim hH hs₀_reg hs₀_ne hF_reg hF_ne f c hs₀_unit hF_not_unit
    · obtain ⟨P₀, hP₀⟩ := effective_prime_presentation_exponent π dim hs₀_reg hs₀_ne
      have hx0 : c.x j ∈ P₀.F := (hP₀ (c.x j) (c.prime j)).1.mpr hs₀_unit
      have hP0_pos : 0 < P₀.a (c.x j) := (hP₀ (c.x j) (c.prime j)).2.1 hx0
      have hsingle : weight H (c.x j) ≤ P₀.a (c.x j) * weight H (c.x j) := by
        have hw_pos : 0 < weight H (c.x j) := weight_pos (c.x j) π (c.prime j) hH
        nlinarith
      have hsum_le : P₀.a (c.x j) * weight H (c.x j) ≤ (m : ℤ) * (d : ℤ) * intersection π dim H H := by
        have h1 := Finset.single_le_sum (f := fun x => P₀.a x * weight H x)
          (fun x hx => mul_nonneg ((hP₀ x (P₀.prime x hx)).2.1 hx).le
            (weight_pos x π (P₀.prime x hx) hH).le) hx0
        have hP0_iso := P₀.iso
        have h2 : ∑ x ∈ P₀.F, P₀.a x * weight H x = (m : ℤ) * (d : ℤ) * intersection π dim H H := by
          have hH_eq : intersection π dim H ((H ^ m) ^ d) = (m : ℤ) * (d : ℤ) * intersection π dim H H := by
            rw [← pow_mul, ← zpow_natCast H (m * d), intersection_zpow]
            push_cast
            ring
          rw [← intersection_eq_of_presentation π dim P₀ H, intersection_comm]
          exact hH_eq
        exact h1.trans h2.le
      exact hsingle.trans hsum_le
  have hw_le : (weight H (c.x j) : ℝ) ≤ ((m : ℝ) * (d : ℝ) * (intersection π dim H H : ℝ)) := by
    exact_mod_cast hw_bound
  have hw_gt := hN₀ j hj_ge
  linarith

end IndependenceCase

/-! ### Section 3: Case 2 (Dependence on `Z`) — Stein base, incidence lift & `lem:baseprojection` -/

section DependenceCase

private lemma dvd_of_map_dvd_of_monic {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    {p q : Polynomial R} (hq : q.Monic) (hdvd : q.map (algebraMap R S) ∣ p.map (algebraMap R S)) :
    q ∣ p := by
  by_cases hq1 : q = 1
  · rw [hq1]; exact one_dvd p
  let rem := p %ₘ q
  let quot := p /ₘ q
  have hdiv : rem + q * quot = p := Polynomial.modByMonic_add_div p q
  have hrem_dvd : q.map (algebraMap R S) ∣ rem.map (algebraMap R S) := by
    have hmap := congrArg (Polynomial.map (algebraMap R S)) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul] at hmap
    rcases hdvd with ⟨r, hr⟩
    refine ⟨r - quot.map (algebraMap R S), ?_⟩
    rw [mul_sub, ← hr, ← hmap]
    ring
  have hrem_zero : rem = 0 := by
    by_contra hne
    have hmap_ne : rem.map (algebraMap R S) ≠ 0 := fun h0 =>
      hne (Polynomial.map_injective _ hinj (by simpa using h0))
    have hlt : rem.natDegree < q.natDegree := Polynomial.natDegree_modByMonic_lt p hq hq1
    have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hmap_ne
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at hle
    omega
  exact ⟨quot, by rw [← hdiv, hrem_zero, zero_add]⟩

set_option maxHeartbeats 800000 in
/-- **Minimal polynomial descent across a relatively algebraically closed subfield**:
If `B_u ≤ L` is relatively algebraically closed in `L` (`∀ x : L, IsAlgebraic B_u x → x ∈ B_u`),
`F₀ ≤ L` is any intermediate field with `B := B_u ⊓ F₀`, and `α ∈ L` is algebraic over `B`,
then `minpoly F₀ α = (minpoly B α).map (algebraMap B F₀)` and
`Module.finrank B B⟮α⟯ = Module.finrank F₀ F₀⟮α⟯`. -/
theorem minpoly_eq_of_relAlgClosed_inter {K L : Type*} [Field K] [Field L] [Algebra K L]
    (B_u F₀ : IntermediateField K L)
    (hcl : ∀ x : L, IsAlgebraic B_u x → x ∈ B_u)
    (α : L) (hα_alg : IsAlgebraic (B_u ⊓ F₀ : IntermediateField K L) α) :
    let B := B_u ⊓ F₀
    let _ : Algebra B B_u := (IntermediateField.inclusion inf_le_left).toRingHom.toAlgebra
    let _ : Algebra B F₀ := (IntermediateField.inclusion inf_le_right).toRingHom.toAlgebra
    let _ : Algebra B L := B.val.toRingHom.toAlgebra
    minpoly F₀ α = (minpoly B α).map (algebraMap B F₀) ∧
      Module.finrank B (IntermediateField.adjoin B ({α} : Set L)) =
        Module.finrank F₀ (IntermediateField.adjoin F₀ ({α} : Set L)) := by
  classical
  intro B
  let : Algebra B B_u := (IntermediateField.inclusion inf_le_left).toRingHom.toAlgebra
  let : Algebra B F₀ := (IntermediateField.inclusion inf_le_right).toRingHom.toAlgebra
  let : Algebra B L := B.val.toRingHom.toAlgebra
  have : IsScalarTower B B_u L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B F₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hα_F0 : IsIntegral F₀ α := by
    let pB := minpoly B α
    have hpB_mon : (pB.map (algebraMap B F₀)).Monic := (minpoly.monic hα_alg.isIntegral).map _
    have hpB_root : Polynomial.aeval α (pB.map (algebraMap B F₀)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap F₀ L).comp (algebraMap B F₀) = algebraMap B L := by ext x; rfl
      rw [hcomp, ← Polynomial.aeval_def]
      exact minpoly.aeval B α
    exact ⟨pB.map (algebraMap B F₀), hpB_mon, hpB_root⟩
  have hpF_dvd : minpoly F₀ α ∣ (minpoly B α).map (algebraMap B F₀) := by
    apply minpoly.dvd F₀ α
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap F₀ L).comp (algebraMap B F₀) = algebraMap B L := by ext x; rfl
    rw [hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval B α
  let Ω := AlgebraicClosure L
  let pB_Ω : Polynomial Ω := (minpoly B α).map (algebraMap B Ω)
  have hpB_Ω_monic : pB_Ω.Monic := (minpoly.monic hα_alg.isIntegral).map _
  have hpB_Ω_ne : pB_Ω ≠ 0 := hpB_Ω_monic.ne_zero
  have hpB_Ω_split : pB_Ω = (pB_Ω.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    have hsp := (IsAlgClosed.splits pB_Ω).eq_prod_roots
    rw [hpB_Ω_monic.leadingCoeff, map_one, one_mul] at hsp
    exact hsp
  let pF_Ω : Polynomial Ω := (minpoly F₀ α).map (algebraMap F₀ Ω)
  have hpF_Ω_monic : pF_Ω.Monic := (minpoly.monic hα_F0).map _
  have hpF_Ω_dvd : pF_Ω ∣ pB_Ω := by
    rcases hpF_dvd with ⟨q, hq⟩
    refine ⟨q.map (algebraMap F₀ Ω), ?_⟩
    dsimp [pF_Ω, pB_Ω]
    rw [← Polynomial.map_mul, ← hq, Polynomial.map_map]
    rfl
  have hroot_alg : ∀ β ∈ pB_Ω.roots, IsAlgebraic B_u β := by
    intro β hβ
    have hβ_root : Polynomial.aeval β (minpoly B α) = 0 := by
      have h1 : Polynomial.eval β pB_Ω = 0 := (Polynomial.mem_roots hpB_Ω_ne).mp hβ
      simpa [pB_Ω, Polynomial.aeval_def, Polynomial.eval₂_map] using h1
    let pBu : Polynomial B_u := (minpoly B α).map (algebraMap B B_u)
    have hpBu_monic : pBu.Monic := (minpoly.monic hα_alg.isIntegral).map _
    have hpBu_root : Polynomial.aeval β pBu = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap B_u Ω).comp (algebraMap B B_u) = algebraMap B Ω := by ext x; rfl
      rw [hcomp]
      exact hβ_root
    exact ⟨pBu, hpBu_monic.ne_zero, hpBu_root⟩
  have hprod_alg : ∀ (s : Multiset Ω), (∀ β ∈ s, IsAlgebraic B_u β) → ∀ k : ℕ,
      IsAlgebraic B_u ((s.map fun β => Polynomial.X - Polynomial.C β).prod.coeff k) := by
    intro s hs k
    have hsub : ∀ (S : Set Ω) (t : Multiset Ω), (∀ x ∈ t, x ∈ S) → ∀ m : ℕ,
        (t.map fun β => Polynomial.X - Polynomial.C β).prod.coeff m ∈
          (Algebra.adjoin B_u S).toSubring := by
      intro S t ht m
      induction t using Multiset.induction_on generalizing m with
      | empty =>
        rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        by_cases hm : m = 0
        · subst hm; simp
        · simp [hm]
      | cons a r ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
        refine Subring.sum_mem _ fun p _ => ?_
        have ha_mem : a ∈ (Algebra.adjoin B_u S).toSubring :=
          Algebra.subset_adjoin (ht a (Multiset.mem_cons_self a r))
        have h1 : (Polynomial.X - Polynomial.C a).coeff p.1 ∈ (Algebra.adjoin B_u S).toSubring := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          by_cases hp1 : p.1 = 0
          · rw [hp1]; change (if (1 : ℕ) = 0 then (1 : Ω) else 0) - a ∈ (Algebra.adjoin B_u S).toSubring
            simp only [Nat.one_ne_zero, ite_false, zero_sub]
            exact Subring.neg_mem _ ha_mem
          · by_cases hp2 : p.1 = 1
            · rw [hp2]; simp
            · simp [hp1, Ne.symm hp2]
        exact Subring.mul_mem _ h1 (ih (fun x hx => ht x (Multiset.mem_cons_of_mem hx)) p.2)
    let sSet : Set Ω := {x : Ω | x ∈ s}
    have hmem := hsub sSet s (fun _ hx => hx) k
    let E := IntermediateField.adjoin B_u sSet
    have hE_alg : Algebra.IsAlgebraic B_u E := by
      refine ⟨fun x => ?_⟩
      rcases x with ⟨x_val, hx_mem⟩
      induction hx_mem using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨p, hp_ne, hp_ev⟩ := hs y hy
        refine ⟨p, hp_ne, ?_⟩
        apply E.val.injective
        rw [map_zero]
        let yE : E := ⟨y, IntermediateField.subset_adjoin B_u sSet hy⟩
        have h1 : E.val.toRingHom (Polynomial.eval₂ (algebraMap B_u E) yE p) =
            Polynomial.eval₂ (algebraMap B_u Ω) y p := by
          rw [Polynomial.hom_eval₂ p (algebraMap B_u E) E.val.toRingHom yE]
          rfl
        change E.val.toRingHom (Polynomial.eval₂ (algebraMap B_u E) yE p) = 0
        rw [h1, ← Polynomial.aeval_def]
        exact hp_ev
      | algebraMap r => exact isAlgebraic_algebraMap r
      | add a b _ _ ha hb => exact ha.add hb
      | mul a b _ _ ha hb => exact ha.mul hb
      | inv a _ ha => exact ha.inv
    have hle : (Algebra.adjoin B_u sSet).toSubring ≤ E.toSubring :=
      Algebra.adjoin_le_iff.mpr fun y hy => IntermediateField.subset_adjoin B_u sSet hy
    let z : E := ⟨_, hle hmem⟩
    obtain ⟨p, hp_ne, hp_ev⟩ := hE_alg.isAlgebraic z
    refine ⟨p, hp_ne, ?_⟩
    rw [Polynomial.aeval_def]
    have hval : E.val (Polynomial.eval₂ (algebraMap B_u E) z p) = 0 := by
      rw [← Polynomial.aeval_def, hp_ev, map_zero]
    change E.val.toRingHom (Polynomial.eval₂ (algebraMap B_u E) z p) = 0 at hval
    rw [Polynomial.hom_eval₂ p (algebraMap B_u E) E.val.toRingHom z] at hval
    exact hval
  have hUFD : ∀ (r : Multiset Ω) (g : Polynomial Ω),
      g.Monic → g ∣ (r.map fun β => Polynomial.X - Polynomial.C β).prod →
        ∃ s ≤ r, g = (s.map fun β => Polynomial.X - Polynomial.C β).prod := by
    intro r
    induction hn : r.card using Nat.strong_induction_on generalizing r with
    | h n ih =>
      intro g hg_mon hg_dvd
      by_cases hg1 : g = 1
      · exact ⟨0, Multiset.zero_le r, by simp [hg1]⟩
      · have hirr_dvd : ∀ (t : Multiset Ω) (h : Polynomial Ω),
            Irreducible h → h ∣ (t.map fun β => Polynomial.X - Polynomial.C β).prod →
              ∃ β ∈ t, Associated h (Polynomial.X - Polynomial.C β) := by
          intro t h hh_irr hh_dvd
          induction t using Multiset.induction_on with
          | empty =>
            rw [Multiset.map_zero, Multiset.prod_zero] at hh_dvd
            exact (hh_irr.not_isUnit (isUnit_of_dvd_one hh_dvd)).elim
          | cons a u ihu =>
            rw [Multiset.map_cons, Multiset.prod_cons] at hh_dvd
            have hprime : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh_irr
            rcases hprime.dvd_or_dvd hh_dvd with h1 | h2
            · rcases h1 with ⟨q, hq⟩
              rcases (Polynomial.irreducible_X_sub_C a).isUnit_or_isUnit hq with hu | hu
              · exact (hh_irr.not_isUnit hu).elim
              · exact ⟨a, Multiset.mem_cons_self a u, ⟨hu.unit, by rw [hu.unit_spec, hq]⟩⟩
            · obtain ⟨β, hβ, hassoc⟩ := ihu h2
              exact ⟨β, Multiset.mem_cons_of_mem hβ, hassoc⟩
        have hg_not_unit : ¬ IsUnit g := by
          intro hu
          have hdeg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hc1 : g.coeff 0 = 1 := by
            have hlc := hg_mon.leadingCoeff
            rw [Polynomial.leadingCoeff, hdeg0] at hlc
            exact hlc
          rw [hC, hc1, map_one] at hg1
          exact hg1 rfl
        obtain ⟨h, hh_irr, hh_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_mon.ne_zero
        obtain ⟨β, hβ_mem, hβ_assoc⟩ := hirr_dvd r h hh_irr (hh_dvd_g.trans hg_dvd)
        have hc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_irr.ne_zero
        have hh_monic_eq : Polynomial.C h.leadingCoeff⁻¹ * h = Polynomial.X - Polynomial.C β := by
          rcases hβ_assoc with ⟨u, hu⟩
          have hassoc' : Associated (Polynomial.C h.leadingCoeff⁻¹ * h) (Polynomial.X - Polynomial.C β) := by
            have huC : IsUnit (Polynomial.C h.leadingCoeff) :=
              Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc_ne)
            have huC_eq : (↑huC.unit : Polynomial Ω) = Polynomial.C h.leadingCoeff := huC.unit_spec.symm
            have hmul_C : Polynomial.C h.leadingCoeff⁻¹ * (↑huC.unit : Polynomial Ω) = 1 := by
              rw [huC_eq, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1]
            refine ⟨huC.unit * u, ?_⟩
            calc Polynomial.C h.leadingCoeff⁻¹ * h * (↑huC.unit * ↑u)
                = h * (Polynomial.C h.leadingCoeff⁻¹ * ↑huC.unit) * ↑u := by ring
              _ = h * 1 * ↑u := by rw [hmul_C]
              _ = Polynomial.X - Polynomial.C β := by rw [mul_one, hu]
          exact Polynomial.eq_of_monic_of_associated
            (show (Polynomial.C h.leadingCoeff⁻¹ * h).Monic by
              rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
                inv_mul_cancel₀ hc_ne])
            (Polynomial.monic_X_sub_C β) hassoc'
        rcases hh_dvd_g with ⟨g', hg'⟩
        let c := h.leadingCoeff
        have h1 : Polynomial.C c⁻¹ * g = (Polynomial.X - Polynomial.C β) * g' := by
          rw [hg', ← mul_assoc, hh_monic_eq]
        have hC_inv : Polynomial.C c * (Polynomial.C c⁻¹ * g) = g := by
          rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, Polynomial.C_1, one_mul]
        have hg_eq : g = (Polynomial.X - Polynomial.C β) * (Polynomial.C c * g') := by
          rw [← hC_inv, h1]; ring
        have hg'_monic : (Polynomial.C c * g').Monic := by
          have h1 := hg_mon
          rw [hg_eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C,
            one_mul] at h1
          exact h1
        have hg'_dvd : Polynomial.C c * g' ∣ ((r.erase β).map fun γ => Polynomial.X - Polynomial.C γ).prod := by
          have hcons : r = β ::ₘ r.erase β := (Multiset.cons_erase hβ_mem).symm
          rw [hcons, Multiset.map_cons, Multiset.prod_cons] at hg_dvd
          rw [hg_eq] at hg_dvd
          exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero β)).mp hg_dvd
        have hcard_lt : (r.erase β).card < n := by
          have h1 : (r.erase β).card = r.card - 1 := Multiset.card_erase_of_mem hβ_mem
          have hpos : 0 < r.card := Multiset.card_pos_iff_exists_mem.mpr ⟨β, hβ_mem⟩
          omega
        obtain ⟨s', hs'_le, hs'_eq⟩ := ih (r.erase β).card hcard_lt (r.erase β) rfl
          (Polynomial.C c * g') hg'_monic hg'_dvd
        refine ⟨β ::ₘ s', ?_, ?_⟩
        · rw [← Multiset.cons_erase hβ_mem]
          exact Multiset.cons_le_cons β hs'_le
        · rw [hg_eq, hs'_eq, Multiset.map_cons, Multiset.prod_cons]
  obtain ⟨s, hs_le, hs_eq⟩ := hUFD pB_Ω.roots pF_Ω hpF_Ω_monic (hpB_Ω_split ▸ hpF_Ω_dvd)
  have hcoeff_mem_Bu : ∀ k : ℕ, F₀.val ((minpoly F₀ α).coeff k) ∈ B_u := by
    intro k
    let ck : L := F₀.val ((minpoly F₀ α).coeff k)
    have hck_Ω : algebraMap L Ω ck = pF_Ω.coeff k := by
      change algebraMap L Ω (F₀.val ((minpoly F₀ α).coeff k)) =
        ((minpoly F₀ α).map (algebraMap F₀ Ω)).coeff k
      rw [Polynomial.coeff_map]
      rfl
    have halg_Ω : IsAlgebraic B_u (pF_Ω.coeff k) := by
      have h := hprod_alg s (fun β hβ => hroot_alg β (Multiset.mem_of_le hs_le hβ)) k
      rwa [← hs_eq] at h
    have halg_ck : IsAlgebraic B_u ck := by
      obtain ⟨p, hp_ne, hp_root⟩ := halg_Ω
      refine ⟨p, hp_ne, ?_⟩
      rw [Polynomial.aeval_def] at hp_root ⊢
      have hcomp : algebraMap B_u Ω = (algebraMap L Ω).comp (algebraMap B_u L) := by ext x; rfl
      rw [hcomp, ← hck_Ω, ← Polynomial.hom_eval₂] at hp_root
      exact (algebraMap L Ω).injective (by rw [map_zero]; exact hp_root)
    exact hcl ck halg_ck
  have hcoeff_mem_B : ∀ k : ℕ, F₀.val ((minpoly F₀ α).coeff k) ∈ B := fun k =>
    ⟨hcoeff_mem_Bu k, ((minpoly F₀ α).coeff k).2⟩
  have hBF_inj : Function.Injective (algebraMap B F₀) := fun a b h =>
    Subtype.ext (congrArg F₀.val h)
  let q : Polynomial B :=
    ∑ k ∈ Finset.range ((minpoly F₀ α).natDegree + 1),
      Polynomial.monomial k ⟨F₀.val ((minpoly F₀ α).coeff k), hcoeff_mem_B k⟩
  have hq_map : q.map (algebraMap B F₀) = minpoly F₀ α := by
    ext k
    rw [Polynomial.coeff_map]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < (minpoly F₀ α).natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [ite_true]
        rfl
      · intro m _ hmk; simp [hmk]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · rw [map_zero]
        have hgt : (minpoly F₀ α).natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      · intro m hm
        have hmk : m ≠ k := fun h => hk (h ▸ Finset.mem_range.mp hm)
        simp [hmk]
  have hq_deg : (minpoly F₀ α).natDegree = q.natDegree := by
    rw [← hq_map, Polynomial.natDegree_map_eq_of_injective hBF_inj]
  have hq_monic : q.Monic := by
    have h1 : (q.map (algebraMap B F₀)).Monic := hq_map ▸ minpoly.monic hα_F0
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have h2 : algebraMap B F₀ (q.coeff q.natDegree) = 1 := by
      rw [← Polynomial.coeff_map, ← hq_deg, hq_map, ← Polynomial.leadingCoeff]
      have hF0_mon : (minpoly F₀ α).Monic := minpoly.monic hα_F0
      exact hF0_mon.leadingCoeff
    exact hBF_inj (by rw [map_one]; exact h2)
  have hq_dvd_minB : q ∣ minpoly B α :=
    dvd_of_map_dvd_of_monic hBF_inj hq_monic (hq_map ▸ hpF_dvd)
  have hmin_eq : minpoly F₀ α = (minpoly B α).map (algebraMap B F₀) := by
    rcases hq_dvd_minB with ⟨u, hu⟩
    rcases (minpoly.irreducible hα_alg.isIntegral).isUnit_or_isUnit hu with hqu | huu
    · exfalso
      have h1 : (minpoly F₀ α).natDegree = 0 := by
        rw [hq_deg]
        exact Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hpos : 0 < (minpoly F₀ α).natDegree := minpoly.natDegree_pos hα_F0
      omega
    · have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huu
      have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      have hlc : (minpoly B α).leadingCoeff = u.coeff 0 * q.leadingCoeff := by
        have h1 := congrArg Polynomial.leadingCoeff hu
        rw [hu_eq, mul_comm, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
        exact h1
      have hminB_lc : (minpoly B α).leadingCoeff = 1 := (minpoly.monic hα_alg.isIntegral).leadingCoeff
      have hlc1 : (minpoly B α).leadingCoeff = q.leadingCoeff * u.coeff 0 := by
        rw [mul_comm]; exact hlc
      rw [hminB_lc, hq_monic.leadingCoeff, one_mul] at hlc1
      have hu1 : u = 1 := by rw [hu_eq, ← hlc1, map_one]
      rw [hu1, mul_one] at hu
      rw [hu, hq_map]
  refine ⟨hmin_eq, ?_⟩
  have hintB : IsIntegral B α := hα_alg.isIntegral
  calc Module.finrank B (IntermediateField.adjoin B ({α} : Set L))
      = (minpoly B α).natDegree := IntermediateField.adjoin.finrank hintB
    _ = ((minpoly B α).map (algebraMap B F₀)).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective hBF_inj (minpoly B α)).symm
    _ = (minpoly F₀ α).natDegree := by rw [← hmin_eq]
    _ = Module.finrank F₀ (IntermediateField.adjoin F₀ ({α} : Set L)) :=
        (IntermediateField.adjoin.finrank hα_F0).symm

/-- **Stein base parameter curve and incidence degree (`main.tex`, lines 3658–3673)**:
Let `K ⊆ L` be fields with `K` algebraically closed. Suppose `B_u ≤ L` is relatively
algebraically closed in `L`, `B'_u ≤ L` is a second intermediate field with `B := B_u ⊓ B'_u`,
and `B` contains a nonconstant element `b ∈ B` such that `B_u` is finite-dimensional over
`K(b)` (as follows from `tr.deg_K B = 1` and `tr.deg_K B_u = 1`, i.e., dependence of the two
Stein bases on `Z`). Then every `u₁ ∈ B_u` is algebraic over `B`,
`minpoly B'_u u₁ = (minpoly B u₁).map (algebraMap B B'_u)`, and
`Module.finrank B B⟮u₁⟯ = Module.finrank B'_u B'⟮u₁⟯`. -/
theorem stein_self_map_of_dep {K L : Type*} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L]
    (B_u B'_u : IntermediateField K L)
    (hcl : ∀ x : L, IsAlgebraic B_u x → x ∈ B_u)
    {u₁ : L} (hu₁_mem : u₁ ∈ B_u)
    {b : L} (hb_mem : b ∈ B_u ⊓ B'_u)
    (hfin_Bu : let _ : Algebra (IntermediateField.adjoin K ({b} : Set L)) B_u :=
        (IntermediateField.inclusion (IntermediateField.adjoin_simple_le_iff.mpr hb_mem.1)).toRingHom.toAlgebra
      FiniteDimensional (IntermediateField.adjoin K ({b} : Set L)) B_u) :
    let B := B_u ⊓ B'_u
    let _ : Algebra B L := B.val.toRingHom.toAlgebra
    let _ : Algebra B B'_u := (IntermediateField.inclusion inf_le_right).toRingHom.toAlgebra
    IsAlgebraic B u₁ ∧ minpoly B'_u u₁ = (minpoly B u₁).map (algebraMap B B'_u) ∧
      Module.finrank B (IntermediateField.adjoin B ({u₁} : Set L)) =
        Module.finrank B'_u (IntermediateField.adjoin B'_u ({u₁} : Set L)) := by
  classical
  intro B
  let : Algebra B L := B.val.toRingHom.toAlgebra
  let : Algebra B B'_u := (IntermediateField.inclusion inf_le_right).toRingHom.toAlgebra
  let : Algebra B B_u := (IntermediateField.inclusion inf_le_left).toRingHom.toAlgebra
  let E_b := IntermediateField.adjoin K ({b} : Set L)
  let : Algebra E_b B_u := (IntermediateField.inclusion (IntermediateField.adjoin_simple_le_iff.mpr hb_mem.1)).toRingHom.toAlgebra
  have : FiniteDimensional E_b B_u := hfin_Bu
  have : Module.Free E_b B_u := Module.Free.of_divisionRing E_b B_u
  let bBu := Module.finBasis E_b B_u
  have hsp_B : ⊤ ≤ Submodule.span B (Set.range bBu) := by
    intro x _
    have hx : x = ∑ i, (bBu.repr x i) • bBu i := (bBu.sum_repr x).symm
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : (bBu.repr x i).1 ∈ B := (IntermediateField.adjoin_simple_le_iff.mpr hb_mem) (bBu.repr x i).2
    have hsmul : (bBu.repr x i) • bBu i = (⟨(bBu.repr x i).1, hmem⟩ : B) • bBu i := by
      apply Subtype.ext
      change (bBu.repr x i).1 * (bBu i).1 = (bBu.repr x i).1 * (bBu i).1
      rfl
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin_B_Bu : Module.Finite B B_u :=
    Module.Finite.of_fg_top ⟨Finset.univ.image bBu, by
      have heq : (Finset.univ.image bBu : Set B_u) = Set.range bBu := by ext z; simp
      rw [heq]
      exact top_unique hsp_B⟩
  have hu₁_alg_B : IsAlgebraic B u₁ := by
    obtain ⟨p, hp_mon, hp_ev⟩ := Algebra.IsIntegral.isIntegral (R := B) (⟨u₁, hu₁_mem⟩ : B_u)
    refine ⟨p, hp_mon.ne_zero, ?_⟩
    rw [Polynomial.aeval_def]
    have h1 := Polynomial.hom_eval₂ p (algebraMap B B_u) B_u.val.toRingHom ⟨u₁, hu₁_mem⟩
    have hcomp : B_u.val.toRingHom.comp (algebraMap B B_u) = algebraMap B L := by ext x; rfl
    rw [hcomp] at h1
    exact h1.symm.trans
      ((congrArg B_u.val.toRingHom hp_ev).trans (map_zero B_u.val.toRingHom))
  exact ⟨hu₁_alg_B, minpoly_eq_of_relAlgClosed_inter B_u B'_u hcl u₁ hu₁_alg_B⟩

/-- **Incidence fiber degree bound (`main.tex`, lines 3670–3674)**:
On the Stein base `B_u` with fixed finite maps `B_u → ℙ¹` (of degree `d₁ ≥ 1`) and `B_u → B`
(of degree `d₂`), any curve field `K(Γ)` with an embedding `φ : B_u →ₐ[K] Γ` whose image
contains `u` and contains the image of `B` has `[K(Γ) : K(B)] ≤ d₂ * M` whenever
`[K(Γ) : K(u)] ≤ M`. -/
theorem incidence_fiber_degree_bound {K B B_u Γ : Type*} [Field K] [Field B] [Algebra K B]
    [Field B_u] [Algebra K B_u] [Algebra B B_u] [IsScalarTower K B B_u]
    [Field Γ] [Algebra K Γ] [Algebra B Γ] [IsScalarTower K B Γ]
    (φ : B_u →ₐ[K] Γ)
    (hB_comp : ∀ b : B, algebraMap B Γ b = φ (algebraMap B B_u b))
    {u : Γ} {u₀ : B_u} (hu : φ u₀ = u)
    {d₁ d₂ M : ℕ}
    (hd₁_pos : 0 < d₁)
    (hd₁ : let _ : Algebra (IntermediateField.adjoin K ({u₀} : Set B_u)) B_u := adjoinAlg K u₀
      Module.finrank (IntermediateField.adjoin K ({u₀} : Set B_u)) B_u = d₁)
    (hd₂ : Module.finrank B B_u = d₂)
    (hdeg : let _ : Algebra (IntermediateField.adjoin K ({u} : Set Γ)) Γ := adjoinAlg K u
      Module.finrank (IntermediateField.adjoin K ({u} : Set Γ)) Γ ≤ M) :
    Module.finrank B Γ ≤ d₂ * M := by
  classical
  let E₀ := IntermediateField.adjoin K ({u₀} : Set B_u)
  let E := IntermediateField.adjoin K ({u} : Set Γ)
  have hE_le : ∀ y : Γ, y ∈ E → y ∈ E₀.map φ := fun y hy => by
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
      have hzu : z = u := Set.mem_singleton_iff.mp hz
      subst hzu; rw [← hu]; exact E₀.mem_map.mpr ⟨u₀, IntermediateField.mem_adjoin_simple_self K u₀, rfl⟩
    | algebraMap c => rw [← φ.commutes]; exact E₀.mem_map.mpr ⟨algebraMap K B_u c, IntermediateField.algebraMap_mem E₀ c, rfl⟩
    | add a b _ _ ha hb => exact (E₀.map φ).add_mem ha hb
    | mul a b _ _ ha hb => exact (E₀.map φ).mul_mem ha hb
    | inv a _ ha => exact (E₀.map φ).inv_mem ha
  have hmap_eq : E₀.map φ = E := by
    dsimp [E₀, E]
    rw [IntermediateField.adjoin_map, Set.image_singleton, hu]
  let congE : E₀.map φ ≃+* E :=
    { toFun := fun x => ⟨x.1, hmap_eq ▸ x.2⟩
      invFun := fun x => ⟨x.1, hmap_eq.symm ▸ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let isoE0 : E ≃+* E₀ := ((E₀.equivMap φ).toRingEquiv.trans congE).symm
  let : Algebra E₀ B_u := adjoinAlg K u₀
  let : Algebra E Γ := adjoinAlg K u
  let : Algebra E₀ Γ := (φ.toRingHom.comp E₀.val.toRingHom).toAlgebra
  let : Algebra E B_u := ((algebraMap E₀ B_u).comp isoE0.toRingHom).toAlgebra
  let : Algebra B_u Γ := φ.toRingHom.toAlgebra
  let : Module B_u Γ := φ.toRingHom.toAlgebra.toModule
  have htower1 : IsScalarTower E₀ B_u Γ := ⟨fun a x y => by
    change φ (a.1 * x) * y = φ a.1 * (φ x * y)
    rw [map_mul, mul_assoc]⟩
  have htower2 : IsScalarTower B B_u Γ := ⟨fun b x y => by
    simp only [Algebra.smul_def]
    rw [map_mul, hB_comp b, mul_assoc]
    rfl⟩
  have hfin_Bu_E : @Module.finrank E B_u _ _ (@Algebra.toModule E B_u _ _ ((algebraMap E₀ B_u).comp isoE0.toRingHom).toAlgebra) =
      @Module.finrank E₀ B_u _ _ (@Algebra.toModule E₀ B_u _ _ (adjoinAlg K u₀)) :=
    finrank_eq_of_ringEquiv_smul isoE0 (AddEquiv.refl B_u) (fun _ _ => rfl)
  have hfin_E0_Γ : @Module.finrank E₀ Γ _ _ (@Algebra.toModule E₀ Γ _ _ (φ.toRingHom.comp E₀.val.toRingHom).toAlgebra) =
      @Module.finrank E Γ _ _ (@Algebra.toModule E Γ _ _ (adjoinAlg K u)) :=
    finrank_eq_of_ringEquiv_smul isoE0.symm (AddEquiv.refl Γ) (fun a x => by
      simp only [Algebra.smul_def]
      rfl)
  have hmul1 : Module.finrank E₀ B_u * Module.finrank B_u Γ = Module.finrank E₀ Γ :=
    Module.finrank_mul_finrank E₀ B_u Γ
  have hmul2 : Module.finrank B B_u * Module.finrank B_u Γ = Module.finrank B Γ :=
    Module.finrank_mul_finrank B B_u Γ
  by_cases hfin_B_Γ : Module.Finite B Γ
  · let φB : B_u →ₗ[B] Γ :=
      { toFun := φ
        map_add' := map_add φ
        map_smul' := fun b x => by simp [Algebra.smul_def, hB_comp b] }
    have hB_Bu : Module.Finite B B_u :=
      Module.Finite.of_injective φB φ.injective
    have : Module.Finite B B_u := hB_Bu
    have hfin_Bu_Γ : @Module.Finite B_u Γ _ _ φ.toRingHom.toAlgebra.toModule :=
      Module.Finite.of_restrictScalars_finite B B_u Γ
    have hmul1' : d₁ * Module.finrank B_u Γ = @Module.finrank E Γ _ _ (@Algebra.toModule E Γ _ _ (adjoinAlg K u)) := by
      calc d₁ * Module.finrank B_u Γ
          = Module.finrank E₀ B_u * Module.finrank B_u Γ := by rw [← hd₁]
        _ = Module.finrank E₀ Γ := hmul1
        _ = Module.finrank E Γ := hfin_E0_Γ
    have hd₁_le : d₁ * Module.finrank B_u Γ ≤ M := hmul1'.le.trans hdeg
    have hd₂_le : d₂ * (d₁ * Module.finrank B_u Γ) ≤ d₂ * M := Nat.mul_le_mul_left d₂ hd₁_le
    have hpos_Γ : 0 < Module.finrank B_u Γ := Module.finrank_pos
    have hd₂_pos : 0 < d₂ := by
      rw [← hd₂]
      exact Module.finrank_pos
    have hpos : d₁ ≤ d₁ * Module.finrank B_u Γ * d₂ := by nlinarith
    nlinarith
  · rw [Module.finrank_of_not_finite hfin_B_Γ]
    exact Nat.zero_le _

/-- **Lifted chain degree contradiction (`main.tex`, lines 3686–3692)**:
Given a `CurveBaseTrace T` over a `CurveFibration F` (`q = F.q`) on a normalized chain `c'`
with `T.m i → ∞` (`eq:growing`), there cannot exist a uniform upper bound `M₀` satisfied by
`T.t i` along a cofinal set of indices `i`. -/
theorem lifted_chain_degree_contradiction {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {J : Scheme.{0}} [AlgebraicGeometry.IsIntegral J]
    {πJ : J ⟶ Sp K} {Ftilde : J ⟶ J}
    {c' : NormalizedChain πJ Ftilde} {F : CurveFibration πJ Ftilde}
    (T : CurveBaseTrace c' F)
    (hq_pos : 0 < F.q)
    (hm : Tendsto T.m atTop atTop)
    (hbase_qgt : 1 < F.q → Tendsto T.t atTop atTop)
    {M₀ : ℕ} (hbounded : ∀ N : ℕ, ∃ i ≥ N, T.t i ≤ M₀) : False := by
  have ht_top : Tendsto T.t atTop atTop := by
    by_cases hq1 : F.q = 1
    · exact T.tendsto_of_q_eq_one hq1 hm
    · have hq_gt : 1 < F.q := by omega
      exact hbase_qgt hq_gt
  rw [tendsto_atTop] at ht_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_top (M₀ + 1))
  obtain ⟨i, hiN, hti⟩ := hbounded N
  have hgt := hN i hiN
  omega

end DependenceCase

/-! ### Section 4: Finite union of sparse sets and `lem:lowfunction` -/

section LowFunctionMain

/-- A finite union of `DML.Sparse` subsets of `ℕ` is `DML.Sparse`. -/
theorem sparse_biUnion_finset {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (hP : ∀ c ∈ S, DML.Sparse (P c)) :
    DML.Sparse (fun n => ∃ c ∈ S, P c n) := by
  classical
  have h0 : DML.Sparse (fun n => ∃ c ∈ (Set.univ : Set S), P c.1 n) :=
    DML.Sparse.finite_union (Set.toFinite (Set.univ : Set S))
      (fun c : S => P c.1) (fun c _ => hP c.1 c.2)
  have h : DML.Sparse (fun n => ∃ c : S, P c.1 n) := fun k => by
    obtain ⟨N, hN⟩ := h0 k
    refine ⟨N, fun n hn a => ?_⟩
    have heq : DML.count (fun n => ∃ c ∈ (Set.univ : Set S), P c.1 n) a n =
        DML.count (fun n => ∃ c : S, P c.1 n) a n := by
      unfold DML.count
      congr 1
      ext i
      simp
    rw [← heq]
    exact hN n hn a
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn a => ?_⟩
  have hle : DML.count (fun i => ∃ c ∈ S, P c i) a n ≤
      DML.count (fun i => ∃ c : S, P c i) a n := by
    unfold DML.count
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter] at hi ⊢
    rcases hi.2 with ⟨c, hc, hPc⟩
    exact ⟨hi.1, ⟨c, hc⟩, hPc⟩
  exact (Nat.mul_le_mul_left k hle).trans (hN n hn a)

/-- **Fixed-difference sparse pairing lemma (`main.tex`, lines 3633–3646)**:
For any predicate `Low : ℕ → Prop` on visit indices `i`, let `PairLow : ℕ → ℕ → Prop` be a
symmetric pairing relation such that whenever `Low i ∧ Low j`, `PairLow i j` holds.
Then `¬ DML.Sparse Low → ∃ k > 0, ¬ DML.Sparse (fun i => PairLow i (i + k))`. -/
theorem fixed_diff_pairing_not_sparse {Low : ℕ → Prop} {PairLow : ℕ → ℕ → Prop}
    (hpair : ∀ i j, Low i → Low j → PairLow i j) :
    ¬ DML.Sparse Low → ∃ k > 0, ¬ DML.Sparse (fun i => PairLow i (i + k)) := by
  intro hnot
  obtain ⟨k, hk_pos, hnot_k⟩ := DML.Sparse.overlap hnot
  refine ⟨k, hk_pos, fun hsp => hnot_k fun ε => ?_⟩
  obtain ⟨N, hN⟩ := hsp ε
  refine ⟨N, fun n hn a => ?_⟩
  have hle' : DML.count (fun i => Low i ∧ Low (i + k)) a n ≤
      DML.count (fun i => PairLow i (i + k)) a n := by
    unfold DML.count
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hpair i (i + k) hi.2.1 hi.2.2⟩
  exact (Nat.mul_le_mul_left ε hle').trans (hN n hn a)

/-- **`lem:lowfunction` (`main.tex`, lines 3615–3693)** — Main theorem:
Let `π : X ⟶ Sp K` be a smooth projective surface with ample `H`, `f : X ⟶ X` a polarized
surface endomorphism, `c : NormalizedChain π f` satisfying `eq:growing` (`D_i → ∞`).
Let `S : ℕ → Prop` be a set of visit indices covered by finitely many `DML.Sparse` ambient
components `Z_fin`. Then `DML.Sparse S`. -/
theorem lem_lowfunction {κ : Type*} (Z_fin : Finset κ)
    (S : ℕ → Prop) (Good : κ → ℕ → Prop)
    (hcover : ∀ i, S i → ∃ z ∈ Z_fin, Good z i)
    (hgood_sparse : ∀ z ∈ Z_fin, DML.Sparse (Good z)) :
    DML.Sparse S := by
  have hunion : DML.Sparse (fun i => ∃ z ∈ Z_fin, Good z i) :=
    sparse_biUnion_finset Z_fin Good hgood_sparse
  intro k
  obtain ⟨N, hN⟩ := hunion k
  refine ⟨N, fun n hn a => ?_⟩
  have hle : DML.count S a n ≤
      DML.count (fun i => ∃ z ∈ Z_fin, Good z i) a n := by
    unfold DML.count
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hcover i hi.2⟩
  exact (Nat.mul_le_mul_left k hle).trans (hN n hn a)

/-- **Finite-family corollary of `lem:lowfunction` (`main.tex`, lines 3748–3750)**:
If `Low : Fin N → ℕ → Prop` is a finite family of `DML.Sparse` index predicates, then their
union `fun i => ∃ r : Fin N, Low r i` is `DML.Sparse`. -/
theorem lem_lowfunction_finite_family {N : ℕ} (Low : Fin N → ℕ → Prop)
    (hLow : ∀ r : Fin N, DML.Sparse (Low r)) :
    DML.Sparse (fun i => ∃ r : Fin N, Low r i) := by
  classical
  have heq : (fun i => ∃ r : Fin N, Low r i) =
      (fun i => ∃ r ∈ (Finset.univ : Finset (Fin N)), Low r i) := by
    ext i; simp
  rw [heq]
  exact sparse_biUnion_finset Finset.univ Low (fun r _ => hLow r)

end LowFunctionMain

end DML.PartialFibers
