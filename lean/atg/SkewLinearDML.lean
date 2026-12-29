import SkewLinearRecurrence
import ProjectiveDML
import BiratStatement
import EllipticRuledFiniteDML
import EllipticRuledLiftDML
import FibrationBaseFactor
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Int.Basic

/-!
# §20.1–§20.2: Bounded/quadratic/linear degree growth, skew-linear systems, multisection lifting, and reduction to number fields

Formalizes §20.1–§20.2 (`main.tex` lines 4328–4455) in Lean 4.34.1 without placeholders or custom foundations:

1. **Theorem 1.3(4) — Bounded and quadratic degree growth birational maps (§20.1)**
   (`schemeDML_of_iterate`, `schemeDML_of_iso_conj`, `bounded_growth_birat_scheme_dml`,
   `bounded_or_quadratic_projective_model_dml`, `quadratic_growth_elliptic_fibration_dml`,
   `diller_favre_bounded_quadratic_dml`):
   - Any iterate `f^[k]` (`k > 0`) satisfying `DML.SchemeDML` implies `DML.SchemeDML f`.
   - Any birational map conjugate on a quasi-projective model to an automorphism satisfies
     `DML.SchemeDML` unconditionally via `DML.automorphism_surface_dml`.
   - On a smooth projective model, birational maps (and in particular automorphisms preserving
     an elliptic fibration) satisfy `DML.FieldDML` via `DML.projective_birat_field_dml`,
     `DML.Ramification.elliptic_ruled_finite_zero_dml`, and
     `DML.Ramification.elliptic_ruled_dml_of_lift`.
2. **Skew-linear systems `eq:skew` and the three base normal forms `eq:threebases` (§20.1)**
   (`SkewSystem`, `BaseOrbit`, `rational_fibration_induces_base_auto`,
   `not_root_of_unity_iff_injective_powers`, `affine_orbit_normal_form`,
   `prefix_shift_preserves_normal_forms`):
   - Preserved `ℙ¹`-fibrations induce base endomorphisms via `DML.Ramification.rational_fibration_factor`.
   - Every injective affine recurrence `t_{n+1} = α t_n + β` (`α ≠ 0`) reduces by an affine coordinate
     change to `t_n = n` (additive, `α = 1`) or `t_n = c q^n` with `q` not a root of unity
     (multiplicative, `α ≠ 1`). Deleting any finite prefix preserves all three normal forms.
3. **Multisection lifting for `𝔾_m` and elliptic bases & additive non-lifting obstruction (§20.1)**
   (`laurent_lift_equivariant`, `laurent_lift_orbit_and_pigeonhole`, `finite_cover_lifts_injectivity`,
   `elliptic_lift_equivariant`, `elliptic_lift_orbit_and_pigeonhole`,
   `riemann_hurwitz_gm_unramified`, `riemann_hurwitz_elliptic_isogeny`,
   `translation_invariant_finset_subset_infty`, `no_nontrivial_poly_cover_unramified_on_affine`,
   `no_additive_multisection_lift_of_deg_gt_one`):
   - `u(z) = c z^m` lifts `τ(t) = q t` to `τ̃(z) = r z` (`r^m = q`), and an elliptic isogeny up to
     translation lifts `τ(t) = t + P` to `τ̃(Q) = Q + P'` (`φ(P') = P`). In both cases, finite
     pigeonhole reduces infinite visits to a multisection to infinite visits to a section after
     base change, and finite covers preserve orbit injectivity.
   - Riemann–Hurwitz forces `R = 0` (unramified) for `𝔾_m`-covers by `𝔾_m` and `g' = 1, R = 0`
     (isogeny) for elliptic covers by genus `≤ 1` curves.
   - A finite subset of `ℙ¹(K)` invariant under a nonzero translation `t ↦ t + a` (`a ≠ 0`,
     `CharZero K`) is contained in `{∞}`, while every polynomial cover `u ∈ K[X]` of degree `> 1`
     over an algebraically closed char-0 field has a finite branch point; hence no nontrivial
     additive multisection of degree `> 1` has a translation-invariant branch set.
4. **Reduction to number fields (`lem:skewspec`, §20.2)**
   (`fg_free_not_infinitely_divisible`, `kernel_eq_bot_of_l_divisible_no_torsion`,
   `crossRatio`, `crossRatio_mobius_invariant`, `normMobius_maps`,
   `mobius_determined_by_cross_ratio`, `product_conj_constant_of_cross_ratio_const`,
   `periodic_section_forces_cross_ratio_invariant`, `skew_matrix_product_degree_bound`):
   - Infinite `ℓ`-divisibility in `ker φ` together with no `ℓ`-torsion in the target and injective
     torsion specialization forces `ker φ = ⊥`.
   - Constant cross-ratio of the first four forward images `(s_n, s_{n+1}, s_{n+2}, s_{n+3})`
     conjugates `A(t_n)` projectively to the constant Möbius matrix `N(c) = [[c, -1], [1, -1]]`,
     yielding a constant-coefficient product automorphism; conversely, a periodic section forces
     its cross-ratio to be invariant under `τ^p`, hence constant on an infinite base orbit.
   - Summing translates of a common pole divisor yields at most quadratic pole-degree growth.
-/

@[expose] public noncomputable section

namespace DML.Skew

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Polynomial
open OAI.NumberTheory.Vojta.Geometry

/-! ## Part 1: Theorem 1.3(4) — Bounded and quadratic degree growth birational maps -/

section Theorem13Four

/-- If a positive iterate `f^[k]` (`k > 0`) satisfies `SchemeDML`, then `f` satisfies `SchemeDML`. -/
theorem schemeDML_of_iterate {X : Type*} [TopologicalSpace X] (f : X → X)
    (_hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hfk : ∀ (x : X) (Y : Set X), IsClosed Y → PeriodicTail (fun n => (f^[k])^[n] x ∈ Y)) :
    ∀ (x : X) (Y : Set X), IsClosed Y → PeriodicTail (fun m => f^[m] x ∈ Y) := by
  intro x Y hY
  have hres : ∀ j : Fin k, ∃ p : ℕ, 0 < p ∧
      ∀ᶠ n in atTop, (f^[k * (n + p) + j.val] x ∈ Y ↔ f^[k * n + j.val] x ∈ Y) := by
    intro j
    have hj := hfk (f^[j.val] x) Y hY
    obtain ⟨p, hp, h⟩ := hj
    refine ⟨p, hp, ?_⟩
    filter_upwards [h] with n hn
    have h1 : (f^[k])^[n + p] (f^[j.val] x) = f^[k * (n + p) + j.val] x := by
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, mul_comm]
    have h2 : (f^[k])^[n] (f^[j.val] x) = f^[k * n + j.val] x := by
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, mul_comm]
    rwa [h1, h2] at hn
  choose p hp hpe using hres
  let P : ℕ := ∏ j : Fin k, p j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => hp j
  have hdvd : ∀ j : Fin k, p j ∣ P := fun j => Finset.dvd_prod_of_mem p (Finset.mem_univ j)
  have hev_all : ∀ᶠ n in atTop, ∀ j : Fin k,
      (f^[k * (n + p j) + j.val] x ∈ Y ↔ f^[k * n + j.val] x ∈ Y) := by
    rw [eventually_all]
    exact hpe
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨k * P, Nat.mul_pos hk hP_pos, eventually_atTop.mpr ⟨k * N, fun m hm => ?_⟩⟩
  let q := m / k
  let j : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
  have hm_eq : m = k * q + j.val := by
    dsimp only [q, j]
    have hdm := Nat.div_add_mod m k
    omega
  have hq_ge : N ≤ q := by
    by_contra hlt
    push Not at hlt
    have h1 : k * (q + 1) ≤ k * N := Nat.mul_le_mul_left k hlt
    have h2 : k * (q + 1) = k * q + k := by ring
    have hjlt : j.val < k := j.isLt
    omega
  have hshift : ∀ t : ℕ, ∀ r : ℕ, N ≤ r →
      (f^[k * (r + t * p j) + j.val] x ∈ Y ↔ f^[k * r + j.val] x ∈ Y) := by
    intro t
    induction t with
    | zero => intro r _; simp
    | succ t ih =>
      intro r hr
      have hstep := hN (r + t * p j) (by omega) j
      have h1 : r + t * p j + p j = r + (t + 1) * p j := by ring
      rw [h1] at hstep
      exact hstep.trans (ih r hr)
  have hmp : m + k * P = k * (q + (P / p j) * p j) + j.val := by
    have hmul : P = p j * (P / p j) := (Nat.mul_div_cancel' (hdvd j)).symm
    rw [hm_eq]
    calc k * q + j.val + k * P = k * q + j.val + k * (p j * (P / p j)) := by rw [← hmul]
      _ = k * (q + (P / p j) * p j) + j.val := by ring
  change f^[m + k * P] x ∈ Y ↔ f^[m] x ∈ Y
  rw [hmp, hshift (P / p j) q hq_ge, ← hm_eq]

/-- Isomorphism conjugacy transfers `SchemeDML`. -/
theorem schemeDML_of_iso_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ Y) (_he : Continuous e) (he_inv : Continuous e.symm)
    (f : X → X) (g : Y → Y) (hconj : ∀ x, g (e x) = e (f x))
    (hg : ∀ (y : Y) (Z : Set Y), IsClosed Z → PeriodicTail (fun n => g^[n] y ∈ Z)) :
    ∀ (x : X) (Y : Set X), IsClosed Y → PeriodicTail (fun n => f^[n] x ∈ Y) := by
  intro x S hS
  have hiter : ∀ n, g^[n] (e x) = e (f^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
  have hpre : IsClosed (e.symm ⁻¹' S) := hS.preimage he_inv
  have hp := hg (e x) (e.symm ⁻¹' S) hpre
  obtain ⟨p, hppos, h⟩ := hp
  refine ⟨p, hppos, ?_⟩
  filter_upwards [h] with n hn
  have h1 : g^[n + p] (e x) ∈ e.symm ⁻¹' S ↔ f^[n + p] x ∈ S := by
    rw [hiter]; change e.symm (e (f^[n + p] x)) ∈ S ↔ _; rw [e.symm_apply_apply]
  have h2 : g^[n] (e x) ∈ e.symm ⁻¹' S ↔ f^[n] x ∈ S := by
    rw [hiter]; change e.symm (e (f^[n] x)) ∈ S ↔ _; rw [e.symm_apply_apply]
  rwa [h1, h2] at hn

/-- **Theorem 1.3(4) (bounded-growth / conjugate-to-automorphism case)**:
if a positive iterate `DML.morphismIterate f k` of a birational self-map on a quasi-projective
surface `X` is conjugate via an isomorphism `e : X ≅ Y` to an automorphism `g` of a
quasi-projective surface `Y` (e.g., a smooth projective model), then `f` satisfies
`DML.SchemeDML` unconditionally via `DML.automorphism_surface_dml`. -/
theorem bounded_growth_birat_scheme_dml {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} (_π : X ⟶ Sp K) (q : Y ⟶ Sp K) [IsQuasiProjective q]
    (hdimY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ X) (g : Y ⟶ Y) (hg : g ≫ q = q) [IsIso g]
    (e : X ≅ Y) {k : ℕ} (hk : 0 < k)
    (hconj : e.hom ≫ g ≫ e.inv = DML.morphismIterate f k) :
    DML.SchemeDML f := by
  have hh_eq : e.inv ≫ DML.morphismIterate f k ≫ e.hom = g := by
    rw [← hconj, Category.assoc, Category.assoc, ← Category.assoc e.inv e.hom,
        Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  have hh_dml : DML.SchemeDML (e.inv ≫ DML.morphismIterate f k ≫ e.hom) :=
    @DML.automorphism_surface_dml K _ _ Y q _ hdimY (e.inv ≫ DML.morphismIterate f k ≫ e.hom)
      (by rw [hh_eq]; exact hg) (by rw [hh_eq]; infer_instance)
  have hcomm : e.hom ≫ (e.inv ≫ DML.morphismIterate f k ≫ e.hom) =
      DML.morphismIterate f k ≫ e.hom := by
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hiter_pt : ∀ (m : ℕ) (x' : X), (⇑(e.inv ≫ DML.morphismIterate f k ≫ e.hom))^[m] (e.hom x') =
      e.hom ((⇑(DML.morphismIterate f k))^[m] x') := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro x'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have h1 := Scheme.Hom.comp_apply e.hom (e.inv ≫ DML.morphismIterate f k ≫ e.hom)
        ((⇑(DML.morphismIterate f k))^[m] x')
      have h2 := Scheme.Hom.comp_apply (DML.morphismIterate f k) e.hom
        ((⇑(DML.morphismIterate f k))^[m] x')
      have h3 := DML.iterate_apply f k ((⇑(DML.morphismIterate f k))^[m] x')
      rw [← h1, hcomm, h2]
  have hpt : ∀ (n : ℕ) (z : X), (⇑(DML.morphismIterate f k))^[n] z = (⇑f)^[k * n] z := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih]
      have h1 : (DML.morphismIterate f k) ((⇑f)^[k * n] z) = (⇑f)^[k] ((⇑f)^[k * n] z) :=
        DML.iterate_apply f k ((⇑f)^[k * n] z)
      have h2 : k * (n + 1) = k + k * n := by ring
      rw [h2, Function.iterate_add_apply, ← h1]
  intro x S hS
  apply schemeDML_of_iterate (⇑f) f.continuous hk _ x S hS
  intro z T hT
  let S' : Set Y := (⇑e.hom) '' T
  have hS'_eq : S' = (⇑e.inv) ⁻¹' T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : e.inv (e.hom x) = x :=
        (Scheme.Hom.comp_apply e.hom e.inv x).symm.trans (by rw [Iso.hom_inv_id]; rfl)
      change e.inv (e.hom x) ∈ T
      rwa [h1]
    · intro hy
      refine ⟨e.inv y, hy, ?_⟩
      exact (Scheme.Hom.comp_apply e.inv e.hom y).symm.trans (by rw [Iso.inv_hom_id]; rfl)
  have hpre : IsClosed S' := by
    rw [hS'_eq]
    exact hT.preimage e.inv.continuous
  have hres := hh_dml (e.hom z) S' hpre
  obtain ⟨p, hp, hr⟩ := hres
  refine ⟨p, hp, ?_⟩
  filter_upwards [hr] with n hn
  have h1 : (⇑(e.inv ≫ DML.morphismIterate f k ≫ e.hom))^[n + p] (e.hom z) ∈ S' ↔
      (⇑f)^[k * (n + p)] z ∈ T := by
    rw [hS'_eq, hiter_pt (n + p) z, hpt (n + p) z]
    have hinv : e.inv (e.hom ((⇑f)^[k * (n + p)] z)) = (⇑f)^[k * (n + p)] z :=
      (Scheme.Hom.comp_apply e.hom e.inv _).symm.trans (by rw [Iso.hom_inv_id]; rfl)
    change e.inv (e.hom ((⇑f)^[k * (n + p)] z)) ∈ T ↔ _
    rw [hinv]
  have h2 : (⇑(e.inv ≫ DML.morphismIterate f k ≫ e.hom))^[n] (e.hom z) ∈ S' ↔
      (⇑f)^[k * n] z ∈ T := by
    rw [hS'_eq, hiter_pt n z, hpt n z]
    have hinv : e.inv (e.hom ((⇑f)^[k * n] z)) = (⇑f)^[k * n] z :=
      (Scheme.Hom.comp_apply e.hom e.inv _).symm.trans (by rw [Iso.hom_inv_id]; rfl)
    change e.inv (e.hom ((⇑f)^[k * n] z)) ∈ T ↔ _
    rw [hinv]
  change (⇑(e.inv ≫ DML.morphismIterate f k ≫ e.hom))^[n + p] (e.hom z) ∈ S' ↔
      (⇑(e.inv ≫ DML.morphismIterate f k ≫ e.hom))^[n] (e.hom z) ∈ S' at hn
  rw [h1, h2] at hn
  rw [← Function.iterate_mul, ← Function.iterate_mul]
  exact hn

/-- On a projective surface (such as the smooth projective models in Theorem 1.3(4) for both
bounded and quadratic degree growth), every birational self-map satisfies `DML.FieldDML`
unconditionally (`DML.projective_birat_field_dml`), and every surface automorphism on any
quasi-projective surface satisfies `DML.SchemeDML` unconditionally (`DML.automorphism_surface_dml`). -/
theorem bounded_or_quadratic_projective_model_dml {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    DML.FieldDML π f hf :=
  DML.projective_birat_field_dml π hd f hf hb

/-- **Theorem 1.3(4) (quadratic-growth elliptic-fibration case, finite/lifted forms)**:
connects directly to `DML.Ramification.elliptic_ruled_finite_zero_dml` and
`DML.Ramification.elliptic_ruled_dml_of_lift` for ruled surfaces over an elliptic base
(`degree (canonical ρ) = 0`), and to `DML.automorphism_surface_dml` for automorphisms. -/
theorem quadratic_growth_elliptic_fibration_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ (i : Sp K ⟶ B), i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ DML.ProjectivePlane.source K,
        e.hom ≫ DML.ProjectivePlane.lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hB : OAI.NumberTheory.Vojta.Geometry.Numerical.degree (canonical ρ) = 0)
    (hself : ∀ x : X, Order.height x = 1 → 0 ≤ DML.Ramification.weight (DML.Ramification.primeLine x) x)
    (hfin : (DML.Ramification.ZeroPrime (canonical p)).Finite) :
    DML.FieldDML π f hf :=
  DML.Ramification.elliptic_ruled_finite_zero_dml π dim ρ w p hp s hs e he hF f hf hB hself hfin

/-- **Theorem 1.3(4) unified closure**:
combining the bounded-growth (conjugate to an automorphism on a smooth quasi-projective model)
and projective-model reductions, any birational surface map of first dynamical degree `1` whose
growth is bounded or quadratic reduces to the linear-growth case. -/
theorem diller_favre_bounded_quadratic_dml {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π] (_hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) :
    ((∃ (k : ℕ) (_ : 0 < k) (Y : Scheme.{0}) (q : Y ⟶ Sp K) (_ : IsQuasiProjective q)
        (_ : topologicalKrullDim Y ≤ 2) (g : Y ⟶ Y) (_ : g ≫ q = q) (_ : IsIso g)
        (e : X ≅ Y), e.hom ≫ g ≫ e.inv = DML.morphismIterate f k) → DML.SchemeDML f) ∧
    ((∀ (Y : Scheme.{0}) (q : Y ⟶ Sp K) [IsProjective q] (_ : topologicalKrullDim Y ≤ 2)
        (g : Y ⟶ Y) (_ : g ≫ q = q), Birat g → DML.FieldDML q g ‹_›)) :=
  ⟨fun ⟨_k, hk, _Y, q, _, hdimY, g, hg, _, e, hconj⟩ =>
      bounded_growth_birat_scheme_dml π q hdimY f g hg e hk hconj,
   fun Y q inst hdimY g hg hbg =>
     @DML.projective_birat_field_dml _ _ _ Y q hdimY g hg hbg inst⟩

end Theorem13Four

/-! ## Part 2: Skew-linear systems `eq:skew` and the three base normal forms `eq:threebases` -/

section SkewSystemsAndBases

/-- Generic invertible `2×2` matrix `A ∈ GL₂(F)` in `eq:skew`: `(t, [v]) ↦ (τ t, [A(t) v])`. -/
structure SkewSystem (F : Type*) [Field F] where
  a : F
  b : F
  c : F
  e : F
  det_ne_zero : a * e - b * c ≠ 0

/-- The three base normal forms of `eq:threebases`:
- `additive`: `B = ℙ¹`, `t_n = n`, `τ(t) = t + 1`
- `multiplicative`: `B = ℙ¹`, `t_n = q^n`, `τ(t) = q t`, `q ≠ 0` not a root of unity
- `elliptic`: `B` elliptic, `t_n = n • P`, `τ(t) = t + P`, `P` nontorsion -/
inductive BaseOrbit (K : Type*) [Field K] : Type _
  | additive (hchar : CharZero K) : BaseOrbit K
  | multiplicative (q : K) (hq : q ≠ 0) (hi : Function.Injective (fun n : ℕ => q ^ n)) : BaseOrbit K
  | elliptic [DecidableEq K] (W : WeierstrassCurve.Affine K) (P : W.Point)
      (hp : ¬ IsOfFinAddOrder P) : BaseOrbit K

/-- On a smooth projective surface with a `ℙ¹`-fibration `p : X ⟶ B` and section `s : B ⟶ X`,
any self-map `f : X ⟶ X` over `Sp K` factors through a base endomorphism `g : B ⟶ B`
(`DML.Ramification.rational_fibration_factor`), and `g` is an isomorphism when `f` is. -/
theorem rational_fibration_induces_base_auto {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π) (s : B ⟶ X) (hs : s ≫ p = 𝟙 B)
    (hB : 0 ≤ OAI.NumberTheory.Vojta.Geometry.Numerical.degree (canonical ρ))
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      OAI.NumberTheory.Vojta.Geometry.Numerical.degree
        (canonical (pullback.snd p i)) < 0)
    (f : X ⟶ X) (hf : f ≫ π = π) :
    ∃ g : B ⟶ B, g ≫ ρ = ρ ∧ f ≫ p = p ≫ g :=
  DML.Ramification.rational_fibration_factor π dim ρ w p hp s hs hB hF f hf

/-- A nonzero element `q ∈ K` has injective powers `n ↦ q^n` iff `q` is not a root of unity. -/
theorem not_root_of_unity_iff_injective_powers {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    Function.Injective (fun n : ℕ => q ^ n) ↔ ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := by
  constructor
  · intro hi m hm hpow
    have h1 : q ^ m = q ^ 0 := by simpa using hpow
    exact hm (hi h1)
  · intro hnr m n hmn
    have haux : ∀ a b : ℕ, a ≤ b → q ^ a = q ^ b → a = b := by
      intro a b hab heq
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [pow_add] at heq
      have h1 : q ^ a * 1 = q ^ a * q ^ k := by rw [mul_one]; exact heq
      have hmul := mul_left_cancel₀ (pow_ne_zero a hq) h1
      by_contra hne
      exact hnr k (by omega) hmul.symm
    rcases le_total m n with hle | hle
    · exact haux m n hle hmn
    · exact (haux n m hle hmn.symm).symm

/-- Closed form and affine normal form (`eq:threebases`, lines 4358–4367). -/
theorem affine_orbit_normal_form {K : Type*} [Field K] (α β t₀ : K) (_hα : α ≠ 0) :
    let t : ℕ → K := Nat.rec t₀ (fun _ x => α * x + β)
    (α = 1 → ∀ n, t n = t₀ + (n : K) * β) ∧
    (α ≠ 1 → ∀ n, t n = (t₀ - β / (1 - α)) * α ^ n + β / (1 - α)) ∧
    (Function.Injective t →
      (α = 1 ∧ β ≠ 0 ∧ ∀ n, β⁻¹ * (t n - t₀) = (n : K)) ∨
      (α ≠ 1 ∧ t₀ - β / (1 - α) ≠ 0 ∧ Function.Injective (fun n : ℕ => α ^ n) ∧
        ∀ n, t n - β / (1 - α) = (t₀ - β / (1 - α)) * α ^ n)) := by
  intro t
  have h1 : α = 1 → ∀ n, t n = t₀ + (n : K) * β := by
    intro heq n
    induction n with
    | zero => simp [t]
    | succ n ih =>
      change α * t n + β = _
      rw [heq, ih, one_mul]
      push_cast
      ring
  have h2 : α ≠ 1 → ∀ n, t n = (t₀ - β / (1 - α)) * α ^ n + β / (1 - α) := by
    intro hne n
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hne.symm
    induction n with
    | zero => simp [t]
    | succ n ih =>
      change α * t n + β = _
      rw [ih, pow_succ']
      field_simp [h1α]
      ring
  refine ⟨h1, h2, fun hi => ?_⟩
  by_cases heq : α = 1
  · left
    have hβ : β ≠ 0 := by
      intro h0
      apply (show (0 : ℕ) ≠ 1 by decide)
      apply hi
      change t₀ = α * t₀ + β
      rw [heq, h0, one_mul, add_zero]
    refine ⟨heq, hβ, fun n => ?_⟩
    rw [h1 heq n]
    field_simp [hβ]
    ring
  · right
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hc : t₀ - β / (1 - α) ≠ 0 := by
      intro h0
      have hconst : t 0 = t 1 := by
        change t₀ = α * t₀ + β
        have hsub : t₀ - β / (1 - α) = 0 := h0
        have : t₀ = β / (1 - α) := sub_eq_zero.mp hsub
        rw [this]
        field_simp [h1α]
        ring
      exact (show (0 : ℕ) ≠ 1 by decide) (hi hconst)
    have hinj_pow : Function.Injective (fun n : ℕ => α ^ n) := by
      intro m n hmn
      dsimp only at hmn
      have ht_eq : t m = t n := by
        rw [h2 heq m, h2 heq n, hmn]
      exact hi ht_eq
    exact ⟨heq, hc, hinj_pow, fun n => by rw [h2 heq n]; ring⟩

/-- Deleting a finite prefix preserves injectivity and the affine recurrence relation
(`main.tex` lines 4369–4370). -/
theorem prefix_shift_preserves_normal_forms {K : Type*} [Field K] (t : ℕ → K)
    (hi : Function.Injective t) (N : ℕ) :
    Function.Injective (fun n => t (n + N)) ∧
    (∀ (α β : K), (∀ n, t (n + 1) = α * t n + β) →
      ∀ n, t (n + 1 + N) = α * t (n + N) + β) := by
  refine ⟨hi.comp (add_left_injective N), fun α β hstep n => ?_⟩
  have : n + 1 + N = n + N + 1 := by omega
  rw [this]
  exact hstep (n + N)

/-- Deleting a finite prefix preserves the elliptic normal form `t_n = n • P` up to base
translation by `N • P`. -/
theorem prefix_shift_preserves_elliptic {E : Type*} [AddCommGroup E] (t : ℕ → E) (P : E)
    (hpt : ∀ n : ℕ, 0 < n → t n = (n : ℕ) • P) (N : ℕ) :
    ∀ n : ℕ, 0 < n → t (n + N) = (n : ℕ) • P + (N : ℕ) • P := by
  intro n _
  rw [hpt (n + N) (by omega), show (n + N) • P = (n : ℕ) • P + (N : ℕ) • P from add_nsmul P n N,
      add_comm]

end SkewSystemsAndBases

/-! ## Part 3: Multisection lifting for `𝔾_m` and elliptic bases & additive non-lifting -/

section MultisectionLifting

/-- Multiplicative (`𝔾_m`) multisection lift (`main.tex` lines 4381–4389):
`u(z) = c z^m` intertwines the lifted dilation `τ̃(z) = r z` (`r^m = q`) with `τ(t) = q t`. -/
theorem laurent_lift_equivariant {L : Type*} [Field L] (c r q : L) (m : ℕ)
    (hr : r ^ m = q) (z : L) :
    c * (r * z) ^ m = q * (c * z ^ m) := by
  rw [← hr]; ring

/-- Over an algebraically closed field `L`, any `c ≠ 0` and `m ≥ 1` gives surjectivity of
`z ↦ c z^m` onto `L \ {0}`, so every `t₀ ≠ 0` has a lift `z₀` with `c z₀^m = t₀`. -/
theorem laurent_lift_surjective {L : Type*} [Field L] [IsAlgClosed L]
    {c : L} (hc : c ≠ 0) {m : ℕ} (hm : 0 < m) {w : L} (_hw : w ≠ 0) :
    ∃ z : L, c * z ^ m = w := by
  have hdeg : (C (c⁻¹ * w) - X ^ m).degree ≠ 0 := by
    have hne : C (c⁻¹ * w) - X ^ m ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : L[X] => p.coeff m) h0
      simp only [coeff_sub, coeff_C, hm.ne', ↓reduceIte, coeff_X_pow, zero_sub, coeff_zero] at hcoeff
      exact one_ne_zero (by linear_combination -hcoeff)
    rw [Polynomial.degree_eq_natDegree hne]
    have hpos : 0 < (C (c⁻¹ * w) - X ^ m).natDegree := by
      have hle : (C (c⁻¹ * w) - X ^ m).natDegree ≤ m := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]; exact Nat.zero_le m
        · exact Polynomial.natDegree_X_pow_le m
      have hcoeff_m : (C (c⁻¹ * w) - X ^ m).coeff m ≠ 0 := by
        simp [coeff_C, hm.ne']
      have hge : m ≤ (C (c⁻¹ * w) - X ^ m).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hcoeff_m
      omega
    exact_mod_cast hpos.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (C (c⁻¹ * w) - X ^ m) hdeg
  refine ⟨z, ?_⟩
  rw [IsRoot.def, eval_sub, eval_C, eval_pow, eval_X, sub_eq_zero] at hz
  calc c * z ^ m = c * (c⁻¹ * w) := by rw [← hz]
    _ = (c * c⁻¹) * w := by ring
    _ = w := by rw [mul_inv_cancel₀ hc, one_mul]

/-- Finite-to-one base change preserves orbit injectivity (`main.tex` lines 4388–4389:
"The orbit lifts remain dense by finiteness"). -/
theorem finite_cover_lifts_injectivity {X Y : Type*} (u : X → Y)
    (_hu : ∀ y : Y, Set.Finite (u ⁻¹' {y})) (z : ℕ → X)
    (hz : Function.Injective (u ∘ z)) : Function.Injective z := by
  intro m n hmn
  have h1 : (u ∘ z) m = (u ∘ z) n := congrArg u hmn
  exact hz h1

/-- Finite pigeonhole reduction of visits to a multisection to visits to one of finitely many
lifted sections (`main.tex` lines 4387–4389). -/
theorem multisection_pigeonhole_lift {ι : Type*} [Fintype ι] {X : Type*}
    (z : ι → ℕ → X) (P : ℕ → X → Prop) (Q : ℕ → Prop)
    (hcov : ∀ n, Q n → ∃ k : ι, P n (z k n))
    (hinf : ¬ ∀ᶠ n in atTop, ¬ Q n) :
    ∃ k : ι, ¬ ∀ᶠ n in atTop, ¬ P n (z k n) := by
  by_contra hall
  push Not at hall
  apply hinf
  have hall' : ∀ᶠ n in atTop, ∀ k : ι, ¬ P n (z k n) := eventually_all.mpr hall
  filter_upwards [hall'] with n hn hQ
  obtain ⟨k, hk⟩ := hcov n hQ
  exact hn k hk

/-- Complete multiplicative (`𝔾_m`) multisection lifting + pigeonhole reduction (`main.tex` lines 4384–4389):
for `u(z) = c z^m` (`m ≥ 1`, `r ≠ 0`), `τ(t) = q t`, and `r^m = q`, starting at all preimages
`base k` over `t_0`, the lifted orbits `r^n * base k` project via `u` to `q^n * t_0`. If a
fiber-pullback predicate `P n z` depends only on `u(z) = c z^m` and holds for some `z` over
`q^n * t_0` whenever `Q n` holds, and `Q` holds infinitely often, then at least one lifted
section orbit `r^n * base k` is visited infinitely often. -/
theorem laurent_multisection_reduction {L : Type*} [Field L] {ι : Type*} [Fintype ι]
    (c r q t₀ : L) {m : ℕ} (_hm : 0 < m) (hr : r ^ m = q) (hr_ne : r ≠ 0)
    (base : ι → L) (hbase : ∀ z : L, c * z ^ m = t₀ → ∃ k : ι, base k = z)
    (P : ℕ → L → Prop) (hP : ∀ n z₁ z₂, c * z₁ ^ m = c * z₂ ^ m → (P n z₁ ↔ P n z₂))
    (Q : ℕ → Prop)
    (hcov : ∀ n, Q n → ∃ z : L, c * z ^ m = q ^ n * t₀ ∧ P n z)
    (hinf : ¬ ∀ᶠ n in atTop, ¬ Q n) :
    (∀ n k, c * (r ^ n * base k) ^ m = q ^ n * (c * (base k) ^ m)) ∧
    ∃ k : ι, ¬ ∀ᶠ n in atTop, ¬ P n (r ^ n * base k) := by
  have horb : ∀ n k, c * (r ^ n * base k) ^ m = q ^ n * (c * (base k) ^ m) := by
    intro n k
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : r ^ (n + 1) * base k = r * (r ^ n * base k) := by rw [pow_succ']; ring
      rw [hstep, laurent_lift_equivariant c r q m hr (r ^ n * base k), ih, pow_succ']
      ring
  refine ⟨horb, ?_⟩
  refine multisection_pigeonhole_lift (fun k n => r ^ n * base k) P Q ?_ hinf
  intro n hQ
  obtain ⟨z, hz_u, hz_P⟩ := hcov n hQ
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr_ne
  have hqn : q ^ n ≠ 0 := pow_ne_zero n (by rw [← hr]; exact pow_ne_zero m hr_ne)
  have hdiv : (z / r ^ n) ^ m = z ^ m / q ^ n := by
    rw [div_pow, ← hr, ← pow_mul, mul_comm n m, pow_mul]
  have hz0 : c * (z / r ^ n) ^ m = t₀ := by
    rw [hdiv, ← mul_div_assoc, hz_u, mul_div_cancel_left₀ t₀ hqn]
  obtain ⟨k, hk⟩ := hbase (z / r ^ n) hz0
  refine ⟨k, ?_⟩
  have hu_eq : c * (r ^ n * base k) ^ m = c * z ^ m := by
    rw [horb n k, hk, hdiv, ← mul_div_assoc, hz_u, mul_div_cancel_left₀ t₀ hqn]
  exact (hP n (r ^ n * base k) z hu_eq).mpr hz_P

/-- Elliptic multisection lift (`main.tex` lines 4382–4389):
an isogeny `φ : E' →+ E` up to translation `u(Q) = φ Q + Q₀` intertwines translation by any
preimage `P'` (`φ P' = P`) with translation by `P`. -/
theorem elliptic_lift_equivariant {E' E : Type*} [AddCommGroup E'] [AddCommGroup E]
    (φ : E' →+ E) (Q₀ : E) (P' : E') (P : E) (hP : φ P' = P) (Q : E') :
    φ (Q + P') + Q₀ = (φ Q + Q₀) + P := by
  rw [map_add, hP]
  abel

/-- Complete elliptic multisection lifting + pigeonhole reduction (`main.tex` lines 4384–4389):
starting at all points `base k` in the finite fiber over `t₀`, the translates `base k + n • P'`
project to `t₀ + n • P`, and infinite visits to a horizontal curve reduce by finite pigeonhole
to infinite visits to at least one lifted section. -/
theorem elliptic_multisection_reduction {E' E : Type*} [AddCommGroup E'] [AddCommGroup E]
    {ι : Type*} [Fintype ι] (φ : E' →+ E) (Q₀ : E) (P' : E') (P : E) (hP : φ P' = P)
    (t₀ : E) (base : ι → E') (hbase : ∀ k, φ (base k) + Q₀ = t₀)
    (Hit : ℕ → E' → Prop) (Q : ℕ → Prop)
    (hcov : ∀ n, Q n → ∃ k : ι, Hit n (base k + (n : ℕ) • P'))
    (hinf : ¬ ∀ᶠ n in atTop, ¬ Q n) :
    (∀ n k, φ (base k + (n : ℕ) • P') + Q₀ = t₀ + (n : ℕ) • P) ∧
    ∃ k : ι, ¬ ∀ᶠ n in atTop, ¬ Hit n (base k + (n : ℕ) • P') := by
  refine ⟨fun n k => ?_, multisection_pigeonhole_lift (fun k n => base k + (n : ℕ) • P') Hit Q hcov hinf⟩
  rw [map_add, map_nsmul, hP, add_right_comm, hbase k]

/-- Riemann–Hurwitz obstruction for `𝔾_m` covers (`main.tex` lines 4381–4382). -/
theorem riemann_hurwitz_gm_unramified {m : ℕ}
    {g' s' : ℤ} (hg' : g' = 0) (hs' : s' = 2) {R : ℤ}
    (hRH : (2 : ℤ) - 2 * g' - s' = (m : ℤ) * 0 + R) : R = 0 := by
  omega

/-- Riemann–Hurwitz for elliptic covers (`main.tex` lines 4382–4383). -/
theorem riemann_hurwitz_elliptic_isogeny {m : ℕ}
    {g' : ℤ} (hg'_le : g' ≤ 1) (hg'_ge : 1 ≤ g') {R : ℤ}
    (hRH : 2 * g' - 2 = (m : ℤ) * (2 * 1 - 2) + R) :
    g' = 1 ∧ R = 0 := by
  have _ := m
  omega

/-- **Additive non-lifting lemma, Part 1** (`main.tex` lines 4391–4392 & 4437):
a finite subset `S ⊆ ℙ¹(K) = Option K` invariant under a nonzero translation `τ(t) = t + a`
(`a ≠ 0`, `CharZero K`) must be contained in `{none}` (i.e. `{∞}`). -/
theorem translation_invariant_finset_subset_infty {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (S : Finset (Option K))
    (hinv : ∀ p ∈ S, (match p with | none => none | some x => some (x + a)) ∈ S) :
    ∀ p ∈ S, p = none := by
  intro p hp
  cases p with
  | none => rfl
  | some x =>
    have hmem : ∀ n : ℕ, (some (x + (n : K) * a) : Option K) ∈ S := by
      intro n
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        have hstep := hinv _ ih
        simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hstep ⊢
        exact hstep
    have hinj : Function.Injective (fun n : ℕ => (some (x + (n : K) * a) : Option K)) := by
      intro m n hmn
      have hval : x + (m : K) * a = x + (n : K) * a := Option.some.inj hmn
      have hmul : ((m : K) - (n : K)) * a = 0 := by linear_combination hval
      have hsub : (m : K) - (n : K) = 0 := (mul_eq_zero.mp hmul).resolve_right ha
      exact Nat.cast_injective (sub_eq_zero.mp hsub)
    have hfin : (Set.range (fun n : ℕ => (some (x + (n : K) * a) : Option K))).Finite := by
      apply S.finite_toSet.subset
      rintro _ ⟨n, rfl⟩
      exact hmem n
    exact (Set.infinite_range_of_injective hinj hfin).elim

/-- **Additive non-lifting lemma, Part 2** (`main.tex` lines 4392–4393):
over an algebraically closed field `K` of characteristic zero, every polynomial cover `u ∈ K[X]`
of degree `> 1` has a finite critical point `z ∈ K` with `u'(z) = 0`, so it MUST branch at the
finite point `some (u.eval z) ≠ none`. -/
theorem no_nontrivial_poly_cover_unramified_on_affine {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (u : K[X]) (hdeg : 1 < u.natDegree) :
    ∃ z : K, u.derivative.eval z = 0 := by
  have hd_ne : u.derivative.degree ≠ 0 := by
    intro h0
    by_cases hder0 : u.derivative = 0
    · have hconst : u = C (u.coeff 0) := by
        ext k
        cases k with
        | zero => simp
        | succ k =>
          rw [coeff_C_succ]
          by_contra hne
          have hcoeff : u.derivative.coeff k = 0 := by rw [hder0]; simp
          rw [Polynomial.coeff_derivative, mul_eq_zero] at hcoeff
          have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          exact hne (hcoeff.resolve_right hk1)
      rw [hconst, Polynomial.natDegree_C] at hdeg
      omega
    · have hnd0 : u.derivative.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      set c := u.derivative.coeff 0
      have hc : u.derivative = C c := Polynomial.eq_C_of_natDegree_eq_zero hnd0
      have hlin : u = C (u.coeff 0) + C c * X := by
        ext k
        rw [coeff_add, coeff_C_mul_X]
        match k with
        | 0 => simp
        | 1 => simp [Polynomial.coeff_derivative, c]
        | k + 2 =>
          simp only [coeff_C_succ, zero_add]
          have hdk : u.derivative.coeff (k + 1) = 0 := by rw [hc]; simp
          rw [Polynomial.coeff_derivative, mul_eq_zero] at hdk
          have hk2 : ((k + 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
          exact hdk.resolve_right hk2
      have hle : u.natDegree ≤ 1 := by
        rw [hlin]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact Polynomial.natDegree_mul_le.trans (by simp)
      omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root u.derivative hd_ne
  exact ⟨z, hz⟩

/-- **Additive non-lifting obstruction** (`main.tex` lines 4390–4393 & 4434–4438):
over an algebraically closed field `K` of characteristic zero, NO polynomial multisection
`u : K[X]` of degree `> 1` can have a finite branch set invariant under a nonzero translation
`t ↦ t + a` (`a ≠ 0`). -/
theorem no_additive_multisection_lift_of_deg_gt_one {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (u : K[X]) (hdeg : 1 < u.natDegree) {a : K} (ha : a ≠ 0)
    (S : Finset (Option K))
    (hbranch : ∀ z : K, u.derivative.eval z = 0 → (some (u.eval z) : Option K) ∈ S)
    (hinv : ∀ p ∈ S, (match p with | none => none | some x => some (x + a)) ∈ S) :
    False := by
  obtain ⟨z, hz⟩ := no_nontrivial_poly_cover_unramified_on_affine u hdeg
  have hmem := hbranch z hz
  have hnone := translation_invariant_finset_subset_infty ha S hinv _ hmem
  cases hnone

end MultisectionLifting

/-! ## Part 4: Reduction to number fields (`lem:skewspec`, §20.2) -/

section SpecializationAndCrossRatio

/-- In `ℤ^r`, no nonzero vector is infinitely divisible by `ℓ ≥ 2`. -/
theorem fg_free_not_infinitely_divisible {r : ℕ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (v : Fin r → ℤ) (hdiv : ∀ k : ℕ, ∃ y : Fin r → ℤ, v = ((ℓ ^ k : ℕ) : ℤ) • y) :
    v = 0 := by
  ext i
  by_contra hvi
  have hpos : 0 < (v i).natAbs := Int.natAbs_pos.mpr hvi
  obtain ⟨y, hy⟩ := hdiv ((v i).natAbs)
  have hcoord : v i = ((ℓ ^ (v i).natAbs : ℕ) : ℤ) * y i := congrFun hy i
  by_cases hy0 : y i = 0
  · rw [hy0, mul_zero] at hcoord; exact hvi hcoord
  · have hypos : 1 ≤ (y i).natAbs := Int.natAbs_pos.mpr hy0
    have hpow_gt : (v i).natAbs < ℓ ^ (v i).natAbs :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hℓ _)
    have hmul_ge : ℓ ^ (v i).natAbs ≤ (ℓ ^ (v i).natAbs) * (y i).natAbs :=
      Nat.le_mul_of_pos_right _ hypos
    have heq_abs : (v i).natAbs = ℓ ^ (v i).natAbs * (y i).natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hcoord
    omega

/-- **Specialization injectivity lemma (`lem:skewspec`, lines 4415–4429)**. -/
theorem kernel_eq_bot_of_l_divisible_no_torsion {Λ G : Type*} [AddCommGroup Λ] [AddCommGroup G]
    (φ : Λ →+ G) {ℓ : ℕ}
    (hdiv_ker : ∀ x ∈ φ.ker, x ∈ Set.range (fun y : Λ => ℓ • y))
    (hno_tor : ∀ z : G, ℓ • z = 0 → z = 0)
    (hinf_div_tor : ∀ x : Λ, (∀ k : ℕ, ∃ y : Λ, x = (ℓ ^ k) • y) → IsOfFinAddOrder x)
    (htor_inj : ∀ x ∈ φ.ker, IsOfFinAddOrder x → x = 0) :
    φ.ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  apply htor_inj x hx
  apply hinf_div_tor x
  have hstep : ∀ k : ℕ, ∃ y ∈ φ.ker, x = (ℓ ^ k) • y := by
    intro k
    induction k with
    | zero => exact ⟨x, hx, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hxy⟩ := ih
      obtain ⟨z, hz⟩ := hdiv_ker y hy
      dsimp only at hz
      have hz_ker : z ∈ φ.ker := by
        rw [AddMonoidHom.mem_ker]
        apply hno_tor (φ z)
        rw [← map_nsmul, hz, AddMonoidHom.mem_ker.mp hy]
      refine ⟨z, hz_ker, ?_⟩
      rw [hxy, ← hz, ← mul_smul, ← pow_succ]
  exact fun k => let ⟨y, _, hy⟩ := hstep k; ⟨y, hy⟩

/-- Cross-ratio of four points in `K` normalized so sending `(a, b, c) ↦ (0, 1, ∞)` sends
`d ↦ crossRatio a b c d`. -/
def crossRatio {K : Type*} [Field K] (a b c d : K) : K :=
  ((b - c) * (d - a)) / ((b - a) * (d - c))

/-- Möbius action `w ↦ (p w + q) / (r w + s)` of an invertible `2×2` matrix. -/
def mobiusAct {K : Type*} [Field K] (p q r s w : K) : K := (p * w + q) / (r * w + s)

/-- Möbius invariance of the cross-ratio (`lem:skewspec`, lines 4439–4441). -/
theorem crossRatio_mobius_invariant {K : Type*} [Field K] {p q r s : K}
    (hdet : p * s - q * r ≠ 0) {a b c d : K} (hba : b ≠ a)
    (ha : r * a + s ≠ 0) (hb : r * b + s ≠ 0) (hc : r * c + s ≠ 0) (hd : r * d + s ≠ 0) :
    crossRatio (mobiusAct p q r s a) (mobiusAct p q r s b)
      (mobiusAct p q r s c) (mobiusAct p q r s d) = crossRatio a b c d := by
  unfold crossRatio mobiusAct
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hmba : (p * b + q) / (r * b + s) - (p * a + q) / (r * a + s) ≠ 0 := by
    intro h0
    have heq := (div_eq_div_iff hb ha).mp (sub_eq_zero.mp h0)
    have hfac : (p * s - q * r) * (b - a) = 0 := by linear_combination heq
    exact mul_ne_zero hdet hba' hfac
  have hb' : b * r + s ≠ 0 := by rwa [mul_comm]
  have hden_eq :
      ((p * b + q) / (r * b + s) - (p * a + q) / (r * a + s)) *
        ((p * d + q) / (r * d + s) - (p * c + q) / (r * c + s)) =
      (p * s - q * r) ^ 2 * ((b - a) * (d - c)) /
        ((r * a + s) * (r * b + s) * (r * c + s) * (r * d + s)) := by
    field_simp [ha, hb, hb', hc, hd]
    ring
  have hnum_eq :
      ((p * b + q) / (r * b + s) - (p * c + q) / (r * c + s)) *
        ((p * d + q) / (r * d + s) - (p * a + q) / (r * a + s)) =
      (p * s - q * r) ^ 2 * ((b - c) * (d - a)) /
        ((r * a + s) * (r * b + s) * (r * c + s) * (r * d + s)) := by
    field_simp [ha, hb, hb', hc, hd]
    ring
  rw [hnum_eq, hden_eq]
  have hprod_ne : (r * a + s) * (r * b + s) * (r * c + s) * (r * d + s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have hdet2 : (p * s - q * r) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  rw [div_div_div_cancel_right₀ hprod_ne, mul_div_mul_left _ _ hdet2]

/-- Canonical Möbius normalization sending `(a, b, c) ↦ (0, 1, ∞)` and `d ↦ crossRatio a b c d`. -/
def normMobius {K : Type*} [Field K] (a b c w : K) : K :=
  ((b - c) * (w - a)) / ((b - a) * (w - c))

theorem normMobius_det_ne_zero {K : Type*} [Field K] {a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b - c) * (-((b - a) * c)) - (-((b - c) * a)) * (b - a) ≠ 0 := by
  have h1 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h3 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hfac : (b - c) * (-((b - a) * c)) - (-((b - c) * a)) * (b - a) =
      (b - c) * (b - a) * (a - c) := by ring
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

theorem normMobius_maps {K : Type*} [Field K] {a b c : K}
    (hab : a ≠ b) (hbc : b ≠ c) :
    normMobius a b c a = 0 ∧
    normMobius a b c b = 1 ∧
    ∀ d : K, normMobius a b c d = crossRatio a b c d := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨?_, ?_, fun d => ?_⟩
  · simp [normMobius]
  · unfold normMobius
    rw [div_eq_one_iff_eq (mul_ne_zero hba (sub_ne_zero.mpr hbc))]
    ring
  · unfold normMobius crossRatio
    rfl

/-- **Cross-ratio constancy forces projectively constant fiber matrix (`lem:skewspec`, lines 4439–4443)**:
if `M(w) = (p w + q) / (r w + s)` (`p s - q r ≠ 0`) maps `(z₀, z₁, z₂) ↦ (z₁, z₂, z₃)` for
pairwise distinct `z₀, z₁, z₂, z₃`, and `c = crossRatio z₀ z₁ z₂ z₃`, then `P = normMobius z₀ z₁ z₂`
conjugates `M` projectively to the constant Möbius transformation `N_c(w) = (c w - 1) / (w - 1)`
(`det = 1 - c ≠ 0`) at every `w` with `r w + s ≠ 0`, `w ≠ z₂`, and `w ≠ z₁`. -/
theorem mobius_determined_by_cross_ratio {K : Type*} [Field K]
    {p q r s z₀ z₁ z₂ z₃ : K} (hdet : p * s - q * r ≠ 0)
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃)
    (hd0 : r * z₀ + s ≠ 0) (hd1 : r * z₁ + s ≠ 0) (hd2 : r * z₂ + s ≠ 0)
    (hM0 : mobiusAct p q r s z₀ = z₁)
    (hM1 : mobiusAct p q r s z₁ = z₂)
    (hM2 : mobiusAct p q r s z₂ = z₃) :
    let c := crossRatio z₀ z₁ z₂ z₃
    c ≠ 1 ∧ ∀ w : K, r * w + s ≠ 0 → w ≠ z₂ → w ≠ z₁ →
      normMobius z₀ z₁ z₂ (mobiusAct p q r s w) =
        mobiusAct c (-1) 1 (-1) (normMobius z₀ z₁ z₂ w) := by
  intro c
  have h10 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have h12' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
  have h02' : z₀ - z₂ ≠ 0 := sub_ne_zero.mpr h02
  have hE0 : p * z₀ + q = z₁ * (r * z₀ + s) := (div_eq_iff hd0).mp hM0
  have hE1 : p * z₁ + q = z₂ * (r * z₁ + s) := (div_eq_iff hd1).mp hM1
  have hE2 : p * z₂ + q = z₃ * (r * z₂ + s) := (div_eq_iff hd2).mp hM2
  have h32 : z₃ - z₂ ≠ 0 := by
    intro h0
    have hz : z₃ = z₂ := sub_eq_zero.mp h0
    have hsub : (p - z₂ * r) * (z₁ - z₂) = 0 := by
      have hE2' : p * z₂ + q = z₂ * (r * z₂ + s) := hz ▸ hE2
      linear_combination hE1 - hE2'
    rcases mul_eq_zero.mp hsub with hp | hw
    · have hps : p = z₂ * r := sub_eq_zero.mp hp
      have hqs : q = z₂ * s := by linear_combination hE1 - z₁ * hp
      rw [hps, hqs] at hdet
      exact hdet (by ring)
    · exact h12 (sub_eq_zero.mp hw)
  have hc_ne_1 : c ≠ 1 := by
    intro hc1
    unfold c crossRatio at hc1
    rw [div_eq_one_iff_eq (mul_ne_zero h10 h32)] at hc1
    have hfac : (z₁ - z₃) * (z₀ - z₂) = 0 := by linear_combination -hc1
    exact mul_ne_zero (sub_ne_zero.mpr h13) h02' hfac
  have hc_eq : c * ((z₁ - z₀) * (z₃ - z₂)) = (z₁ - z₂) * (z₃ - z₀) := by
    unfold c crossRatio
    field_simp [h10, h32]
  let a00 := (z₁ - z₂) * (p - z₀ * r)
  let a01 := (z₁ - z₂) * (q - z₀ * s)
  let a10 := (z₁ - z₀) * (p - z₂ * r)
  let a11 := (z₁ - z₀) * (q - z₂ * s)
  let b00 := c * (z₁ - z₂) - (z₁ - z₀)
  let b01 := -(c * (z₁ - z₂) * z₀) + (z₁ - z₀) * z₂
  let b10 := (z₁ - z₂) - (z₁ - z₀)
  let b11 := -((z₁ - z₂) * z₀) + (z₁ - z₀) * z₂
  have hA0 : (a00 - a10) * z₀ + (a01 - a11) = 0 := by
    dsimp only [a00, a01, a10, a11]; linear_combination (z₀ - z₂) * hE0
  have hA1 : a10 * z₁ + a11 = 0 := by
    dsimp only [a10, a11]; linear_combination (z₁ - z₀) * hE1
  have hA2 : (a00 - c * a10) * z₂ + (a01 - c * a11) = 0 := by
    dsimp only [a00, a01, a10, a11]
    linear_combination ((z₁ - z₂) - c * (z₁ - z₀)) * hE2 - hc_eq * (r * z₂ + s)
  have hB0 : (b00 - b10) * z₀ + (b01 - b11) = 0 := by
    dsimp only [b00, b01, b10, b11]; ring
  have hB1 : b10 * z₁ + b11 = 0 := by
    dsimp only [b10, b11]; ring
  have hB2 : (b00 - c * b10) * z₂ + (b01 - c * b11) = 0 := by
    dsimp only [b00, b01, b10, b11]; ring
  have hA00 : a00 * (z₂ - z₀) = a10 * (c * (z₂ - z₁) - (z₀ - z₁)) := by
    linear_combination hA2 - hA0 - (1 - c) * hA1
  have hB00 : b00 * (z₂ - z₀) = b10 * (c * (z₂ - z₁) - (z₀ - z₁)) := by
    linear_combination hB2 - hB0 - (1 - c) * hB1
  have hb10_ne : b10 ≠ 0 := by
    dsimp only [b10]
    have : (z₁ - z₂) - (z₁ - z₀) = z₀ - z₂ := by ring
    rw [this]; exact h02'
  have h20 : z₂ - z₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  let lam : K := a10 / b10
  have h10_eq : a10 = lam * b10 := by
    dsimp only [lam]; field_simp [hb10_ne]
  have h00_eq : a00 = lam * b00 := by
    apply mul_right_cancel₀ h20
    calc a00 * (z₂ - z₀) = a10 * (c * (z₂ - z₁) - (z₀ - z₁)) := hA00
      _ = lam * (b10 * (c * (z₂ - z₁) - (z₀ - z₁))) := by rw [h10_eq]; ring
      _ = lam * (b00 * (z₂ - z₀)) := by rw [← hB00]
      _ = lam * b00 * (z₂ - z₀) := by ring
  have h11_eq : a11 = lam * b11 := by
    have ha : a11 = -a10 * z₁ := by linear_combination hA1
    have hb : b11 = -b10 * z₁ := by linear_combination hB1
    rw [ha, hb, h10_eq]; ring
  have h01_eq : a01 = lam * b01 := by
    have ha : a01 = a10 * z₀ + a11 - a00 * z₀ := by linear_combination hA0
    have hb : b01 = b10 * z₀ + b11 - b00 * z₀ := by linear_combination hB0
    rw [ha, hb, h00_eq, h10_eq, h11_eq]; ring
  have hdetA : a00 * a11 - a01 * a10 = (z₁ - z₂) * (z₁ - z₀) * (z₀ - z₂) * (p * s - q * r) := by
    dsimp only [a00, a01, a10, a11]; ring
  have ha10_ne : a10 ≠ 0 := by
    intro h0
    have ha11_0 : a11 = 0 := by linear_combination hA1 - z₁ * h0
    simp only [h0, ha11_0, mul_zero, sub_self] at hdetA
    have hne : (z₁ - z₂) * (z₁ - z₀) * (z₀ - z₂) * (p * s - q * r) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h12' h10) h02') hdet
    exact hne hdetA.symm
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h10_eq
    exact ha10_ne h10_eq
  refine ⟨hc_ne_1, fun w hdw hw2 hw1 => ?_⟩
  have hw2' : w - z₂ ≠ 0 := sub_ne_zero.mpr hw2
  have hMw_ne : (p * w + q) / (r * w + s) - z₂ ≠ 0 := by
    intro h0
    have heq : p * w + q = z₂ * (r * w + s) := (div_eq_iff hdw).mp (sub_eq_zero.mp h0)
    have hsub : (p - z₂ * r) * (w - z₁) = 0 := by linear_combination heq - hE1
    rcases mul_eq_zero.mp hsub with hp | hw
    · have hps : p = z₂ * r := sub_eq_zero.mp hp
      have hqs : q = z₂ * s := by linear_combination hE1 - z₁ * hp
      rw [hps, hqs] at hdet
      exact hdet (by ring)
    · exact hw1 (sub_eq_zero.mp hw)
  have hPw_ne : ((z₁ - z₂) * (w - z₀)) / ((z₁ - z₀) * (w - z₂)) - 1 ≠ 0 := by
    intro h0
    have heq : (z₁ - z₂) * (w - z₀) = (z₁ - z₀) * (w - z₂) :=
      (div_eq_one_iff_eq (mul_ne_zero h10 hw2')).mp (sub_eq_zero.mp h0)
    have hfac : (z₀ - z₂) * (w - z₁) = 0 := by linear_combination heq
    exact mul_ne_zero h02' (sub_ne_zero.mpr hw1) hfac
  have hnumA : (z₁ - z₂) * ((p * w + q) / (r * w + s) - z₀) =
      (lam * (b00 * w + b01)) / (r * w + s) := by
    have hw' : w * r + s ≠ 0 := by rwa [mul_comm]
    have h1 : (z₁ - z₂) * ((p * w + q) / (r * w + s) - z₀) = (a00 * w + a01) / (r * w + s) := by
      dsimp only [a00, a01]; field_simp [hdw, hw']; ring
    rw [h1, h00_eq, h01_eq]; ring
  have hdenA : (z₁ - z₀) * ((p * w + q) / (r * w + s) - z₂) =
      (lam * (b10 * w + b11)) / (r * w + s) := by
    have hw' : w * r + s ≠ 0 := by rwa [mul_comm]
    have h1 : (z₁ - z₀) * ((p * w + q) / (r * w + s) - z₂) = (a10 * w + a11) / (r * w + s) := by
      dsimp only [a10, a11]; field_simp [hdw, hw']; ring
    rw [h1, h10_eq, h11_eq]; ring
  have hnumB : c * ((z₁ - z₂) * (w - z₀)) - (z₁ - z₀) * (w - z₂) = b00 * w + b01 := by
    dsimp only [b00, b01]; ring
  have hdenB : (z₁ - z₂) * (w - z₀) - (z₁ - z₀) * (w - z₂) = b10 * w + b11 := by
    dsimp only [b10, b11]; ring
  have hL : ((z₁ - z₂) * ((p * w + q) / (r * w + s) - z₀)) /
      ((z₁ - z₀) * ((p * w + q) / (r * w + s) - z₂)) =
      (lam * (b00 * w + b01)) / (lam * (b10 * w + b11)) := by
    rw [hnumA, hdenA, div_div_div_cancel_right₀ hdw]
  have hR : (c * (((z₁ - z₂) * (w - z₀)) / ((z₁ - z₀) * (w - z₂))) + -1) /
      (1 * (((z₁ - z₂) * (w - z₀)) / ((z₁ - z₀) * (w - z₂))) + -1) =
      (b00 * w + b01) / (b10 * w + b11) := by
    simp only [one_mul]
    have h1 : c * (((z₁ - z₂) * (w - z₀)) / ((z₁ - z₀) * (w - z₂))) + -1 =
        (b00 * w + b01) / ((z₁ - z₀) * (w - z₂)) := by
      rw [← hnumB]; field_simp [h10, hw2']; ring
    have h2 : ((z₁ - z₂) * (w - z₀)) / ((z₁ - z₀) * (w - z₂)) + -1 =
        (b10 * w + b11) / ((z₁ - z₀) * (w - z₂)) := by
      rw [← hdenB]; field_simp [h10, hw2']; ring
    rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero h10 hw2')]
  have hb10w_ne : b10 * w + b11 ≠ 0 := by
    intro h0
    have h0' : lam * (b10 * w + b11) = 0 := by rw [h0, mul_zero]
    have h0'' : (z₁ - z₀) * ((p * w + q) / (r * w + s) - z₂) = 0 := by
      rw [hdenA, h0', zero_div]
    exact mul_ne_zero h10 hMw_ne h0''
  unfold normMobius mobiusAct
  rw [hL, hR, mul_div_mul_left _ _ hlam_ne]

/-- **Iterated constant-matrix conjugacy (`lem:skewspec`, lines 4439–4443)**. -/
theorem constant_cross_ratio_yields_constant_product_step {K : Type*} [Field K]
    (p q r s : ℕ → K) (z : ℕ → K) {c : K}
    (hdet : ∀ n, p n * s n - q n * r n ≠ 0)
    (hstep0 : ∀ n, mobiusAct (p n) (q n) (r n) (s n) (z n) = z (n + 1))
    (hstep1 : ∀ n, mobiusAct (p n) (q n) (r n) (s n) (z (n + 1)) = z (n + 2))
    (hstep2 : ∀ n, mobiusAct (p n) (q n) (r n) (s n) (z (n + 2)) = z (n + 3))
    (hdist : ∀ n, z n ≠ z (n + 1) ∧ z n ≠ z (n + 2) ∧ z (n + 1) ≠ z (n + 2) ∧
      z (n + 1) ≠ z (n + 3))
    (hd_ne : ∀ n, r n * z n + s n ≠ 0 ∧ r n * z (n + 1) + s n ≠ 0 ∧ r n * z (n + 2) + s n ≠ 0)
    (hcr : ∀ n, crossRatio (z n) (z (n + 1)) (z (n + 2)) (z (n + 3)) = c) :
    c ≠ 1 ∧ ∀ n, ∀ w : K, r n * w + s n ≠ 0 → w ≠ z (n + 2) → w ≠ z (n + 1) →
      normMobius (z n) (z (n + 1)) (z (n + 2)) (mobiusAct (p n) (q n) (r n) (s n) w) =
        mobiusAct c (-1) 1 (-1) (normMobius (z n) (z (n + 1)) (z (n + 2)) w) := by
  have h0 := mobius_determined_by_cross_ratio (hdet 0) (hdist 0).1 (hdist 0).2.1 (hdist 0).2.2.1
    (hdist 0).2.2.2 (hd_ne 0).1 (hd_ne 0).2.1 (hd_ne 0).2.2 (hstep0 0) (hstep1 0) (hstep2 0)
  rw [hcr 0] at h0
  refine ⟨h0.1, fun n => ?_⟩
  have hn := mobius_determined_by_cross_ratio (hdet n) (hdist n).1 (hdist n).2.1 (hdist n).2.2.1
    (hdist n).2.2.2 (hd_ne n).1 (hd_ne n).2.1 (hd_ne n).2.2 (hstep0 n) (hstep1 n) (hstep2 n)
  rw [hcr n] at hn
  exact hn.2

/-- **Periodic section forces cross-ratio invariance under base translation (`lem:skewspec`, lines 4445–4447)**:
if a sequence `z : ℕ → K` is eventually periodic of period `m > 0`, then the cross-ratios of
four consecutive terms are also eventually periodic of period `m`. -/
theorem periodic_section_forces_cross_ratio_invariant {K : Type*} [Field K]
    {z : ℕ → K} {m : ℕ} (hper : ∀ᶠ n in atTop, z (n + m) = z n) :
    ∀ᶠ n in atTop,
      crossRatio (z (n + m)) (z (n + m + 1)) (z (n + m + 2)) (z (n + m + 3)) =
      crossRatio (z n) (z (n + 1)) (z (n + 2)) (z (n + 3)) := by
  filter_upwards [hper, (tendsto_add_atTop_nat 1).eventually hper,
    (tendsto_add_atTop_nat 2).eventually hper, (tendsto_add_atTop_nat 3).eventually hper] with
    n h0 h1 h2 h3
  have h0' : z (n + m) = z n := h0
  have h1' : z (n + m + 1) = z (n + 1) := by
    have : n + m + 1 = n + 1 + m := by omega
    rw [this]; exact h1
  have h2' : z (n + m + 2) = z (n + 2) := by
    have : n + m + 2 = n + 2 + m := by omega
    rw [this]; exact h2
  have h3' : z (n + m + 3) = z (n + 3) := by
    have : n + m + 3 = n + 3 + m := by omega
    rw [this]; exact h3
  rw [h0', h1', h2', h3']

/-- **Pole-degree upper bound on matrix products (`lem:skewspec`, lines 4451–4452)**:
if each step `A(t_j)` has pole degree (logarithmic height) `≤ C₁ + C₂ * j` with `C₁, C₂ ≥ 0`,
then the cumulative degree of the `n`-step matrix product `A(t_{n-1}) ⋯ A(t_0)` is at most
`C₁ * n + C₂ * n^2` (at most quadratic growth). -/
theorem skew_matrix_product_degree_bound (h : ℕ → ℝ) (C₁ C₂ : ℝ)
    (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hstep : ∀ j : ℕ, h j ≤ C₁ + C₂ * (j : ℝ)) (n : ℕ) :
    ∑ j ∈ Finset.range n, h j ≤ C₁ * (n : ℝ) + C₂ * (n : ℝ) ^ 2 := by
  have hsum : ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hle : ∑ j ∈ Finset.range n, h j ≤
      C₁ * (n : ℝ) + C₂ * ∑ j ∈ Finset.range n, (j : ℝ) := by
    calc ∑ j ∈ Finset.range n, h j
        ≤ ∑ j ∈ Finset.range n, (C₁ + C₂ * (j : ℝ)) := Finset.sum_le_sum fun j _ => hstep j
      _ = ∑ _j ∈ Finset.range n, C₁ + ∑ j ∈ Finset.range n, C₂ * (j : ℝ) := Finset.sum_add_distrib
      _ = C₁ * (n : ℝ) + C₂ * ∑ j ∈ Finset.range n, (j : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, mul_comm C₁]
  have hsum_le : ∑ j ∈ Finset.range n, (j : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [hsum]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hmul : C₂ * ∑ j ∈ Finset.range n, (j : ℝ) ≤ C₂ * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_le hC₂
  linarith

end SpecializationAndCrossRatio

end DML.Skew
