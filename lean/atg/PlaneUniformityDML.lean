import PlaneAlternatives
import PlaneMarkedAlternatives
import PlaneReturnObstruction
import PlaneField
import PlaneOrderUniform
import PlaneUniformChain
import QuadraticUniform
import QuadraticOriginal
import LineField
import ChartReturn
import ProjectiveDML
import PCFSurfaceDML

/-!
# Theorem 1.5 (`th:plane`): Projective Plane DML and Uniformity `(U)`

This module assembles all verified components of Theorem 1.5 (`main.tex` lines 176–187 and §8
lines 1334–1685) over arbitrary characteristic-zero fields `K` on
`DML.ProjectivePlane.space K := Sp K ⨯ PSpace (Fin 3)` with `base K := prod.fst`:

## Unconditional theorems proved here (complete proofs, standard foundations only)

1. **Part 1 (`plane_dml` — DML for endomorphisms of `ℙ²` in every degree)**:
   - `plane_dml_nondominant`: non-dominant endomorphisms satisfy `FieldDML` and `SchemeDML`.
   - `plane_dml_isIso`: isomorphisms of `ℙ²` satisfy `FieldDML` and `SchemeDML`.
   - `plane_dml_degree_one`: degree `1` endomorphisms (`f^* O(1) ≅ O(1)`) satisfy `FieldDML` and `SchemeDML`.
   - `plane_dml_of_pcf`, `plane_dml_of_geomPCF`: PCF / geometrically PCF endomorphisms satisfy
     `FieldDML` and `SchemeDML` (via `PCFSurfaceDML` / Theorem 1.6).
   - `plane_dml_no_exceptional`: endomorphisms with `exceptionalPoints (geometricMap f hf) = ∅`
     satisfy `FieldDML` and `SchemeDML`.
   - `plane_dml_degree_two_no_lines`: degree `2` polarized endomorphisms without totally invariant
     lines over `Kbar` (`NoInvariantLines (geomPlane f hf)`) satisfy `FieldDML` and `SchemeDML`.
   - `plane_dml_invariant_line_disjoint_exceptional`: degree `d > 1` polarized endomorphisms with
     a totally invariant line over `Kbar` disjoint from `exceptionalPoints` satisfy `FieldDML`
     and `SchemeDML`.
   - `plane_dml_no_curve_of_chart_test`: degree `d > 1` polarized endomorphisms with
     `¬ InvariantCurve (geomPlane f hf)` admitting a positive iterate passing `FiniteChartTest`
     at a closed fixed point over `Kbar` satisfy `FieldDML` and `SchemeDML`.
   - `plane_counterexample_obstruction`: unconditional structural obstruction for any hypothetical
     counterexample to Theorem 1.5 Part 1 (re-exporting `plane_marked_alternatives`).
   - `plane_dml_of_eigen_and_affine`: full Theorem 1.5 Part 1 (`FieldDML` and `SchemeDML` for
     every endomorphism `f : space K ⟶ space K` over every char-0 field `K` in every degree)
     reduced cleanly to the exact two remaining geometric inputs `EigenValuationExistence`
     (§8.2 `lem:eigen`, first half) and `AffinePlaneDML` (§8.4 `lem:linepencil` / regular
     degree-`d` non-automorphism affine-plane polynomial maps, where `main.tex` line 1665 cites
     Xie's birational theorem).

2. **Part 2 (`plane_uniform_dml` — Uniformity `(U)` over finitely generated `K / ℚ`)**:
   - `plane_uniform_dml_degree_two`: unconditional `(U)` for degree `2` non-PCF polarized maps
     without invariant curves over `Kbar`.
   - `plane_uniform_dml_no_maximal`: unconditional `(U)` for degree `d > 1` non-PCF polarized
     maps without totally invariant lines when `maximalCycles (geomPlane f hf) d = ∅`.
   - `plane_uniform_dml_full_order`: unconditional `(U)` when every `z ∈ maximalCycles (geomPlane f hf) d`
     has `localIdeal (geomPlane f hf) z 1 ≤ m_z^d`.
   - `plane_uniform_dml_of_pencil`: unconditional `(U)` when `geomPlane f hf` preserves a pencil
     at a closed point and has `NoInvariantLines`.
   - `plane_uniform_dml_of_chart_test`: unconditional `(U)` when `¬ InvariantCurve (geomPlane f hf)`
     and some positive iterate passes `FiniteChartTest` at a closed fixed point over `Kbar`.
   - `plane_uniform_obstruction`: unconditional structural obstruction for any hypothetical
     counterexample to `(U)` for `d ≥ 3`.
   - `plane_uniform_dml_of_eigen`: full Theorem 1.5 Part 2 `(U)` reduced to the **single**
     remaining input `EigenValuationExistence` (§8.2 `lem:eigen`, first half; the `d = 2` case
     is closed unconditionally, so `EigenValuationExistence` is only invoked for `2 < d`).
-/

noncomputable section

namespace DML.ProjectivePlane

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing MvPolynomial Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Extension DML.Graph

attribute [local instance] integral

/-! ## Geometric base change to `space (AlgebraicClosure K)` -/

/-- The canonical isomorphism `space (AlgebraicClosure K) ≅ geom (base K)` induced by
`plane_square (geomBase K)`. -/
private def geomPlaneIso (K : Type) [Field K] :
    space (AlgebraicClosure K) ≅ pullback (base K) (geomBase K) :=
  (plane_square (geomBase K)).isoIsPullback _ _ (.of_hasPullback ..)

private theorem geomPlaneIso_hom_fst {K : Type} [Field K] :
    (geomPlaneIso K).hom ≫ pullback.fst (base K) (geomBase K) = dropPlane (geomBase K) :=
  (plane_square (geomBase K)).isoIsPullback_hom_fst _ _ (.of_hasPullback ..)

private theorem geomPlaneIso_hom_snd {K : Type} [Field K] :
    (geomPlaneIso K).hom ≫ pullback.snd (base K) (geomBase K) = base (AlgebraicClosure K) :=
  (plane_square (geomBase K)).isoIsPullback_hom_snd _ _ (.of_hasPullback ..)

/-- The geometric endomorphism on `space (AlgebraicClosure K)` induced by `f : space K ⟶ space K`. -/
def geomPlane {K : Type} [Field K] (f : space K ⟶ space K) (hf : f ≫ base K = base K) :
    space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K) :=
  (geomPlaneIso K).hom ≫ geometricMap f hf ≫ (geomPlaneIso K).inv

theorem geomPlane_over {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) :
    geomPlane f hf ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K) := by
  rw [← geomPlaneIso_hom_snd (K := K)]
  rw [geomPlane, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Extension.over]

theorem geomPlane_change {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) :
    geomPlane f hf ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f := by
  rw [← geomPlaneIso_hom_fst (K := K)]
  rw [geomPlane, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    (Extension.square (base K) f hf (geomBase K)).w.symm, ← Category.assoc, geomPlaneIso_hom_fst]

private theorem geomPlane_eq_change {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f) :
    geomPlane f hf = g := by
  let e := geomPlaneIso K
  have hfst : e.hom ≫ pullback.fst (base K) (geomBase K) = dropPlane (geomBase K) :=
    geomPlaneIso_hom_fst (K := K)
  have hsnd : e.hom ≫ pullback.snd (base K) (geomBase K) = base (AlgebraicClosure K) :=
    geomPlaneIso_hom_snd (K := K)
  have hge : g ≫ e.hom = e.hom ≫ geometricMap f hf := by
    apply (IsPullback.of_hasPullback (base K) (geomBase K)).hom_ext
    · rw [Category.assoc, Category.assoc, hfst, he,
        (Extension.square (base K) f hf (geomBase K)).w.symm, ← Category.assoc, hfst]
    · rw [Category.assoc, Category.assoc, hsnd, hg, Extension.over, ← hsnd]
  rw [← cancel_mono e.hom, hge, geomPlane]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem geomPlane_finite {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) [IsFinite f] :
    IsFinite (geomPlane f hf) := by
  obtain ⟨g, hg, he, _⟩ := plane_change_map (geomBase K) f hf
  have hsq : IsPullback (dropPlane (geomBase K)) (base (AlgebraicClosure K)) (base K) (geomBase K) :=
    plane_square (geomBase K)
  have : IsFinite g := MorphismProperty.of_isPullback
    (dynamic_square (base K) _ _ _ hsq f hf g hg he) inferInstance
  rwa [geomPlane_eq_change f hf g hg he]

theorem geomPlane_surjective {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    [AlgebraicGeometry.Surjective f] :
    AlgebraicGeometry.Surjective (geomPlane f hf) := by
  obtain ⟨g, hg, he, _⟩ := plane_change_map (geomBase K) f hf
  have hsq : IsPullback (dropPlane (geomBase K)) (base (AlgebraicClosure K)) (base K) (geomBase K) :=
    plane_square (geomBase K)
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback
    (dynamic_square (base K) _ _ _ hsq f hf g hg he) inferInstance
  rwa [geomPlane_eq_change f hf g hg he]

theorem geomPlane_dominant {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) [IsDominant f] :
    IsDominant (geomPlane f hf) := by
  have : AlgebraicGeometry.Surjective f := by
    have : IsProper (f ≫ base K) := by rw [hf]; infer_instance
    have : IsProper f := IsProper.of_comp f (base K)
    exact surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have := geomPlane_surjective f hf
  exact ⟨(geomPlane f hf).surjective.denseRange⟩

theorem geomPlane_polarized {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    ((geomPlane f hf).lineMap (hyperplane (AlgebraicClosure K))).Isomorphic
      (hyperplane (AlgebraicClosure K) ^ d) :=
  change_weight f hp (geomBase K) (geomPlane f hf) (geomPlane_change f hf)

theorem wandering_of_not_isGeomPCF {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hnp : ¬ DML.PCF.IsGeomPCF (base K) f hf) :
    ∃ x ∈ primes (geomPlane f hf),
      Function.Injective (fun n : ℕ => (⇑(geomPlane f hf))^[n] x) := by
  classical
  unfold DML.PCF.IsGeomPCF DML.PCF.IsPCF at hnp
  push Not at hnp
  obtain ⟨x₀, hx₀, hpre⟩ := hnp
  let e : pullback (base K) (geomBase K) ≅ space (AlgebraicClosure K) := (geomPlaneIso K).symm
  have hstep : e.hom ≫ geomPlane f hf = geometricMap f hf ≫ e.hom := by
    simp [geomPlane, e]
  have hhom_inv : e.inv (e.hom x₀) = x₀ :=
    congrArg (fun h : pullback (base K) (geomBase K) ⟶ pullback (base K) (geomBase K) => h x₀)
      e.hom_inv_id
  have hiter (n : ℕ) : (⇑(geomPlane f hf))^[n] (e.hom x₀) = e.hom ((⇑(geometricMap f hf))^[n] x₀) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have h1 := congrArg (fun h : pullback (base K) (geomBase K) ⟶ space (AlgebraicClosure K) =>
        h ((⇑(geometricMap f hf))^[n] x₀)) hstep
      simp only [Scheme.Hom.comp_apply] at h1
      exact h1
  have hx : e.hom x₀ ∈ primes (geomPlane f hf) := by
    refine ⟨(e.inv.height_of_isClosedImmersion (e.hom x₀)).symm.trans (hhom_inv.symm ▸ hx₀.1), ?_⟩
    intro het
    apply hx₀.2
    have hcomp := (Scheme.Hom.etaleAt e.hom x₀).comp het
    rw [hstep] at hcomp
    exact hcomp.of_comp (Scheme.Hom.etaleAt e.hom _)
  refine ⟨e.hom x₀, hx, ?_⟩
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpre i j hlt (e.hom.isEmbedding.injective ((hiter i).symm.trans (hij.trans (hiter j))))
  · exact hpre j i hgt (e.hom.isEmbedding.injective ((hiter j).symm.trans (hij.symm.trans (hiter i))))

/-! ## Exact remaining geometric hypotheses for unconditional Theorem 1.5 -/

/-- **Remaining input 1 (§8.2 `lem:eigen`, first half — Favre–Jonsson [FJ2, Theorem 4.2] +
skewness bound `(skew)`)**:
At a closed fixed point `z` of a finite dominant polarized endomorphism `g : space K ⟶ space K`
of degree `d > 2` over an algebraically closed characteristic-zero field `K`, if `g⁻¹{z} = {z}`,
`MaximalAttraction g z d` (`c_∞(z, g) = d`), `localIdeal g z 2 ≤ m_z^2`, and `¬ InvariantCurve g`,
then some positive iterate `morphismIterate g n` (`n > 0`) passes `FiniteChartTest` on some
`Axes K` centered at `z`. -/
def EigenValuationExistence : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (g : space K ⟶ space K) [IsFinite g] [IsDominant g]
    (_hg : g ≫ base K = base K) {d : ℕ} (_hd : 2 < d)
    (_hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} (_hcl : IsClosed {z}) (_hfix : g z = z)
    (_hs : (⇑g) ⁻¹' {z} = {z}) (_hmax : MaximalAttraction g z d)
    (_h2 : localIdeal g z 2 ≤ maximalIdeal ((space K).Os z)^2),
    ¬ InvariantCurve g →
    ∃ (n : ℕ) (u : Axes K), 0 < n ∧ u.Centered z ∧
      letI := iterate_dominant g n
      FiniteChartTest (morphismIterate g n) u (d^n)

/-- **Remaining input 2 (§8.4 `lem:linepencil` — regular degree-`d` non-automorphism polynomial
endomorphisms of `𝔸²` over finitely generated fields of characteristic zero)**:
For any algebraically closed characteristic-zero field `K` and `d > 1`, there is no
`PolynomialFailure K d`, i.e., no finitely generated subfield `L ⊆ K` carrying a regular
degree-`d` polynomial map `P : 𝔸² → 𝔸²` failing `CoordinateInverse (aeval P)` with a non-DML
orbit starting at `v` avoiding the ramification polynomial `H`. Note that `main.tex` line 1665
cites Xie's birational affine-plane theorem here (which covers birational maps, i.e., `deg(P) = 1`
after conjugacy); non-birational polynomial maps with `deg(P) = d ≥ 2` remain outside Xie's
birational theorem. -/
def AffinePlaneDML : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] {d : ℕ}, 1 < d →
    ¬ PolynomialFailure K d

/-! ## Part 1: Unconditional Theorem 1.5(1) cases -/

section Part1Unconditional

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- Non-dominant endomorphisms of `ℙ²` satisfy both `FieldDML` and `SchemeDML`. -/
theorem plane_dml_nondominant (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hnd : ¬ IsDominant f) : FieldDML (base K) f hf ∧ SchemeDML f := by
  have hF : FieldDML (base K) f hf := nondominant_field_dml (base K) (surface K).le f hf hnd
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-- Automorphisms of `ℙ²` satisfy both `FieldDML` and `SchemeDML`. -/
theorem plane_dml_isIso (f : space K ⟶ space K) (hf : f ≫ base K = base K) [IsIso f] :
    FieldDML (base K) f hf ∧ SchemeDML f := by
  have := geometric K
  have hF : FieldDML (base K) f hf :=
    DML.PCF.pcf_surface_fieldDML (base K) (surface K) f hf
      (fun x hx => (hx.2 (f.etaleAt x)).elim)
  have hS : SchemeDML f := DML.automorphism_surface_dml (base K) (surface K).le f hf
  exact ⟨hF, hS⟩

/-- Degree `1` endomorphisms of `ℙ²` (`f^* O(1) ≅ O(1)`) are isomorphisms and satisfy
both `FieldDML` and `SchemeDML`. -/
theorem plane_dml_degree_one (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K)) :
    FieldDML (base K) f hf ∧ SchemeDML f := by
  have hF : FieldDML (base K) f hf := by
    by_contra bad
    obtain ⟨_, _, _, _, _⟩ := failure_expands f hf bad
    have : IsIso f := DML.Picard.unit_weight_iso (base K) (surface K) f hf (ample K) hp
    exact bad (plane_dml_isIso f hf).1
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-- PCF endomorphisms of `ℙ²` satisfy both `FieldDML` and `SchemeDML` (Theorem 1.6). -/
theorem plane_dml_of_pcf (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hpcf : DML.PCF.IsPCF f) : FieldDML (base K) f hf ∧ SchemeDML f := by
  have := geometric K
  have hF : FieldDML (base K) f hf :=
    DML.PCF.pcf_surface_fieldDML (base K) (surface K) f hf hpcf
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-- Geometrically PCF endomorphisms of `ℙ²` satisfy both `FieldDML` and `SchemeDML` (Theorem 1.6). -/
theorem plane_dml_of_geomPCF (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hpcf : DML.PCF.IsGeomPCF (base K) f hf) : FieldDML (base K) f hf ∧ SchemeDML f := by
  have := geometric K
  have hF : FieldDML (base K) f hf :=
    DML.PCF.geom_pcf_surface_fieldDML (base K) (surface K) f hf hpcf
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-- Endomorphisms of `ℙ²` with no geometric exceptional points satisfy `FieldDML` and `SchemeDML`. -/
theorem plane_dml_no_exceptional (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hemp : exceptionalPoints (geometricMap f hf) = ∅) :
    FieldDML (base K) f hf ∧ SchemeDML f := by
  have hF : FieldDML (base K) f hf := by
    by_contra bad
    obtain ⟨z, hcl, n, hn, hfix, huniq⟩ := exceptional_cycle f hf bad
    have hzmem : z ∈ exceptionalPoints (geometricMap f hf) := ⟨hcl, n, hn, hfix, huniq⟩
    rw [hemp] at hzmem
    exact hzmem
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-- Degree `2` polarized endomorphisms of `ℙ²` with no totally invariant line over `Kbar`
satisfy both `FieldDML` and `SchemeDML` unconditionally. -/
theorem plane_dml_degree_two_no_lines (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (hn : NoInvariantLines (geomPlane f hf)) :
    FieldDML (base K) f hf ∧ SchemeDML f := by
  have hF : FieldDML (base K) f hf :=
    geometric_quadratic_without_line hf hp (geomPlane f hf) (geomPlane_over f hf)
      (geomPlane_change f hf) fun l => by
        simpa only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left] using
          hn {l} (Set.finite_singleton l) (Set.singleton_nonempty l)
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-- Degree `d > 1` polarized endomorphisms of `ℙ²` with a totally invariant line over `Kbar`
disjoint from `exceptionalPoints` satisfy both `FieldDML` and `SchemeDML` unconditionally. -/
theorem plane_dml_invariant_line_disjoint_exceptional (f : space K ⟶ space K)
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line (AlgebraicClosure K)) (hl : (⇑(geomPlane f hf)) ⁻¹' l.carrier = l.carrier)
    (hdisj : Disjoint l.carrier (exceptionalPoints (geomPlane f hf))) :
    FieldDML (base K) f hf ∧ SchemeDML f := by
  have hF : FieldDML (base K) f hf :=
    geometric_line_field f hf hd hp (geomPlane f hf) (geomPlane_over f hf)
      (geomPlane_change f hf) l hl hdisj
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-- Degree `d > 1` polarized dominant endomorphisms of `ℙ²` with `¬ InvariantCurve (geomPlane f hf)`
admitting a positive iterate passing `FiniteChartTest` at a closed fixed point over `Kbar`
satisfy both `FieldDML` and `SchemeDML` unconditionally. -/
theorem plane_dml_no_curve_of_chart_test (f : space K ⟶ space K)
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    [IsDominant (geomPlane f hf)]
    (hnc : ¬ InvariantCurve (geomPlane f hf))
    {n : ℕ} (hn : 0 < n) {p : space (AlgebraicClosure K)} {u : Axes (AlgebraicClosure K)}
    (hc : u.Centered p) (hcl : IsClosed {p}) (hfix : morphismIterate (geomPlane f hf) n p = p)
    (ht : letI := iterate_dominant (geomPlane f hf) n
          FiniteChartTest (morphismIterate (geomPlane f hf) n) u (d^n)) :
    FieldDML (base K) f hf ∧ SchemeDML f := by
  have hF : FieldDML (base K) f hf := by
    by_contra bad
    obtain ⟨_, _, _, _, _⟩ := failure_expands f hf bad
    exact bad (geometric_chart_return_field hf hd hp (geomPlane f hf) (geomPlane_over f hf)
      (geomPlane_change f hf) hnc hn hc hcl hfix ht)
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

end Part1Unconditional

/-! ## Part 1: Unconditional structural obstruction & full conditional reduction -/

/-- **Unconditional structural obstruction for Theorem 1.5 Part 1**:
Any failure of `FieldDML (base k) u hu` for an endomorphism `u` of `ℙ²` over a char-0 field `k`
descends to a finitely generated field `E / ℚ` and a polarized endomorphism `g` of `ℙ²` over
`F = AlgebraicClosure E` of degree `d > 1` with `GrowingChain g`, `¬ SchemeDML g`, a wandering
critical curve `x ∈ primes g`, and EITHER:
1. a totally invariant line `l` carrying a `MarkedWitness g l d` together with an `AffineChain F d`
   (a regular degree-`d` non-automorphism polynomial map over an fg subfield `L ⊆ F` with a
   non-DML orbit), OR
2. `NoInvariantLines g ∧ ¬ InvariantCurve g ∧ 3 ≤ d` with a closed fixed point `z ∈ closure {x'}`
   for every wandering critical curve `x' ∈ primes g` satisfying `g⁻¹{z} = {z}`,
   `MaximalAttraction g z d`, `localIdeal g z 2 ≤ m_z^2`, and such that EVERY positive iterate
   `morphismIterate g n` fails `FiniteChartTest` on every `Axes F` centered at `z` (and satisfies
   `IsEmpty (Parameter (morphismIterate g n))`). -/
theorem plane_counterexample_obstruction {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        ((∃ l : Line F, (⇑g) ⁻¹' l.carrier = l.carrier ∧ Nonempty (MarkedWitness g l d) ∧
          AffineChain F d) ∨
         (NoInvariantLines g ∧ ¬ InvariantCurve g ∧ 3 ≤ d ∧
          ∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
            ∀ n : ℕ, 0 < n →
              letI := iterate_dominant g n
              (¬ localIdeal g z n ≤ maximalIdeal ((space F).Os z)^(d^n)) ∧
              IsEmpty (Parameter (morphismIterate g n)) ∧
              ∀ v : Axes F, v.Centered z → ¬ FiniteChartTest (morphismIterate g n) v (d^n))) :=
  plane_marked_alternatives u hu bad

/-- **Full Theorem 1.5 Part 1 (`plane_dml`), reduced cleanly to `EigenValuationExistence` and
`AffinePlaneDML`**: every endomorphism `f : space K ⟶ space K` of `ℙ²` over any characteristic-zero
field `K` in every degree satisfies both `FieldDML` and `SchemeDML`. -/
theorem plane_dml_of_eigen_and_affine
    (heigen : EigenValuationExistence) (haff : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) :
    FieldDML (base K) f hf ∧ SchemeDML f := by
  have hF : FieldDML (base K) f hf := by
    by_contra bad
    obtain ⟨E, _, _, _, g, d, hg, hfin, hdom, hd, hp, _, _, hw, alt⟩ :=
      plane_dichotomy f hf bad
    have : IsDominant g := hdom
    rcases alt with ⟨_, pf⟩ | ⟨hnc, hd3, hrest⟩
    · exact haff (AlgebraicClosure E) hd pf
    · obtain ⟨x, hx, hi⟩ := hw
      obtain ⟨z, _, hcl, hfix, hs, hmax, h2, hno⟩ := hrest x hx hi
      obtain ⟨n, v, hn, hcen, hft⟩ :=
        heigen (AlgebraicClosure E) g hg hd3 hp hcl hfix hs hmax h2 hnc
      exact (hno n hn).2.2 v hcen hft
  exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩

/-! ## Part 2: Uniformity `(U)` over finitely generated fields `K / ℚ` -/

section Part2Uniform

variable {E : Type} [Field E] [CharZero E]

/-- Unconditional `(U)` for degree `2` non-PCF polarized endomorphisms of `ℙ²` over a finitely
generated field `E / ℚ` without invariant curves over `AlgebraicClosure E`. -/
theorem plane_uniform_dml_degree_two
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) (hf : f ≫ base E = base E)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ 2))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf)
    (hnc : ¬ InvariantCurve (geomPlane f hf)) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  have := geometric E
  have hdom : IsDominant f :=
    DML.PCF.polarized_dominant (base E) (surface E) f hf (ample E) (by decide : 0 < 2) hp
  have hfin : IsFinite f :=
    DML.PCF.polarized_finite (base E) (surface E) f hf (ample E) (by decide : 0 < 2) hp
  obtain ⟨x, hx, hi⟩ := wandering_of_not_isGeomPCF f hf hnp
  exact quadratic_no_curve_uniform fg f hf (geomPlane f hf) (geomPlane_over f hf)
    (geomPlane_change f hf) hx hi hp hnc

/-- Unconditional `(U)` for degree `d > 1` non-PCF polarized endomorphisms of `ℙ²` over a finitely
generated field `E / ℚ` without totally invariant lines when `maximalCycles (geomPlane f hf) d = ∅`. -/
theorem plane_uniform_dml_no_maximal
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf)
    (hmax : maximalCycles (geomPlane f hf) d = ∅) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  have := geometric E
  have hdom : IsDominant f :=
    DML.PCF.polarized_dominant (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  have hfin : IsFinite f :=
    DML.PCF.polarized_finite (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  obtain ⟨x, hx, hi⟩ := wandering_of_not_isGeomPCF f hf hnp
  exact full_order_uniform fg f hf hd hp (geomPlane f hf) (geomPlane_over f hf)
    (geomPlane_change f hf) hx hi (fun z hz => by rw [hmax] at hz; exact hz.elim)

/-- Unconditional `(U)` for degree `d > 1` non-PCF polarized endomorphisms of `ℙ²` over a finitely
generated field `E / ℚ` when every maximal cycle over `AlgebraicClosure E` has full-order
local pullback (`localIdeal g z 1 ≤ m_z^d`). -/
theorem plane_uniform_dml_full_order
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf)
    (hall : ∀ z ∈ maximalCycles (geomPlane f hf) d,
      localIdeal (geomPlane f hf) z 1 ≤ maximalIdeal ((space (AlgebraicClosure E)).Os z)^d) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  have := geometric E
  have hdom : IsDominant f :=
    DML.PCF.polarized_dominant (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  have hfin : IsFinite f :=
    DML.PCF.polarized_finite (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  obtain ⟨x, hx, hi⟩ := wandering_of_not_isGeomPCF f hf hnp
  exact full_order_uniform fg f hf hd hp (geomPlane f hf) (geomPlane_over f hf)
    (geomPlane_change f hf) hx hi hall

/-- Unconditional `(U)` for degree `d > 1` non-PCF polarized endomorphisms of `ℙ²` over a finitely
generated field `E / ℚ` without totally invariant lines when `geomPlane f hf` preserves a pencil
at some closed point `p`. -/
theorem plane_uniform_dml_of_pencil
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf)
    {p : space (AlgebraicClosure E)} (hcl : IsClosed {p})
    (hpen : Pencil (geomPlane f hf) p d)
    (hn : NoInvariantLines (geomPlane f hf)) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  have := geometric E
  have hdom : IsDominant f :=
    DML.PCF.polarized_dominant (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  have hfin : IsFinite f :=
    DML.PCF.polarized_finite (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  obtain ⟨x, hx, hi⟩ := wandering_of_not_isGeomPCF f hf hnp
  exact preserved_pencil_uniform fg f hf hd hp (geomPlane f hf) (geomPlane_over f hf)
    (geomPlane_change f hf) hx hi hcl hpen hn

/-- Unconditional `(U)` for degree `d > 1` non-PCF polarized dominant finite endomorphisms of `ℙ²`
over a finitely generated field `E / ℚ` when `¬ InvariantCurve (geomPlane f hf)` and some positive
iterate passes `FiniteChartTest` at a closed fixed point over `AlgebraicClosure E`. -/
theorem plane_uniform_dml_of_chart_test
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) [IsFinite f] [IsDominant f] (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf)
    (hnc : ¬ InvariantCurve (geomPlane f hf))
    {n : ℕ} (hn_pos : 0 < n) {p : space (AlgebraicClosure E)} {u : Axes (AlgebraicClosure E)}
    (hc : u.Centered p) (hcl : IsClosed {p}) (hfix : morphismIterate (geomPlane f hf) n p = p)
    (ht : let _ : IsDominant (morphismIterate (geomPlane f hf) n) :=
            @iterate_dominant _ (geomPlane f hf) (geomPlane_dominant f hf) n
          FiniteChartTest (morphismIterate (geomPlane f hf) n) u (d^n)) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  have : IsDominant (geomPlane f hf) := geomPlane_dominant f hf
  have : IsFinite (geomPlane f hf) := geomPlane_finite f hf
  have : IsDominant (morphismIterate (geomPlane f hf) n) := iterate_dominant (geomPlane f hf) n
  obtain ⟨x, hx, hi⟩ := wandering_of_not_isGeomPCF f hf hnp
  exact chart_return_uniform hf hd hp fg (geomPlane f hf) (geomPlane_over f hf)
    (geomPlane_change f hf) hnc hn_pos hc hcl hfix ht hx hi

private theorem morphismIterate_fix {X : Scheme.{0}} (h : X ⟶ X) {z : X} (hz : h z = z) :
    ∀ n : ℕ, morphismIterate h n z = z
  | 0 => rfl
  | n + 1 => by
    rw [morphismIterate, Scheme.Hom.comp_apply, morphismIterate_fix h hz n, hz]

/-- **Unconditional structural obstruction for Theorem 1.5 Part 2 `(U)`**:
Any failure of `Uniform f (rational (base E)) Y` for a degree `d > 1` polarized non-PCF
endomorphism `f : space E ⟶ space E` over a finitely generated field `E / ℚ` with
`NoInvariantLines (geomPlane f hf)` forces `3 ≤ d`, produces a `GrowingChain` on `g = geomPlane f hf`,
a wandering critical curve `x ∈ primes g`, a maximal cycle `z ∈ closure {x}` and period `a > 0`
whose return map `g_a = morphismIterate g a` fixes `z` with `(⇑g_a) ⁻¹' {z} = {z}`,
`MaximalAttraction g_a z (d^a)`, `localIdeal g_a z 2 ≤ m_z^2`, `¬ localIdeal g_a z 1 ≤ m_z^(d^a)`,
and such that EVERY positive iterate `morphismIterate g_a n` fails `FiniteChartTest` on every
`Axes` centered at `z` (and satisfies `IsEmpty (Parameter (morphismIterate g_a n))`), while `g`
preserves no pencil `Pencil g q d` at any closed point `q`. -/
theorem plane_uniform_obstruction
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) [IsFinite f] [IsDominant f] (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf)
    (hn : NoInvariantLines (geomPlane f hf))
    {Y : Set (space E)} (hY : IsClosed Y)
    (bad : ¬ Uniform f (rational (base E)) Y) :
    let F := AlgebraicClosure E
    let g := geomPlane f hf
    (3 ≤ d ∧ GrowingChain g ∧
    (∃ x ∈ primes g, Function.Injective (fun k : ℕ => (⇑g)^[k] x) ∧
      ∃ z ∈ closure {x}, ∃ a : ℕ, 0 < a ∧
        let ga := morphismIterate g a
        IsClosed {z} ∧ ga z = z ∧ (⇑ga) ⁻¹' {z} = {z} ∧
        MaximalAttraction ga z (d^a) ∧
        localIdeal ga z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
        ¬ localIdeal ga z 1 ≤ maximalIdeal ((space F).Os z)^(d^a) ∧
        (∀ n : ℕ, 0 < n →
          ∃ _ : IsDominant (morphismIterate ga n),
          IsEmpty (Parameter (morphismIterate ga n)) ∧
          ∀ v : Axes F, v.Centered z → ¬ FiniteChartTest (morphismIterate ga n) v ((d^a)^n))) ∧
    (∀ z : space F, IsClosed {z} → ¬ Pencil g z d)) := by
  have := geometric E
  let F := AlgebraicClosure E
  let g := geomPlane f hf
  have hg : g ≫ base F = base F := geomPlane_over f hf
  have he : g ≫ dropPlane (geomBase E) = dropPlane (geomBase E) ≫ f := geomPlane_change f hf
  have : IsFinite g := geomPlane_finite f hf
  have : IsDominant g := geomPlane_dominant f hf
  have := IsProjective.isProper (base F)
  have := LocallyOfFiniteType.isLocallyNoetherian (base F)
  have gp : (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) := geomPlane_polarized f hf hp
  obtain ⟨x, hx, hi⟩ := wandering_of_not_isGeomPCF f hf hnp
  have hnc : ¬ InvariantCurve g := (no_curve_iff_no_lines hg hd gp hx hi).mpr hn
  have hdeg3 : 3 ≤ d := by
    by_contra hlt
    have hd2 : d = 2 := by omega
    subst hd2
    exact bad (plane_uniform_dml_degree_two fg f hf hp hnp hnc Y hY)
  have hno_pen : ∀ z : space F, IsClosed {z} → ¬ Pencil g z d :=
    fun z hz hpen => bad (preserved_pencil_uniform fg f hf hd hp g hg he hx hi hz hpen hn Y hY)
  have hch_ex : GrowingChain g ∧
      ∃ z ∈ maximalCycles g d, ¬ localIdeal g z 1 ≤ maximalIdeal ((space F).Os z)^d := by
    by_contra hno
    exact bad (plane_uniform_of_no_chain fg (algebraic_trdeg E F).symm (algebraMap E F)
      f hf hd hp g hg he
      (fun (hch : GrowingChain g) => hno ⟨hch, hch.order_defect hg hd gp hx hi⟩) Y hY)
  obtain ⟨hch, _⟩ := hch_ex
  obtain ⟨z, hz_clx, hz_max⟩ := hch.meets_maximal hg hd gp hx hi
  have hdim := rank_two (base F) (surface F)
  have : Flat g := g.flat_of_smooth_lqf (base F) (base F) (fun y => by rw [hdim.rdim, hdim.rdim])
  have hr : coverDegree g ≤ d^2 := polarized_rank (base F) (surface F) g hg (ample F) hd gp
  obtain ⟨hcl_z, a, ha_pos, hper, hmax_a⟩ := (maximal_iff g (base F) (surface F) hd hr).mp hz_max
  set ga := morphismIterate g a
  have : IsFinite ga := (finite_flat_iterate g a).1
  have : IsDominant ga := iterate_dominant g a
  have : Flat ga := (finite_flat_iterate g a).2
  have hga : ga ≫ base F = base F := iterate_over g _ hg a
  have hpa : (ga.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ (d^a)) :=
    polarized_iterate g gp a
  have hda : 1 < d^a := one_lt_pow₀ hd ha_pos.ne'
  have hr_a : coverDegree ga ≤ (d^a)^2 := by
    rw [degree_iterate g a, ← pow_mul, Nat.mul_comm a 2, pow_mul]
    exact Nat.pow_le_pow_left hr a
  have hfix_a : ga z = z := (iterate_apply g a z).trans hper
  have hs_a : (⇑ga) ⁻¹' {z} = {z} := by
    have heq := maximal_singleton (base F) (surface F) ga hcl_z hda hr_a hfix_a hmax_a
    refine Subset.antisymm (fun y hy => heq.le hy) (singleton_subset_iff.mpr hfix_a)
  have h2_a : localIdeal ga z 2 ≤ maximalIdeal ((space F).Os z)^2 :=
    maximal_tangent (base F) (surface F) ga hcl_z hfix_a hda hr_a hga hmax_a
  have hdef_a : ¬ localIdeal ga z 1 ≤ maximalIdeal ((space F).Os z)^(d^a) :=
    hch.return_defect hg hd gp hx hi hz_clx hcl_z a ha_pos hs_a
  have hnc_a : ¬ InvariantCurve ga :=
    fun hc_a => hnc (invariantCurve_of_iterate g a ha_pos hc_a)
  have hch_a : GrowingChain ga := hch.iterate a ha_pos
  have hcrit_a : x ∈ primes ga := ⟨hx.1, critical_iterate hdim hg hx.2 ha_pos⟩
  have hinj_a : Function.Injective (fun k : ℕ => (⇑ga)^[k] x) := by
    have e (k : ℕ) : (⇑ga)^[k] x = (⇑g)^[a * k] x := by
      rw [← iterate_apply, iterate_mul_hom, iterate_apply]
    exact fun i j hij => Nat.eq_of_mul_eq_mul_left ha_pos (hi ((e i).symm.trans (hij.trans (e j))))
  refine ⟨hdeg3, hch, ⟨x, hx, hi, z, hz_clx, a, ha_pos, hcl_z, hfix_a, hs_a, hmax_a, h2_a, hdef_a, ?_⟩, hno_pen⟩
  intro n hn_pos
  have : IsFinite (morphismIterate ga n) := (finite_flat_iterate ga n).1
  have hdom_an : IsDominant (morphismIterate ga n) := iterate_dominant ga n
  have hnc_an : ¬ InvariantCurve (morphismIterate ga n) :=
    fun hc => hnc_a (invariantCurve_of_iterate ga n hn_pos hc)
  have hcrit_an : x ∈ primes (morphismIterate ga n) :=
    ⟨hcrit_a.1, critical_iterate hdim hga hcrit_a.2 hn_pos⟩
  have hinj_an : Function.Injective (fun k : ℕ => (⇑(morphismIterate ga n))^[k] x) := by
    have e (k : ℕ) : (⇑(morphismIterate ga n))^[k] x = (⇑ga)^[n * k] x := by
      rw [← iterate_apply, iterate_mul_hom, iterate_apply]
    exact fun i j hij => Nat.eq_of_mul_eq_mul_left hn_pos (hinj_a ((e i).symm.trans (hij.trans (e j))))
  have hn_an : NoInvariantLines (morphismIterate ga n) :=
    (no_curve_iff_no_lines (iterate_over ga _ hga n)
      (one_lt_pow₀ hda hn_pos.ne') (polarized_iterate ga hpa n) hcrit_an hinj_an).mp hnc_an
  refine ⟨hdom_an, ?_, ?_⟩
  · refine ⟨fun t => ?_⟩
    obtain ⟨q, hq_cl, hq_pen⟩ := parameter_pencil (iterate_over ga _ hga n)
      (one_lt_pow₀ hda hn_pos.ne') (polarized_iterate ga hpa n) hnc_an t
    exact (exclude_preserved_pencil (iterate_over ga _ hga n)
      (one_lt_pow₀ hda hn_pos.ne') (polarized_iterate ga hpa n) hq_cl hq_pen hn_an hcrit_an hinj_an)
      (hch_a.iterate n hn_pos)
  · intro v hcen hft
    have hv := (eigen_iff_finite_test (iterate_over ga _ hga n) (one_lt_pow₀ hda hn_pos.ne')
      (polarized_iterate ga hpa n) hcen hcl_z (morphismIterate_fix ga hfix_a n)).mpr hft
    exact (eigen_exclusion (iterate_over ga _ hga n)
      (one_lt_pow₀ hda hn_pos.ne') (polarized_iterate ga hpa n) hnc_an hcen
      (morphismIterate_fix ga hfix_a n) hv hcrit_an hinj_an) (hch_a.iterate n hn_pos)

/-- **Full Theorem 1.5 Part 2 (`plane_uniform_dml`), reduced cleanly to the single input
`EigenValuationExistence`**: for any finitely generated field `E / ℚ`, any polarized
endomorphism `f : space E ⟶ space E` of degree `d > 1` with `¬ IsGeomPCF (base E) f hf` and
`NoInvariantLines (geomPlane f hf)`, and any closed `Y : Set (space E)`, uniformity `(U)` holds. -/
theorem plane_uniform_dml_of_eigen
    (heigen : EigenValuationExistence)
    {E : Type} [Field E] [CharZero E]
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf)
    (hn : NoInvariantLines (geomPlane f hf)) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  intro Y hY
  by_contra bad
  have := geometric E
  have : IsDominant f :=
    DML.PCF.polarized_dominant (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  have : IsFinite f :=
    DML.PCF.polarized_finite (base E) (surface E) f hf (ample E) (Nat.pos_of_ne_zero (by omega)) hp
  obtain ⟨hd3, hch, ⟨x, hx, hi, z, _, a, ha_pos, hcl_z, hfix_a, hs_a, hmax_a, h2_a, _, _⟩, _⟩ :=
    plane_uniform_obstruction fg f hf hd hp hnp hn hY bad
  let F := AlgebraicClosure E
  let g := geomPlane f hf
  have hg : g ≫ base F = base F := geomPlane_over f hf
  have : IsFinite g := geomPlane_finite f hf
  have : IsDominant g := geomPlane_dominant f hf
  have hdim := rank_two (base F) (surface F)
  have : Flat g := g.flat_of_smooth_lqf (base F) (base F) (fun y => by rw [hdim.rdim, hdim.rdim])
  have gp : (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) := geomPlane_polarized f hf hp
  set ga := morphismIterate g a
  have : IsFinite ga := (finite_flat_iterate g a).1
  have : IsDominant ga := iterate_dominant g a
  have : Flat ga := (finite_flat_iterate g a).2
  have hga : ga ≫ base F = base F := iterate_over g _ hg a
  have hpa : (ga.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ (d^a)) :=
    polarized_iterate g gp a
  have hda : 1 < d^a := one_lt_pow₀ hd ha_pos.ne'
  have hda3 : 2 < d^a := by
    have h3 : 3 ≤ d^a := le_trans hd3 (Nat.le_self_pow ha_pos.ne' d)
    omega
  have hnc : ¬ InvariantCurve g := (no_curve_iff_no_lines hg hd gp hx hi).mpr hn
  have hnc_a : ¬ InvariantCurve ga := fun hc => hnc (invariantCurve_of_iterate g a ha_pos hc)
  obtain ⟨n, u, hn_pos, hcen, hft⟩ :=
    heigen F ga hga hda3 hpa hcl_z hfix_a hs_a hmax_a h2_a hnc_a
  have hcrit_a : x ∈ primes ga := ⟨hx.1, critical_iterate hdim hg hx.2 ha_pos⟩
  have hinj_a : Function.Injective (fun k : ℕ => (⇑ga)^[k] x) := by
    have e (k : ℕ) : (⇑ga)^[k] x = (⇑g)^[a * k] x := by
      rw [← iterate_apply, iterate_mul_hom, iterate_apply]
    exact fun i j hij => Nat.eq_of_mul_eq_mul_left ha_pos (hi ((e i).symm.trans (hij.trans (e j))))
  have : IsFinite (morphismIterate ga n) := (finite_flat_iterate ga n).1
  have : IsDominant (morphismIterate ga n) := iterate_dominant ga n
  have hnc_an : ¬ InvariantCurve (morphismIterate ga n) :=
    fun hc => hnc_a (invariantCurve_of_iterate ga n hn_pos hc)
  have hcrit_an : x ∈ primes (morphismIterate ga n) :=
    ⟨hcrit_a.1, critical_iterate hdim hga hcrit_a.2 hn_pos⟩
  have hinj_an : Function.Injective (fun k : ℕ => (⇑(morphismIterate ga n))^[k] x) := by
    have e (k : ℕ) : (⇑(morphismIterate ga n))^[k] x = (⇑ga)^[n * k] x := by
      rw [← iterate_apply, iterate_mul_hom, iterate_apply]
    exact fun i j hij => Nat.eq_of_mul_eq_mul_left hn_pos (hinj_a ((e i).symm.trans (hij.trans (e j))))
  have hv := (eigen_iff_finite_test (iterate_over ga _ hga n) (one_lt_pow₀ hda hn_pos.ne')
    (polarized_iterate ga hpa n) hcen hcl_z (morphismIterate_fix ga hfix_a n)).mpr hft
  exact (eigen_exclusion (iterate_over ga _ hga n)
    (one_lt_pow₀ hda hn_pos.ne') (polarized_iterate ga hpa n) hnc_an hcen
    (morphismIterate_fix ga hfix_a n) hv hcrit_an hinj_an) ((hch.iterate a ha_pos).iterate n hn_pos)

end Part2Uniform

end DML.ProjectivePlane
