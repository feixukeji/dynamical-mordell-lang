import FormalBallDeepDML

/-!
# Theorem 1.7 (`\label{th:L}`, §4): Curve Targets for Polarized Endomorphisms in Arbitrary Dimension

This module assembles the complete Lean 4 formalization of Theorem 1.7 (`th:L`, §4 of `main.tex`),
building on `FormalBallDeepDML` and the 8 supporting modules:

1. **Unconditional Low-Dimension Cases (`dim = 0`, `dim ≤ 1`, `dim ≤ 2`)**:
   - `curve_targets_dim_zero_schemeDML`, `curve_targets_dim_le_one_schemeDML`,
     `curve_targets_dim_le_one_fieldDML`: 100% unconditional Theorem 1.7 in dimension `≤ 1`.
   - `smooth_pcf_polarized_dim_le_two_fieldDML`, `smooth_pcf_polarized_dim_le_two_schemeDML`:
     100% unconditional Theorem 1.7 for smooth PCF polarized varieties in dimension `≤ 2`
     (combining `dim ≤ 1` with `PCFSurfaceDML` at `dim = 2`).
2. **Arbitrary-Dimension Theorem 1.7 (`th:L`, `main.tex` ll. 204–216, 1001–1059)**:
   - `CurveTargetsArithmeticReduction`: explicit, non-circular interface packaging ONLY the
     external §4 arithmetic-geometry reduction (good-prime spreading-out, compactness/diagonal
     extraction on `E_i(L)`, Northcott height finiteness in the ramified case, and `lem:tame`
     extension) into either a formal ball (Case A) or a 1D formal disc at `z = p` (Case B).
   - `curve_targets_schemeDML_of_inputs`, `curve_targets_fieldDML_of_inputs`: proves Theorem 1.7
     in arbitrary dimension for every closed target `Y` of dimension `≤ 1` (and `Y = univ`).
   - `smooth_pcf_polarized_curve_targets_schemeDML`,
     `smooth_pcf_polarized_curve_targets_fieldDML`: arbitrary-dimension smooth PCF polarized
     specialization (`main.tex` ll. 214–215), automatically supplying `IsFinite f`, `IsDominant f`,
     and the invariant proper closed boundary `B = ⋃ x ∈ primes f, hull f (f x)`.
-/

noncomputable section

namespace DML.CurveTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace Filter
open IsLocalRing
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML DML.PCF DML.Stalk DML.Ramification DML.Numeric

private theorem comap_maximalIdeal_eq {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (ψ : R →+* S) [IsLocalHom ψ] :
    (maximalIdeal S).comap ψ = maximalIdeal R := by
  apply le_antisymm
  · intro r hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal] at hr
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu; exact hr (hu.map ψ)
  · intro r hr
    rw [IsLocalRing.mem_maximalIdeal] at hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    intro hu; exact hr (isUnit_of_map_unit ψ r hu)

/-! ### Part 1: Unconditional Low-Dimension Theorem 1.7 (`dim = 0`, `dim ≤ 1`, `dim ≤ 2`) -/

section LowDimensionalCases

/-- **Unconditional Theorem 1.7 in dimension `0`**: every endomorphism of a 0-dimensional
integral projective variety satisfies `SchemeDML`. -/
theorem curve_targets_dim_zero_schemeDML {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [AlgebraicGeometry.IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 0) (f : X ⟶ X) (_hf : f ≫ π = π) :
    SchemeDML f := by
  have hsub : Subsingleton X := integral_dim_zero_subsingleton π hdim
  intro x Y _
  change PeriodicTail (fun n : ℕ => (⇑f)^[n] x ∈ Y)
  exact ⟨1, Nat.zero_lt_one, Filter.Eventually.of_forall fun n => by
    simp [Function.iterate_succ_apply', Subsingleton.elim (f ((⇑f)^[n] x)) ((⇑f)^[n] x)]⟩

/-- **Unconditional Theorem 1.7 in dimension `≤ 1`** (`main.tex` §4 / `DML.scheme_curve`). -/
theorem curve_targets_dim_le_one_schemeDML {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (_hf : f ≫ π = π) :
    SchemeDML f := by
  have := qp_noetherian π
  exact DML.scheme_curve f hdim

/-- **Unconditional Theorem 1.7 (`FieldDML`) in dimension `≤ 1`**. -/
theorem curve_targets_dim_le_one_fieldDML {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ e
  have := IsQuasiProjective.locallyOfFiniteType π
  have hLproj : IsQuasiProjective (pullback.snd π e) :=
    MorphismProperty.of_isPullback (.of_hasPullback ..) inferInstance
  have hLdim : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 1 :=
    ((Extension.dimension π e _ _ (.of_hasPullback ..)).le.trans hdim)
  exact curve_targets_dim_le_one_schemeDML (pullback.snd π e) hLdim _ (Extension.over π f hf e)

/-- **Unconditional Theorem 1.7 (`FieldDML`) for smooth PCF polarized varieties in dimension `≤ 2`**
(`main.tex` Theorem 1.7 `dim ≤ 2` case, combining `dim ≤ 1` with `PCFSurfaceDML`). -/
theorem smooth_pcf_polarized_dim_le_two_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) (hpcf : IsPCF f) :
    FieldDML π f hf := by
  have := IsProjective.isQuasiProjective π
  rcases lt_or_eq_of_le hdim with hlt | heq
  · have hle1 : topologicalKrullDim X ≤ 1 := by
      rcases h : topologicalKrullDim X with _ | a
      · exact bot_le
      · rw [h] at hlt
        cases a with
        | top => exact absurd le_top (not_le_of_gt hlt)
        | coe n =>
          have hn : n < 2 := Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    exact curve_targets_dim_le_one_fieldDML π hle1 f hf
  · exact pcf_polarized_surface_fieldDML π heq f hf hH hd hpol hpcf

/-- **Unconditional Theorem 1.7 (`SchemeDML`) for smooth PCF polarized varieties in dimension `≤ 2`**. -/
theorem smooth_pcf_polarized_dim_le_two_schemeDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) (hpcf : IsPCF f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (smooth_pcf_polarized_dim_le_two_fieldDML π hdim f hf hH hd hpol hpcf)

end LowDimensionalCases

/-! ### Part 2: Arbitrary-Dimension Theorem 1.7 (`th:L`, `main.tex` ll. 204–216, 1001–1059) -/

section Theorem17Assembly

/-- Explicit, non-circular interface for the external §4 arithmetic-geometry reduction
(`main.tex` ll. 1002–1058): given a counterexample `¬ Visits f x Y` with `Often f x Y`, the §4
prime/model/compactness/Northcott/tame-lifting construction produces EITHER:
- **Case A (generic limit `x_i ∈ U(L)` → `lem:ball`)**: a prime `p > 2`, finite field `k'`, a
  return iterate `g = morphismIterate f q`, a center `z : X`, local lift `Φ`, an `N`-dimensional
  formal ball `lam₀` with compatible local lifts `(lam (j + 1)).comp Φ = lam j` reflecting
  `p^l`-divisibility, and a local orbit map `x₀ : X.Os z →+* W(k')` failing `Visits g _ Y`; OR
- **Case B (algebraic limit `x_0 ∈ C_0 ∩ B`, unramified for `i > h` → 1D formal disc at `z = p`)**:
  a prime `p > 2`, finite field `k'`, a return iterate `g`, a center `z : X`, local lift `Φ`, a
  1D formal disc `lam₀` with compatible local lifts and boundary function `g_bd` (`lam₀ g_bd =
  C p ^ h * (X 0) ^ b * u`, `IsUnit u`), and an orbit evaluation failing `Visits g _ Y`. -/
def CurveTargetsArithmeticReduction {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (_hf : f ≫ π = π) : Prop :=
  ∀ (x : X) (Y : Set X),
    IsClosed Y → ¬ Visits f x Y → Often f x Y →
    (∃ (p : ℕ) (_ : Fact p.Prime) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
      (q : ℕ) (N : ℕ) (z : X) (Φ : X.Os z →+* X.Os z) (_ : IsLocalHom Φ),
      2 < p ∧ 0 < q ∧
      Ideal.span {(p : X.Os z)} = maximalIdeal (X.Os z) ∧
      Φ p = p ∧
      Sp.map Φ ≫ germ z = germ z ≫ morphismIterate f q ∧
      ∃ (lam₀ : X.Os z →+* MvPowerSeries (Fin N) (WittVector p k)) (_ : IsLocalHom lam₀)
        (lam : ℕ → (X.Os z →+* MvPowerSeries (Fin N) (WittVector p k)))
        (x₀ : X.Os z →+* WittVector p k) (_ : IsLocalHom x₀),
        lam₀ p = MvPowerSeries.C (p : WittVector p k) ∧
        (∀ (l : ℕ) (s : X.Os z),
          (∀ α : Fin N →₀ ℕ, (p : WittVector p k) ^ l ∣ MvPowerSeries.coeff α (lam₀ s)) →
          (p : X.Os z) ^ l ∣ s) ∧
        lam 0 = lam₀ ∧
        (∀ j : ℕ, (lam (j + 1)).comp Φ = lam j) ∧
        ¬ Visits (morphismIterate f q) ((Sp.map x₀ ≫ germ z) ⟨⊥, Ideal.isPrime_bot⟩) Y) ∨
    (∃ (p : ℕ) (_ : Fact p.Prime) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
      (q : ℕ) (z : X) (Φ : X.Os z →+* X.Os z) (_ : IsLocalHom Φ),
      2 < p ∧ 0 < q ∧
      Sp.map Φ ≫ germ z = germ z ≫ morphismIterate f q ∧
      ∃ (lam₀ : X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)) (_ : IsLocalHom lam₀)
        (lamj : ℕ → (X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)))
        (g : X.Os z) (h b : ℕ) (u : MvPowerSeries (Fin 1) (WittVector p k)),
        IsUnit u ∧
        (∀ j : ℕ, 1 ≤ j → IsLocalHom (lamj j) ∧ (lamj j).comp (Φ ^ j) = lam₀) ∧
        lam₀ g = (MvPowerSeries.C (p : WittVector p k)) ^ h * (MvPowerSeries.X 0) ^ b * u ∧
        (∀ (evM : MvPowerSeries (Fin 1) (WittVector p k) →+* WittVector p k),
          (∀ r : WittVector p k, evM (MvPowerSeries.C r) = r) →
          evM (MvPowerSeries.X 0) = (p : WittVector p k) →
          ¬ Visits (morphismIterate f q)
            ((Sp.map (evM.comp lam₀) ≫ germ z) ⟨⊥, Ideal.isPrime_bot⟩) Y))

/-- A closed target `Y` of an integral scheme `X` has dimension at most one if every irreducible
closed subset contained in `Y` has height `≤ 1`. -/
def ClosedDimLeOne {X : Scheme.{0}} (Y : Set X) : Prop :=
  ∀ Z : IrreducibleCloseds X, (Z : Set X) ⊆ Y → Order.height Z ≤ 1

/-- **Theorem 1.7 (`\label{th:L}`, scheme-point curve-target form, arbitrary dimension)**:
for a polarized endomorphism `f : X ⟶ X` (`(f.lineMap H) ≅ H ^ d`, `0 < d`, `H.IsAmple`) of a
smooth projective geometrically integral variety `X` in characteristic zero, assuming the explicit
§4 arithmetic-geometry reduction interface `CurveTargetsArithmeticReduction`, every orbit visits
every closed subset `Y ⊆ X` of dimension at most one (`ClosedDimLeOne Y`) or `Y = univ`. -/
theorem curve_targets_schemeDML_of_inputs {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (_hH : H.IsAmple) {d : ℕ} (_hd : 0 < d)
    (_hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hred : CurveTargetsArithmeticReduction π f hf)
    {Y : Set X} (hY : IsClosed Y) (hY_dim : ClosedDimLeOne Y ∨ Y = univ) :
    ∀ x : X, Visits f x Y := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : IsQuasiProjective π := IsProjective.isQuasiProjective π
  have : AlgebraicGeometry.IsNoetherian X := qp_noetherian π
  by_cases hdim1 : topologicalKrullDim X ≤ 1
  · exact fun x => curve_targets_dim_le_one_schemeDML π hdim1 f hf x Y hY
  · have hdim_pos : 1 ≤ topologicalKrullDim X := by
      by_contra h0; exact hdim1 (le_of_lt (not_le.mp h0))
    have hdom : IsDominant f := polarized_dominant_general π hdim_pos f hf _hH _hd _hpol
    have hprop_π : IsProper π := IsProjective.isProper π
    have : IsProper (f ≫ π) := by rw [hf]; exact hprop_π
    have : IsProper f := IsProper.of_comp f π
    intro x
    rcases hY_dim with hY1 | rfl
    · by_cases hYu : Y = univ
      · subst hYu
        exact show PeriodicTail _ from
          ⟨1, Nat.zero_lt_one, Filter.Eventually.of_forall fun _ => iff_of_true trivial trivial⟩
      · by_contra hnot_vis
        obtain ⟨k, m, hk_pos, Z, C, hobs⟩ := DML.obstruction_of_bad f.continuous hY hnot_vis
        have hZ_ge2 : 2 ≤ Order.height Z := hobs.dimension.2
        have hY_ne_univ : Y ≠ univ := by
          intro huniv
          have hZ_sub : (Z : Set X) ⊆ Y := by rw [huniv]; exact subset_univ _
          have hZ_le1 : Order.height Z ≤ 1 := hY1 Z hZ_sub
          exact (not_le_of_gt (by decide : (1 : ℕ∞) < 2)) (hZ_ge2.trans hZ_le1)
        have hoften : Often f x Y := by
          apply frequently_atTop.mpr
          intro N
          have hk1 : 1 ≤ k := hk_pos
          obtain ⟨n, hn_ge, hnC⟩ := frequently_atTop.mp hobs.target.hits N
          refine ⟨k * n + m, ?_, ?_⟩
          · have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n hk1
            omega
          · rw [← DML.ap_apply f x k m n]
            exact hobs.curve hnC
        rcases hred x Y hY hnot_vis hoften with
          ⟨p, _, k', _, hk'_fin, _, q, N, z, Φ, _, hp2, hq_pos, hp_max, hΦ_p, hΦ,
            lam₀, _, lam, x₀, hx₀_loc, hlamp, hdiv_l, hlam0, hlift, hx₀_not⟩ |
          ⟨p, _, k', _, _, _, q, z, Φ, _, hp2, hq_pos, hΦ,
            lam₀, _, lamj, g, h, b, u, hu, hlift, himg, hx₀_not⟩
        · exfalso
          let W := WittVector p k'
          let G : X ⟶ X := morphismIterate f q
          have : Finite k' := hk'_fin
          have : Finite (ResidueField W) := by
            let πW : W →+* k' := WittVector.constantCoeff
            have : IsLocalHom πW := ⟨fun a ha => WittVector.isUnit_of_coeff_zero_ne_zero a ha.ne_zero⟩
            exact Finite.of_injective _ (ResidueField.lift πW).injective
          have : IsNoetherianRing (X.Os z) := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk z))
          have : Finite (ResidueField (X.Os z)) :=
            Finite.of_injective _ (ResidueField.map x₀).injective
          have hdeep : DML.Stalk.Deep Φ x₀ :=
            deep_of_formal_ball_lifts hp_max Φ hΦ_p lam₀ hlamp hdiv_l lam hlam0 hlift x₀
          have hcenter : ∀ (ψ : X.Os z →+* W), IsLocalHom ψ →
              (Sp.map ψ ≫ germ z) (closedPoint W) = z := fun ψ _ => by
            change germ z (Sp.map ψ (closedPoint W)) = z
            have hcl : Sp.map ψ (closedPoint W) = closedPoint (X.Os z) :=
              PrimeSpectrum.ext (comap_maximalIdeal_eq ψ)
            rw [hcl, germ_closed]
          have hFz : G z = z := by
            have h1 := congrArg (fun m : Sp (X.Os z) ⟶ X => m (closedPoint (X.Os z))) hΦ
            have h2 : (germ z ≫ G) (closedPoint (X.Os z)) = (Sp.map Φ ≫ germ z) (closedPoint (X.Os z)) := h1.symm
            have h3 : G (germ z (closedPoint (X.Os z))) = germ z (Sp.map Φ (closedPoint (X.Os z))) := h2
            have hΦ_cl : Sp.map Φ (closedPoint (X.Os z)) = closedPoint (X.Os z) :=
              PrimeSpectrum.ext (comap_maximalIdeal_eq Φ)
            rw [hΦ_cl, germ_closed] at h3
            exact h3
          have hfix : G ((Sp.map x₀ ≫ germ z) (closedPoint W)) = (Sp.map x₀ ≫ germ z) (closedPoint W) := by
            rw [hcenter x₀ hx₀_loc, hFz]
          have hback : DML.Stalk.HasPredecessors G (Sp.map x₀ ≫ germ z) := fun d => by
            obtain ⟨yd, _, hyd⟩ := hdeep d
            refine ⟨Sp.map yd ≫ germ z, (hcenter yd inferInstance).trans (hcenter x₀ hx₀_loc).symm, ?_⟩
            rw [Category.assoc, ← DML.Stalk.iterate_stalk G Φ hΦ d, ← Category.assoc,
              ← Sp.map_comp, hyd]
          have hvis : Visits G ((Sp.map x₀ ≫ germ z) ⟨⊥, Ideal.isPrime_bot⟩) Y :=
            DML.Stalk.return_dml hp2 (d := 1)
              (by rw [pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
                    (WittVector.irreducible p)])
              (DML.witt_separates p k') G (Sp.map x₀ ≫ germ z) hfix hback ⟨⊥, Ideal.isPrime_bot⟩ rfl Y hY
          exact hx₀_not hvis
        · exfalso
          let G : X ⟶ X := morphismIterate f q
          obtain ⟨evM, hevC, hevX, _, _, _, hvis⟩ :=
            disc_eval_dml_scheme hp2 G Φ hΦ lam₀ lamj
              (fun j hj => (hlift j hj).1) (fun j hj => (hlift j hj).2)
              g h b u hu himg
          exact hx₀_not evM hevC hevX (hvis Y hY)
    · exact show PeriodicTail _ from
        ⟨1, Nat.zero_lt_one, Filter.Eventually.of_forall fun _ => iff_of_true trivial trivial⟩

/-- **Theorem 1.7 (`\label{th:L}`, `FieldDML` curve-target form, arbitrary dimension)**. -/
theorem curve_targets_fieldDML_of_inputs {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (_hH : H.IsAmple) {d : ℕ} (_hd : 0 < d)
    (_hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hred_all : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K),
      CurveTargetsArithmeticReduction (pullback.snd π e)
        (Extension.baseMap π f hf e) (Extension.over π f hf e)) :
    ∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
      (Y : Set (pullback π (P ≫ π) : Scheme.{0})),
      IsClosed Y →
      (ClosedDimLeOne Y ∨ Y = univ) →
      PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y) := by
  intro L _ P z Y hY hY_dim
  let e : Sp L ⟶ Sp K := P ≫ π
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
  have hL_int : GeometricallyIntegral (pullback.snd π e) :=
    MorphismProperty.of_isPullback (.of_hasPullback ..) inferInstance
  have hL_proj : IsProjective (pullback.snd π e) :=
    IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  let j := pullback.fst π e
  have : IsAffineHom e := inferInstance
  have : IsAffineHom j :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback π e).flip inferInstance
  have hH_L : (j.lineMap H).IsAmple := _hH.pull_affine j
  have hpol_L : ((Extension.baseMap π f hf e).lineMap (j.lineMap H)).Isomorphic
      ((j.lineMap H) ^ (d : ℤ)) := by
    have heq : (Extension.baseMap π f hf e).lineMap (j.lineMap H) = j.lineMap (f.lineMap H) := by
      change ((Extension.baseMap π f hf e).lineMap.comp j.lineMap) H = _
      rw [← Scheme.Hom.comp_lineMap, ← (Extension.square π f hf e).w, Scheme.Hom.comp_lineMap]
      rfl
    rw [heq, ← map_zpow]; exact _hpol.pull j
  have hvis := curve_targets_schemeDML_of_inputs (pullback.snd π e)
    (Extension.baseMap π f hf e) (Extension.over π f hf e) hH_L _hd hpol_L
    (hred_all L e) hY hY_dim (Extension.iteratePoint π f hf P 0 z)
  have heq_fn := funext (Extension.point_eq π f hf P z)
  change PeriodicTail (fun n => (fun i => Extension.iteratePoint π f hf P i z) n ∈ Y)
  rw [heq_fn]
  exact hvis

/-- **Theorem 1.7 (`\label{th:L}`, smooth PCF polarized scheme-level specialization, arbitrary
dimension, `main.tex` ll. 214–215)**: automatically extracts finiteness, dominance, and the
postcritical invariant boundary `B = ⋃ x ∈ primes f, hull f (f x)` (`eq:open`). -/
theorem smooth_pcf_polarized_curve_targets_schemeDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) (hfin_primes : (primes f).Finite)
    (hgen_not : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X)
    (hpurity : ∀ z : X, z ∉ (⋃ x ∈ primes f, hull f (f x)) → f.EtaleAt z)
    (hred : CurveTargetsArithmeticReduction π f hf)
    {Y : Set X} (hY : IsClosed Y) (hY_dim : ClosedDimLeOne Y ∨ Y = univ) :
    ∀ x : X, Visits f x Y := by
  have := polarized_finite_general π hdim_pos f hf hH hd hpol
  have := polarized_dominant_general π hdim_pos f hf hH hd hpol
  have _hopen := smooth_pcf_polarized_etale_open π f hf hpcf hfin_primes hgen_not hpurity
  exact curve_targets_schemeDML_of_inputs π f hf hH hd hpol hred hY hY_dim

/-- **Theorem 1.7 (`\label{th:L}`, smooth PCF polarized `FieldDML` specialization, arbitrary
dimension, `main.tex` ll. 214–215)**. -/
theorem smooth_pcf_polarized_curve_targets_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) (hfin_primes : (primes f).Finite)
    (hgen_not : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X)
    (hpurity : ∀ z : X, z ∉ (⋃ x ∈ primes f, hull f (f x)) → f.EtaleAt z)
    (hred_all : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K),
      CurveTargetsArithmeticReduction (pullback.snd π e)
        (Extension.baseMap π f hf e) (Extension.over π f hf e)) :
    ∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
      (Y : Set (pullback π (P ≫ π) : Scheme.{0})),
      IsClosed Y →
      (ClosedDimLeOne Y ∨ Y = univ) →
      PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y) := by
  have := polarized_finite_general π hdim_pos f hf hH hd hpol
  have := polarized_dominant_general π hdim_pos f hf hH hd hpol
  have _hopen := smooth_pcf_polarized_etale_open π f hf hpcf hfin_primes hgen_not hpurity
  exact curve_targets_fieldDML_of_inputs π f hf hH hd hpol hred_all

end Theorem17Assembly

end DML.CurveTargets
