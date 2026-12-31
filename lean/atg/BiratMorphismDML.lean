import BiratTheorem
import BiratThreeUnits

/-!
# Assembly for Theorem 1.2 (`th:birmor`): Birational self-morphisms of surfaces

This file assembles the verified building blocks for Theorem 1.2:
- `BiratTheorem.lean` (`HodgeIndex.finrank_lt_of_disjoint_negative`, `nOne_finite`,
  `BiratOneStep.exists_distinct_oneStep_contracted`, proving
  `ArithmeticCandidate.finite_oneStepContracted` unconditionally, together with
  `birational_surface_theorem_of_oneStep_reduction` and
  `birational_field_theorem_of_oneStep_reduction`).
- `BiratThreeUnits.lean` (`ordPrime`, `divisorMult`, `multiplicative_independent_of_divisor_relation`,
  and `ArithmeticCandidate.finite_contractedToDense_of_picard_rank`).

## Main results

1. `PicardRankLe`: exact formulation of `Module.finrank ℚ (Pic(S) ⊗ ℚ) ≤ R` for a
   smooth projective integral surface `ρ : S ⟶ Sp K` (any `R + 3` distinct prime
   curves have 3 `ℚ`-linearly independent `Pic(S)`-relations trivializing the
   corresponding products of `primeLine (z i)`).
2. `ArithmeticCandidate.finite_contractedToDense_of_smooth_picardRank` and
   `ArithmeticCandidate.finite_contractedToDense_of_resolution_picardRank`:
   instantiates all hypotheses of `ArithmeticCandidate.finite_contractedToDense_of_three_functions`
   either from a smooth projective compactification `j : t.r.c.X ⟶ S` or (for an arbitrary
   possibly singular normal surface `t.r.c.X`) from a normal projective integral
   compactification `j : t.r.c.X ⟶ Xbar` together with a smooth projective birational
   resolution `ν : S ⟶ Xbar` satisfying `PicardRankLe ρS dimS R`, via Hartogs descent on
   the normal compactification `Xbar`.
3. `no_birat_arithmetic_candidate_of_smoothPicard`,
   `birat_morphism_scheme_dml_of_smoothPicard`, and
   `birat_morphism_field_dml_of_smoothPicard`: end-to-end closure of Theorem 1.2
   (both `SchemeDML` and `FieldDML` for integral quasi-projective surfaces over
   any characteristic-zero field) from `SmoothPicardCompactificationProperty`.
4. `exists_smooth_projective_resolution_of_fg`: unconditional construction of a
   smooth projective integral resolution `r : S ⟶ Y` over any characteristic-zero
   field `K` dominating the projective closure `j₀ : X ⟶ Y` of any geometrically
   integral quasi-projective surface `π : X ⟶ Sp K`.
5. Unconditional re-exports of the one-step finiteness half
   (`birat_oneStep_contracted_finite`, `birat_morphism_scheme_dml_of_oneStep_reduction`,
   `birat_morphism_field_dml_of_oneStep_reduction`).

## Remaining open mathematical bridge for unconditional Theorem 1.2

Closing Theorem 1.2 unconditionally (without assuming `SmoothPicardCompactificationProperty`
or `(oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite`) requires:
1. **Picard-rank finiteness over finitely generated fields (`Lang–Néron` + `Mordell–Weil`)**:
   `OAI`'s `nOne_finite` provides `FiniteDimensional ℝ (NOne S)` over an algebraically
   closed field (numerical equivalence), whereas `PicardRankLe ρS dimS R` over the
   finitely generated field `t.K / ℚ` requires bounding `Pic^0(S) ⊗ ℚ` (the rational
   points of the Picard variety of `S` over `t.K`), which is not yet in Mathlib or OAI.
2. **Normal projective compactification and smooth-locus resolution wiring**: an
   `ArithmeticCandidate` surface `t.r.c.X` is normal (`t.r.c.normal`) rather than
   necessarily smooth (for example, a quadric cone `xy = z^2` has no open immersion into a
   smooth surface), so `SmoothPicardCompactificationProperty` packages a normal projective
   compactification `j : t.r.c.X ⟶ Xbar` together with a smooth projective resolution
   `ν : S ⟶ Xbar` that is an isomorphism over `SmoothLocusPoints ρXbar`. While resolution
   of singularities over characteristic-zero fields is already available in OAI
   (`Birational/Existence.lean`), wiring it together with the `PicardRankLe` bound over
   `t.K` remains open.
-/

@[expose] public noncomputable section

namespace DML

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Picard DML.Ramification DML.HodgeIndex

/-! ## Part 1: Picard-rank predicate, smooth locus helper, and local units -/

section PicardRank

/-- The smooth locus of a projective morphism `ρ : Xbar ⟶ Sp K`, with its
`LocallyOfFinitePresentation` instance synthesized from `IsProjective ρ`. -/
def SmoothLocusPoints {K : Type} [Field K] {Xbar : Scheme.{0}}
    (ρ : Xbar ⟶ Sp K) [IsProjective ρ] : Set Xbar :=
  have := IsProjective.isQuasiProjective ρ
  have := IsQuasiProjective.locallyOfFiniteType ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : LocallyOfFinitePresentation ρ :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  (ρ.smoothLocus : Set Xbar)

/-- `PicardRankLe ρ dimS R` asserts that on a smooth projective integral surface
`ρ : S ⟶ Sp K`, any `R + 3` pairwise distinct height-1 points have 3 `ℚ`-linearly
independent integer relations trivializing the corresponding products of `primeLine (z i)`
in `Pic(S)`. This is equivalent to `Module.finrank ℚ (Pic(S) ⊗ ℚ) ≤ R`. -/
def PicardRankLe {K : Type} [Field K] {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (ρ : S ⟶ Sp K) [IsProjective ρ] [Smooth ρ] (_dimS : topologicalKrullDim S = 2)
    (R : ℕ) : Prop :=
  ∀ z : Fin (R + 3) → S, Function.Injective z →
    ∃ a : Fin 3 → Fin (R + 3) → ℤ,
      LinearIndependent ℚ (fun k i => (a k i : ℚ)) ∧
      ∀ k, (∏ i : Fin (R + 3), (primeLine (z i)) ^ (a k i)).Isomorphic 1

/-- A trivialization `L.Isomorphic 1` produces a nonzero rational function `w : S.Fn`
such that `L.coeff y * w` is a local unit at every point `y`. -/
theorem exists_localUnit_of_isomorphic_one {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {L : S.Line} (h : L.Isomorphic 1) :
    ∃ w : S.Fn, w ≠ 0 ∧ ∀ y : S, LocalUnit y (L.coeff y * w) := by
  obtain ⟨u, hu⟩ := h
  have hreg : (1 / L).Reg u.val := principal_mul_eq_iff.mp hu
  have hL_inv_reg : L⁻¹.Reg u.val := by
    have heq : (1 / L) = L⁻¹ := one_div L
    rwa [← heq]
  let v : S.Fn := S.atGen u.val
  have hv_ne : v ≠ 0 := (u.isUnit.map S.atGen).ne_zero
  refine ⟨v⁻¹, inv_ne_zero hv_ne, fun y => ?_⟩
  have hcoeff_ne : L.coeff y ≠ 0 := L.coeff_ne_zero y
  have hprod : (L.coeff y * v⁻¹) * S.toFn y (u.val y) = 1 := by
    calc (L.coeff y * v⁻¹) * S.toFn y (u.val y)
        = (L.coeff y * v⁻¹) * (L⁻¹.coeff y * v) := by rw [← (hL_inv_reg y).toFn]
      _ = (L.coeff y * L⁻¹.coeff y) * (v⁻¹ * v) := by ring
      _ = 1 := by rw [coeff_inv, mul_inv_cancel₀ hcoeff_ne, inv_mul_cancel₀ hv_ne, mul_one]
  obtain ⟨hu', hhu'⟩ := u.isUnit.apply y
  let hu0 : (S.Os y)ˣ := hu'
  have hu_fn_ne : S.toFn y (hu0 : S.Os y) ≠ 0 := (hu0.isUnit.map (S.toFn y)).ne_zero
  refine ⟨hu0⁻¹, ?_⟩
  apply mul_right_cancel₀ hu_fn_ne
  have h1 : (hu0⁻¹ : (S.Os y)ˣ).val * (hu0 : S.Os y) = 1 := by
    change (hu0⁻¹ * hu0 : (S.Os y)ˣ).val = 1
    rw [inv_mul_cancel, Units.val_one]
  calc S.toFn y (hu0⁻¹ : (S.Os y)ˣ).val * S.toFn y (hu0 : S.Os y)
      = S.toFn y ((hu0⁻¹ : (S.Os y)ˣ).val * (hu0 : S.Os y)) := (map_mul (S.toFn y) _ _).symm
    _ = S.toFn y 1 := by rw [h1]
    _ = 1 := map_one (S.toFn y)
    _ = L.coeff y * v⁻¹ * S.toFn y (u.val y) := hprod.symm
    _ = L.coeff y * v⁻¹ * S.toFn y (hu0 : S.Os y) := by dsimp only [hu0]; rw [hhu']

end PicardRank

/-! ## Part 2: Closing `contractedToDense` finiteness from `PicardRankLe` -/

section PicardRankClosure

private theorem height_contractedToDense_eq_one' (t : ArithmeticCandidate)
    {w : t.r.c.X} (hw : w ∈ contractedToDense t.r.c.f) : Order.height w = 1 := by
  have := IsQuasiProjective.locallyOfFiniteType t.r.c.π
  have := LocallyOfFiniteType.jacobsonSpace t.r.c.π
  have hgen : w ≠ genericPoint t.r.c.X := by
    intro heq
    obtain ⟨n, hcl, _⟩ := hw.2
    have hfix : (⇑t.r.c.f)^[n] w = w := by
      rw [heq]
      exact iterate_fixed (fixes_generic t.r.c.f) n
    exact hw.1 (hfix ▸ hcl)
  have hgen2 : Order.height (genericPoint t.r.c.X) = 2 :=
    WithBot.coe_injective
      ((Scheme.dim_eq_height (fun _ => genericPoint_specializes _)).symm.trans t.r.c.dim)
  have heq_cl : closure (closure {w} ∩ closedPoints t.r.c.X) = closure {w} :=
    (JacobsonSpace.closure_inter_closedPoints_eq_closure
      (S := closure {w}) isClosed_closure.isLocallyClosed).trans isClosed_closure.closure_eq
  have hw_cl : w ∈ closure (closure {w} ∩ closedPoints t.r.c.X) :=
    heq_cl.ge (subset_closure (s := {w}) rfl)
  obtain ⟨p, _, hp_mem, hp_cl⟩ := mem_closure_iff.mp hw_cl univ isOpen_univ (mem_univ w)
  have hcp : IsClosed {p} := mem_closedPoints_iff.mp hp_cl
  have hle_pw : p ≤ w := specializes_iff_mem_closure.mpr hp_mem
  have hne_pw : p ≠ w := fun e => hw.1 (e ▸ hcp)
  have hlt_pw : p < w := lt_iff_le_not_ge.mpr ⟨hle_pw, fun hrev =>
    hne_pw ((show p ⤳ w from hrev).antisymm (show w ⤳ p from hle_pw)).eq⟩
  have hp0 : Order.height p = 0 := Order.height_eq_zero.mpr fun x hx => by
    have hxmem : x ∈ closure {p} := specializes_iff_mem_closure.mp hx
    rw [hcp.closure_eq] at hxmem
    exact le_of_eq (mem_singleton_iff.mp hxmem).symm
  have h1 : (1 : ℕ∞) ≤ Order.height w := by
    have := Order.height_add_one_le hlt_pw
    rwa [hp0, zero_add] at this
  have hle_top : w ≤ genericPoint t.r.c.X := genericPoint_specializes w
  have hlt_top : w < genericPoint t.r.c.X := lt_iff_le_not_ge.mpr ⟨hle_top, fun hrev =>
    hgen ((show w ⤳ genericPoint t.r.c.X from hrev).antisymm
      (show genericPoint t.r.c.X ⤳ w from hle_top)).eq⟩
  have hle2 : Order.height w + 1 ≤ 2 := by
    have := Order.height_add_one_le hlt_top
    rwa [hgen2] at this
  have hle1 : Order.height w ≤ 1 := by
    by_contra! h
    have h2 : (2 : ℕ∞) ≤ Order.height w := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h
    exact (by decide : ¬ (2 : ℕ∞) + 1 ≤ 2) ((add_le_add h2 le_rfl).trans hle2)
  exact le_antisymm hle1 h1

/-- On an arithmetic candidate `t` admitting a smooth projective compactification
`j : t.r.c.X ⟶ S` over `Sp t.K` with `PicardRankLe ρ dimS R`,
`(contractedToDense t.r.c.f).Finite`. -/
theorem ArithmeticCandidate.finite_contractedToDense_of_smooth_picardRank
    (t : ArithmeticCandidate)
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (ρ : S ⟶ Sp t.K) [IsProjective ρ] [Smooth ρ]
    (dimS : topologicalKrullDim S = 2)
    (j : t.r.c.X ⟶ S) [IsOpenImmersion j] (hj : j ≫ ρ = t.r.c.π)
    (R : ℕ) (hR : PicardRankLe ρ dimS R) :
    (contractedToDense t.r.c.f).Finite := by
  classical
  have hnt : Nonempty t.r.c.X := ⟨t.r.c.x⟩
  have hdom_j : IsDominant j := by
    rw [isDominant_iff]
    exact j.isOpenMap.isOpen_range.dense ⟨j t.r.c.x, t.r.c.x, rfl⟩
  have hw_ht : ∀ w ∈ contractedToDense t.r.c.f, Order.height (j w) = 1 := fun w hw =>
    (ρ.height_eq_of_isOpenImmersion j w).trans (height_contractedToDense_eq_one' t hw)
  let sec : t.r.c.X → S.Fn := fun w =>
    if hw : Order.height (j w) = 1 then S.atGen (primeEquation (j w)) else 1
  have hsec : ∀ w, sec w ≠ 0 := fun w => by
    dsimp only [sec]
    split_ifs with hw
    · exact prime_equation_ne (rank_two ρ dimS) hw (genericPoint S)
    · exact one_ne_zero
  have hsec_eq : ∀ w (hw : w ∈ contractedToDense t.r.c.f),
      sec w = S.atGen (primeEquation (j w)) := fun w hw => by
    dsimp only [sec]
    rw [dite_eq_left (hw_ht w hw)]
  have hpos : ∀ w ∈ contractedToDense t.r.c.f,
      0 < divisorMult ρ dimS (primeLine (j w)) (sec w) (j w) := fun w hw => by
    rw [hsec_eq w hw]
    exact (divisorMult_primeLine ρ dimS (hw_ht w hw)).1
  have hsupp : ∀ T : Set t.r.c.X, T.Finite → T ⊆ contractedToDense t.r.c.f →
      ∃ S_fin : Set t.r.c.X, S_fin.Finite ∧ S_fin ⊆ contractedToDense t.r.c.f ∧ T ⊆ S_fin ∧
        ∀ w ∈ T, ∀ y : S, Order.height y = 1 →
          divisorMult ρ dimS (primeLine (j w)) (sec w) y ≠ 0 →
          ∀ x : t.r.c.X, j x = y → x ∈ ⋃ z ∈ S_fin, closure {z} := by
    intro T hT_fin hT_sub
    refine ⟨T, hT_fin, hT_sub, Subset.rfl, fun w hwT y hy hnz x hjx => ?_⟩
    rw [hsec_eq w (hT_sub hwT)] at hnz
    by_contra hnot
    have hxw : x ≠ w := fun heq =>
      hnot (mem_iUnion₂.mpr ⟨w, hwT, heq ▸ subset_closure rfl⟩)
    have hjw : y ≠ j w := fun heq => hxw (j.isEmbedding.injective (hjx.trans heq))
    have hw_ht_S : Order.height (j w) = 1 := hw_ht w (hT_sub hwT)
    exact hnz ((divisorMult_primeLine ρ dimS hw_ht_S).2 y hy hjw)
  have hoff : ∀ w₁ ∈ contractedToDense t.r.c.f, ∀ w₂ ∈ contractedToDense t.r.c.f,
      w₁ ≠ w₂ → divisorMult ρ dimS (primeLine (j w₁)) (sec w₁) (j w₂) = 0 := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [hsec_eq w₁ hw₁]
    exact (divisorMult_primeLine ρ dimS (hw_ht w₁ hw₁)).2 (j w₂) (hw_ht w₂ hw₂)
      (fun heq => hne (j.isEmbedding.injective heq.symm))
  have hpic : ∀ (w : Fin (R + 3) → t.r.c.X),
      (∀ i, w i ∈ contractedToDense t.r.c.f) → Function.Injective w →
      ∃ (v : Fin 3 → S.Fn) (a : Fin 3 → Fin (R + 3) → ℤ),
        (∀ k, v k ≠ 0) ∧
        LinearIndependent ℚ (fun k i => (a k i : ℚ)) ∧
        ∀ k y, (hy : Order.height y = 1) →
          LocalUnit y ((∏ i, (primeLine (j (w i))) ^ (a k i)).coeff y * v k) := by
    intro w _ hw_inj
    have hz_inj : Function.Injective (fun i => j (w i)) :=
      j.isEmbedding.injective.comp hw_inj
    obtain ⟨a, ha_li, ha_iso⟩ := hR (fun i => j (w i)) hz_inj
    choose v hv_ne hv_loc using fun k => exists_localUnit_of_isomorphic_one (ha_iso k)
    exact ⟨v, a, hv_ne, ha_li, fun k y _ => hv_loc k y⟩
  exact t.finite_contractedToDense_of_picard_rank ρ dimS j hj R
    (fun w => primeLine (j w)) sec hsec hpos hsupp hoff hpic

/-- Birational contradiction directly from a smooth projective compactification
with `PicardRankLe ρ dimS R`. -/
theorem no_birat_arithmetic_candidate_of_smooth_picardRank
    (t : ArithmeticCandidate) (hb : Birat t.r.c.f)
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (ρ : S ⟶ Sp t.K) [IsProjective ρ] [Smooth ρ]
    (dimS : topologicalKrullDim S = 2)
    (j : t.r.c.X ⟶ S) [IsOpenImmersion j] (hj : j ≫ ρ = t.r.c.π)
    (R : ℕ) (hR : PicardRankLe ρ dimS R) :
    False :=
  t.infinite_contractions hb
    (t.finite_contractedToDense_of_smooth_picardRank ρ dimS j hj R hR)

/-! ### Resolution-based Picard-rank closure (normal projective compactification + smooth resolution) -/

private theorem krullDim_nonneg_of_nonempty {α : Type*} [Preorder α] [Nonempty α] :
    (0 : WithBot ℕ∞) ≤ Order.krullDim α := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact le_iSup (fun s : LTSeries α => (s.length : WithBot ℕ∞))
    (RelSeries.singleton _ x)

/-- At any point `y` of coheight 1 in a locally Noetherian normal integral scheme `Xbar`,
the local ring `Xbar.Os y` is a discrete valuation ring. -/
theorem dvr_of_normal_coheight_one {Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar]
    [IsLocallyNoetherian Xbar] (hnorm : ∀ y : Xbar, IsIntegrallyClosed (Xbar.Os y))
    {y : Xbar} (hy : Order.coheight y = 1) :
    IsDiscreteValuationRing (Xbar.Os y) := by
  have : IsNoetherianRing (Xbar.Os y) :=
    (inferInstance : IsNoetherianRing (Xbar.presheaf.stalk y))
  have : IsIntegrallyClosed (Xbar.Os y) := hnorm y
  have hdim : ringKrullDim (Xbar.Os y) = 1 := by
    change ringKrullDim (Xbar.presheaf.stalk y) = 1
    rw [ringKrullDim_stalk_eq_coheight y, hy]; rfl
  have hnot_field : ¬ IsField (Xbar.Os y) := by
    intro hf
    have hbot : IsLocalRing.maximalIdeal (Xbar.Os y) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      obtain ⟨b, hb⟩ := hf.mul_inv_cancel hne
      have hbu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨b, hb⟩
      exact IsLocalRing.notMem_maximalIdeal.mpr hbu hx
    have hsub : Subsingleton (PrimeSpectrum (Xbar.Os y)) := by
      refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
      have hp : p.asIdeal ≤ IsLocalRing.maximalIdeal (Xbar.Os y) := fun x hx =>
        (IsLocalRing.mem_maximalIdeal _).mpr fun hux =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hux)
      have hq : q.asIdeal ≤ IsLocalRing.maximalIdeal (Xbar.Os y) := fun x hx =>
        (IsLocalRing.mem_maximalIdeal _).mpr fun hux =>
          q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hux)
      rw [hbot] at hp hq
      exact (le_bot_iff.mp hp).trans (le_bot_iff.mp hq).symm
    have h0 : ringKrullDim (Xbar.Os y) = 0 := by
      change Order.krullDim (PrimeSpectrum (Xbar.Os y)) = 0
      refine le_antisymm (iSup_le fun s => ?_) (krullDim_nonneg_of_nonempty (α := PrimeSpectrum (Xbar.Os y)))
      cases hs : s with
      | mk len f step =>
        cases len with
        | zero => simp
        | succ n =>
          exact absurd (Subsingleton.elim (f 0) (f 1)) (step 0).ne
    rw [h0] at hdim
    exact absurd hdim (by decide)
  have hmax_ne_bot : IsLocalRing.maximalIdeal (Xbar.Os y) ≠ ⊥ := by
    intro hbot
    have hall_unit : ∀ x : Xbar.Os y, x ≠ 0 → IsUnit x := by
      intro x hx
      by_contra hnu
      have hmem : x ∈ IsLocalRing.maximalIdeal (Xbar.Os y) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      rw [hbot, Ideal.mem_bot] at hmem
      exact hx hmem
    apply hnot_field
    exact
      { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx =>
          let ⟨u, hu⟩ := hall_unit x hx
          ⟨(u⁻¹ : (Xbar.Os y)ˣ).val, by rw [← hu]; exact u.mul_inv⟩ }
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax_ne_bot
  let f : Xbar.Fn := (Xbar.toFn y a)⁻¹
  have hf_not_int : ¬ IsLocalization.IsInteger (Xbar.Os y) f := by
    rintro ⟨b, hb⟩
    have ha_fn_ne : Xbar.toFn y a ≠ 0 :=
      (map_ne_zero_iff _ (Xbar.toFn_injective y)).mpr ha_ne
    have hmul : Xbar.toFn y (a * b) = Xbar.toFn y 1 := by
      rw [map_mul, map_one]
      calc Xbar.toFn y a * Xbar.toFn y b
          = Xbar.toFn y a * f := congrArg (Xbar.toFn y a * ·) hb
        _ = 1 := mul_inv_cancel₀ ha_fn_ne
    have hab : a * b = 1 := Xbar.toFn_injective y hmul
    have hau : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, hab⟩
    exact (IsLocalRing.notMem_maximalIdeal.mpr hau) ha_mem
  obtain ⟨Q, hQ_prime, _, hQ_dvr⟩ :=
    OAI.NumberTheory.Transcendence.exists_dvr_pole
      (R := Xbar.Os y) (K := Xbar.Fn) f hf_not_int
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    subst hbot
    have hloc_dvr0 : IsDiscreteValuationRing (Localization.AtPrime (⊥ : Ideal (Xbar.Os y))) :=
      hQ_dvr (Localization.AtPrime (⊥ : Ideal (Xbar.Os y)))
    have hmem_eq : (nonZeroDivisors (Xbar.Os y)) = (⊥ : Ideal (Xbar.Os y)).primeCompl := by
      ext x
      simp only [mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_primeCompl_iff, Ideal.mem_bot]
    have : IsLocalization (nonZeroDivisors (Xbar.Os y))
        (Localization.AtPrime (⊥ : Ideal (Xbar.Os y))) :=
      { map_units := fun s => by
          have hs : (s : Xbar.Os y) ∈ (⊥ : Ideal (Xbar.Os y)).primeCompl := hmem_eq ▸ s.2
          exact IsLocalization.map_units (Localization.AtPrime (⊥ : Ideal (Xbar.Os y))) ⟨s.1, hs⟩
        surj := fun z => by
          obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj (⊥ : Ideal (Xbar.Os y)).primeCompl z
          exact ⟨⟨a, ⟨b, hmem_eq.symm ▸ hb⟩⟩, h⟩
        exists_of_eq := fun {a b} h => by
          obtain ⟨⟨c, hc⟩, hcc⟩ := IsLocalization.exists_of_eq (M := (⊥ : Ideal (Xbar.Os y)).primeCompl) h
          exact ⟨⟨c, hmem_eq ▸ hc⟩, hcc⟩ }
    let e0 : FractionRing (Xbar.Os y) ≃+* Localization.AtPrime (⊥ : Ideal (Xbar.Os y)) :=
      (IsLocalization.algEquiv (nonZeroDivisors (Xbar.Os y))
        (FractionRing (Xbar.Os y)) (Localization.AtPrime (⊥ : Ideal (Xbar.Os y)))).toRingEquiv
    have hfield_loc : IsField (Localization.AtPrime (⊥ : Ideal (Xbar.Os y))) :=
      e0.symm.toMulEquiv.isField (Field.toIsField (FractionRing (Xbar.Os y)))
    exact IsDiscreteValuationRing.not_isField _ hfield_loc
  have hQ_le_max : Q ≤ IsLocalRing.maximalIdeal (Xbar.Os y) := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal]
    intro hux
    exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q hx hux)
  have hQ_eq_max : Q = IsLocalRing.maximalIdeal (Xbar.Os y) := by
    by_contra hne
    have hlt : Q < IsLocalRing.maximalIdeal (Xbar.Os y) :=
      lt_of_le_of_ne hQ_le_max hne
    have hbot_lt_Q : (⊥ : Ideal (Xbar.Os y)) < Q :=
      lt_of_le_of_ne bot_le fun h => hQ_ne_bot h.symm
    let p0 : PrimeSpectrum (Xbar.Os y) := ⟨⊥, Ideal.isPrime_bot⟩
    let p1 : PrimeSpectrum (Xbar.Os y) := ⟨Q, hQ_prime⟩
    let p2 : PrimeSpectrum (Xbar.Os y) := ⟨IsLocalRing.maximalIdeal (Xbar.Os y),
      (IsLocalRing.maximalIdeal.isMaximal (Xbar.Os y)).isPrime⟩
    have h01 : p0 < p1 := hbot_lt_Q
    have h12 : p1 < p2 := hlt
    have hle2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (Xbar.Os y) := by
      let hser : LTSeries (PrimeSpectrum (Xbar.Os y)) :=
        { length := 2
          toFun := ![p0, p1, p2]
          step := fun i => by fin_cases i <;> assumption }
      have h1 : (hser.length : WithBot ℕ∞) ≤ ringKrullDim (Xbar.Os y) :=
        le_iSup (fun s : LTSeries (PrimeSpectrum (Xbar.Os y)) => (s.length : WithBot ℕ∞)) hser
      have hlen : hser.length = 2 := rfl
      rw [hlen] at h1
      exact h1
    rw [hdim] at hle2
    exact absurd hle2 (by decide)
  have hloc_dvr : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    hQ_dvr (Localization.AtPrime Q)
  have hall_unit : ∀ x ∈ Q.primeCompl, IsUnit x := fun x hx =>
    IsLocalRing.notMem_maximalIdeal.mp (by rwa [← hQ_eq_max])
  let e : Xbar.Os y ≃+* Localization.AtPrime Q :=
    RingEquiv.ofBijective (algebraMap (Xbar.Os y) (Localization.AtPrime Q))
      ⟨IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors,
       fun z => by
         obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
         obtain ⟨u, hu⟩ := hall_unit b hb
         let uinv : Xbar.Os y := (u⁻¹ : (Xbar.Os y)ˣ).val
         refine ⟨a * uinv, ?_⟩
         change algebraMap (Xbar.Os y) (Localization.AtPrime Q) (a * uinv) =
           IsLocalization.mk' (Localization.AtPrime Q) a ⟨b, hb⟩
         have hinv : algebraMap (Xbar.Os y) (Localization.AtPrime Q) uinv *
             algebraMap (Xbar.Os y) (Localization.AtPrime Q) b = 1 := by
           rw [← map_mul]
           have hmul : uinv * b = 1 := by rw [← hu]; exact u.inv_mul
           rw [hmul, map_one]
         have hmk : IsLocalization.mk' (Localization.AtPrime Q) a ⟨b, hb⟩ =
             algebraMap (Xbar.Os y) (Localization.AtPrime Q) a *
               (IsLocalization.mk' (Localization.AtPrime Q) 1 ⟨b, hb⟩) := by
           rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
         have hmk_inv : IsLocalization.mk' (Localization.AtPrime Q) (1 : Xbar.Os y) ⟨b, hb⟩ *
             algebraMap (Xbar.Os y) (Localization.AtPrime Q) b = 1 := by
           rw [IsLocalization.mk'_spec, map_one]
         calc algebraMap (Xbar.Os y) (Localization.AtPrime Q) (a * uinv)
             = algebraMap (Xbar.Os y) (Localization.AtPrime Q) a *
                 (algebraMap (Xbar.Os y) (Localization.AtPrime Q) uinv *
                   (IsLocalization.mk' (Localization.AtPrime Q) 1 ⟨b, hb⟩ *
                     algebraMap (Xbar.Os y) (Localization.AtPrime Q) b)) := by
               rw [hmk_inv, mul_one, map_mul]
           _ = algebraMap (Xbar.Os y) (Localization.AtPrime Q) a *
                 (algebraMap (Xbar.Os y) (Localization.AtPrime Q) uinv *
                   algebraMap (Xbar.Os y) (Localization.AtPrime Q) b) *
                 IsLocalization.mk' (Localization.AtPrime Q) 1 ⟨b, hb⟩ := by ring
           _ = IsLocalization.mk' (Localization.AtPrime Q) a ⟨b, hb⟩ := by
               rw [hinv, mul_one, ← hmk]⟩
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

/-- Transfer of `LocalUnit` across an open immersion `g : V ⟶ S` of nonempty integral schemes. -/
private theorem localUnit_iff_of_isOpenImmersion {V S : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral V] [AlgebraicGeometry.IsIntegral S]
    (g : V ⟶ S) [IsOpenImmersion g] [IsDominant g] (v : V) (a : S.Fn) :
    LocalUnit (g v) a ↔ LocalUnit v (g.mapFn a) := by
  have hg_bij : Function.Bijective g.mapFn :=
    Birat.bijective_mapFn (Birat.of_isOpenImmersion g)
  have hg_stalk_iso : IsIso (g.stalkMap v) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 v
  let eSV : S.Os (g v) ≃+* V.Os v :=
    RingEquiv.ofBijective (g.mapOs v)
      ((ConcreteCategory.isIso_iff_bijective (g.stalkMap v)).mp hg_stalk_iso)
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Units.map eSV.toRingHom u, ?_⟩
    change V.toFn v (g.mapOs v u.val) = g.mapFn a
    rw [← hu]
    exact (g.mapFn_toFn v u.val).symm
  · rintro ⟨v_unit, hv⟩
    refine ⟨Units.map eSV.symm.toRingHom v_unit, ?_⟩
    apply hg_bij.1
    rw [g.mapFn_toFn]
    change V.toFn v (eSV (eSV.symm v_unit.val)) = g.mapFn a
    rw [eSV.apply_symm_apply, hv]

private theorem coheight_eq_one_of_height_eq_one {K : Type} [Field K]
    {Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar]
    (ρXbar : Xbar ⟶ Sp K) [IsProjective ρXbar] (hdimXbar : topologicalKrullDim Xbar = 2)
    {y : Xbar} (hy : Order.height y = 1) : Order.coheight y = 1 := by
  have := IsProjective.isQuasiProjective ρXbar
  have := IsQuasiProjective.locallyOfFiniteType ρXbar
  have hsum := ρXbar.height_add_coheight y
  rw [hdimXbar, hy] at hsum
  have hadd : (1 : ℕ∞) + Order.coheight y = 2 := by
    apply WithBot.coe_injective
    simpa [Nat.cast_add, Nat.cast_one] using hsum
  cases hco : Order.coheight y with
  | top => rw [hco] at hadd; exact absurd hadd (by decide)
  | coe n =>
    rw [hco] at hadd
    cases n with
    | zero => exact absurd hadd (by decide)
    | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
        have hnat : 1 + (k + 2) = 2 := by
          have : ((1 + (k + 2) : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := by
            simpa [Nat.cast_add, add_assoc] using hadd
          exact_mod_cast this
        omega

private theorem height_eq_one_of_coheight_eq_one {K : Type} [Field K]
    {Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar]
    (ρXbar : Xbar ⟶ Sp K) [IsProjective ρXbar] (hdimXbar : topologicalKrullDim Xbar = 2)
    {y : Xbar} (hy : Order.coheight y = 1) : Order.height y = 1 := by
  have := IsProjective.isQuasiProjective ρXbar
  have := IsQuasiProjective.locallyOfFiniteType ρXbar
  have hsum := ρXbar.height_add_coheight y
  rw [hdimXbar, hy] at hsum
  have hadd : Order.height y + (1 : ℕ∞) = 2 := by
    apply WithBot.coe_injective
    simpa [Nat.cast_add, Nat.cast_one] using hsum
  cases hht : Order.height y with
  | top => rw [hht] at hadd; exact absurd hadd (by decide)
  | coe n =>
    rw [hht] at hadd
    cases n with
    | zero => exact absurd hadd (by decide)
    | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
        have hnat : (k + 2) + 1 = 2 := by
          have : (((k + 2) + 1 : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := hadd
          exact_mod_cast this
        omega

/-- For a birational morphism `ν : S ⟶ Xbar` between projective integral surfaces over `Sp K`,
any point `s` mapping to a coheight-1 point `y ∈ isoLocus ν` also has coheight 1 and height 1,
and `LocalUnit s (ν.mapFn a) ↔ LocalUnit y a`. -/
private theorem height_and_localUnit_of_mem_isoLocus {K : Type} [Field K]
    {S Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral Xbar]
    (ρXbar : Xbar ⟶ Sp K) [IsProjective ρXbar]
    (ρS : S ⟶ Sp K) [IsProjective ρS] (dimS : topologicalKrullDim S = 2)
    (ν : S ⟶ Xbar) (hν : ν ≫ ρXbar = ρS) [IsDominant ν]
    {y : Xbar} (hy_coht : Order.coheight y = 1) (hy_iso : y ∈ isoLocus ν)
    {s : S} (hs : ν s = y) :
    Order.height s = 1 ∧ ∀ a : Xbar.Fn, LocalUnit s (ν.mapFn a) ↔ LocalUnit y a := by
  have := IsProjective.isQuasiProjective ρXbar
  have := IsQuasiProjective.locallyOfFiniteType ρXbar
  have := LocallyOfFiniteType.isLocallyNoetherian ρXbar
  have := IsProjective.isProper ρXbar
  have := IsProjective.isProper ρS
  have : IsProper (ν ≫ ρXbar) := by rw [hν]; infer_instance
  have : IsProper ν := IsProper.of_comp ν ρXbar
  have hkr_y : ringKrullDim (Xbar.Os y) = 1 := by
    change ringKrullDim (Xbar.presheaf.stalk y) = 1
    rw [ringKrullDim_stalk_eq_coheight y, hy_coht]; rfl
  let V : Xbar.Opens := isoLocus ν
  let U : S.Opens := ν ⁻¹ᵁ isoLocus ν
  have : Nonempty V.toScheme := ⟨⟨y, hy_iso⟩⟩
  have : AlgebraicGeometry.IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : IsDominant V.ι := by
    rw [isDominant_iff]; exact V.ι.isOpenMap.isOpen_range.dense ⟨y, ⟨y, hy_iso⟩, rfl⟩
  have hs_U : s ∈ U := by change ν s ∈ isoLocus ν; rw [hs]; exact hy_iso
  let sU : U.toScheme := ⟨s, hs_U⟩
  let yV : V.toScheme := ⟨y, hy_iso⟩
  let e : U.toScheme ≅ V.toScheme := asIso (ν ∣_ V)
  have he_fac : e.hom ≫ V.ι = U.ι ≫ ν := morphismRestrict_ι ν V
  have he_pt : e.hom sU = yV := by
    have h1 : V.ι (e.hom sU) = (U.ι ≫ ν) sU := by
      rw [← Scheme.Hom.comp_apply, he_fac]
    exact Subtype.ext (h1.trans hs)
  have he_inv_pt : e.inv yV = sU := by
    have h1 : e.inv (e.hom sU) = sU := by
      change (e.hom ≫ e.inv) sU = sU
      rw [e.hom_inv_id]; rfl
    rw [← h1, he_pt]
  let g : V.toScheme ⟶ S := e.inv ≫ U.ι
  have : IsIso e.inv := inferInstance
  have : IsOpenImmersion e.inv := MorphismProperty.of_isIso (@IsOpenImmersion) e.inv
  have : IsOpenImmersion g :=
    MorphismProperty.comp_mem (W := @IsOpenImmersion) e.inv U.ι inferInstance inferInstance
  have hg_pt : g yV = s := by
    change U.ι (e.inv yV) = s
    rw [he_inv_pt]
    rfl
  have : IsDominant g := by
    rw [isDominant_iff]
    exact g.isOpenMap.isOpen_range.dense ⟨s, yV, hg_pt⟩
  have hg_comp_ν : g ≫ ν = V.ι := by
    dsimp only [g]
    rw [Category.assoc, ← he_fac, Iso.inv_hom_id_assoc]
  have hg_stalk_iso : IsIso (g.stalkMap yV) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 yV
  have hV_stalk_iso : IsIso (V.ι.stalkMap yV) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 yV
  let eS_V : S.Os (g yV) ≃+* V.toScheme.Os yV :=
    RingEquiv.ofBijective (g.mapOs yV : S.Os (g yV) →+* V.toScheme.Os yV)
      ((ConcreteCategory.isIso_iff_bijective (g.stalkMap yV)).mp hg_stalk_iso)
  let eV_X : Xbar.Os (V.ι yV) ≃+* V.toScheme.Os yV :=
    RingEquiv.ofBijective (V.ι.mapOs yV : Xbar.Os (V.ι yV) →+* V.toScheme.Os yV)
      ((ConcreteCategory.isIso_iff_bijective (V.ι.stalkMap yV)).mp hV_stalk_iso)
  let eS_X : S.Os (g yV) ≃+* Xbar.Os (V.ι yV) := eS_V.trans eV_X.symm
  have hkr_s : ringKrullDim (S.Os s) = 1 := by
    rw [← hg_pt, ringKrullDim_eq_of_ringEquiv eS_X]
    change ringKrullDim (Xbar.Os y) = 1
    exact hkr_y
  have hcoht_s : Order.coheight s = 1 := by
    have h1 : ringKrullDim (S.presheaf.stalk s) = Order.coheight s := ringKrullDim_stalk_eq_coheight s
    change ringKrullDim (S.presheaf.stalk s) = 1 at hkr_s
    rw [hkr_s] at h1
    exact WithBot.coe_injective h1.symm
  have hht_s : Order.height s = 1 := height_eq_one_of_coheight_eq_one ρS dimS hcoht_s
  refine ⟨hht_s, fun a => ?_⟩
  have h1 : LocalUnit s (ν.mapFn a) ↔ LocalUnit yV (g.mapFn (ν.mapFn a)) := by
    rw [← hg_pt]
    exact localUnit_iff_of_isOpenImmersion g yV (ν.mapFn a)
  have hg_map : g.mapFn (ν.mapFn a) = V.ι.mapFn a := by
    have hgen : ∀ {f₁ f₂ : V.toScheme ⟶ Xbar} [IsDominant f₁] [IsDominant f₂] (heq : f₁ = f₂),
        f₁.mapFn a = f₂.mapFn a := by
      rintro _ _ _ _ rfl; rfl
    have hcomp : (g ≫ ν).mapFn a = g.mapFn (ν.mapFn a) := by rw [Scheme.Hom.mapFn_comp]; rfl
    exact hcomp.symm.trans (hgen hg_comp_ν)
  rw [hg_map] at h1
  exact h1.trans (localUnit_iff_of_isOpenImmersion V.ι yV a).symm

/-- Resolution-based Picard-rank closure for `lem:delete` (`main.tex` §11.3, lines 2408–2414):
for an arithmetic candidate `t` with a normal projective compactification
`j : t.r.c.X ⟶ Xbar` (`j ≫ ρXbar = t.r.c.π`) and a smooth projective birational resolution
`ν : S ⟶ Xbar` (`ν ≫ ρXbar = ρS`, `Birat ν`) satisfying `PicardRankLe ρS dimS R`,
`(contractedToDense t.r.c.f).Finite`. -/
theorem ArithmeticCandidate.finite_contractedToDense_of_resolution_picardRank
    (t : ArithmeticCandidate)
    {Xbar S : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar] [AlgebraicGeometry.IsIntegral S]
    (ρXbar : Xbar ⟶ Sp t.K) [IsProjective ρXbar]
    (ρS : S ⟶ Sp t.K) [IsProjective ρS] [Smooth ρS]
    (dimS : topologicalKrullDim S = 2)
    (j : t.r.c.X ⟶ Xbar) [IsOpenImmersion j] (hj : j ≫ ρXbar = t.r.c.π)
    (hnorm : ∀ y : Xbar, IsIntegrallyClosed (Xbar.Os y))
    (ν : S ⟶ Xbar) (hν : ν ≫ ρXbar = ρS) (hν_birat : Birat ν)
    (R : ℕ) (hR : PicardRankLe ρS dimS R) :
    (contractedToDense t.r.c.f).Finite := by
  classical
  have := IsProjective.isQuasiProjective ρXbar
  have := IsQuasiProjective.locallyOfFiniteType ρXbar
  have := LocallyOfFiniteType.isLocallyNoetherian ρXbar
  have := IsProjective.isProper ρXbar
  have := IsProjective.isProper ρS
  have : IsProper (ν ≫ ρXbar) := by rw [hν]; infer_instance
  have : IsProper ν := IsProper.of_comp ν ρXbar
  have : IsDominant ν := hν_birat.isDominant
  have hnt : Nonempty t.r.c.X := ⟨t.r.c.x⟩
  have hdom_j : IsDominant j := by
    rw [isDominant_iff]
    exact j.isOpenMap.isOpen_range.dense ⟨j t.r.c.x, t.r.c.x, rfl⟩
  have hw_ht : ∀ w ∈ contractedToDense t.r.c.f, Order.height (j w) = 1 := fun w hw =>
    (ρXbar.height_eq_of_isOpenImmersion j w).trans (height_contractedToDense_eq_one' t hw)
  have hdimXbar : topologicalKrullDim Xbar = 2 := (dim_open ρXbar j).symm.trans t.r.c.dim
  have hmem_iso_of_ht1 : ∀ y : Xbar, Order.height y = 1 → y ∈ isoLocus ν := by
    intro y hy
    have hcoht : Order.coheight y = 1 := coheight_eq_one_of_height_eq_one ρXbar hdimXbar hy
    have hdvr : IsDiscreteValuationRing (Xbar.presheaf.stalk y) :=
      dvr_of_normal_coheight_one hnorm hcoht
    exact Birat.mem_isoLocus_of_valuationRing hν_birat y
  have hex_D : ∀ w : t.r.c.X, w ∈ contractedToDense t.r.c.f → ∃ s : S, ν s = j w := by
    intro w hw
    have hy_iso : j w ∈ isoLocus ν := hmem_iso_of_ht1 (j w) (hw_ht w hw)
    let V : Xbar.Opens := isoLocus ν
    let U : S.Opens := ν ⁻¹ᵁ V
    let e : U.toScheme ≅ V.toScheme := asIso (ν ∣_ V)
    let yV : V.toScheme := ⟨j w, hy_iso⟩
    refine ⟨U.ι (e.inv yV), ?_⟩
    have h1 : e.hom (e.inv yV) = yV := by
      change (e.inv ≫ e.hom) yV = yV
      rw [e.inv_hom_id]; rfl
    have h2 : (U.ι ≫ ν) (e.inv yV) = V.ι yV := by
      have h3 : U.ι ≫ ν = e.hom ≫ V.ι := (morphismRestrict_ι ν V).symm
      rw [h3, Scheme.Hom.comp_apply]
      change V.ι (e.hom (e.inv yV)) = V.ι yV
      rw [h1]
    rw [Scheme.Hom.comp_apply] at h2
    exact h2
  let D : t.r.c.X → S := fun w =>
    if hw : w ∈ contractedToDense t.r.c.f then (hex_D w hw).choose
    else genericPoint S
  have hD_proj : ∀ w (hw : w ∈ contractedToDense t.r.c.f), ν (D w) = j w := fun w hw => by
    dsimp only [D]; rw [dite_eq_left hw]; exact (hex_D w hw).choose_spec
  have hD_ht : ∀ w (hw : w ∈ contractedToDense t.r.c.f), Order.height (D w) = 1 := fun w hw =>
    (height_and_localUnit_of_mem_isoLocus ρXbar ρS dimS ν hν
      (coheight_eq_one_of_height_eq_one ρXbar hdimXbar (hw_ht w hw))
      (hmem_iso_of_ht1 (j w) (hw_ht w hw)) (hD_proj w hw)).1
  have hD_unique : ∀ (w : t.r.c.X) (hw : w ∈ contractedToDense t.r.c.f) (s : S),
      ν s = j w → s = D w := fun w hw s hs => by
    have hy_iso : j w ∈ isoLocus ν := hmem_iso_of_ht1 (j w) (hw_ht w hw)
    have hD_mem : ν (D w) ∈ isoLocus ν := by rw [hD_proj w hw]; exact hy_iso
    have hmem : s ∈ (⇑ν) ⁻¹' {ν (D w)} := Set.mem_preimage.mpr (hs.trans (hD_proj w hw).symm)
    rw [DML.Extension.fibre_singleton_of_isoLocus ν (D w) hD_mem] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hν_bij : Function.Bijective ν.mapFn := Birat.bijective_mapFn hν_birat
  let eν : Xbar.Fn ≃+* S.Fn := RingEquiv.ofBijective ν.mapFn hν_bij
  let sec : t.r.c.X → S.Fn := fun w =>
    if hw : w ∈ contractedToDense t.r.c.f then S.atGen (primeEquation (D w)) else 1
  have hsec : ∀ w, sec w ≠ 0 := fun w => by
    dsimp only [sec]
    split_ifs with hw
    · exact prime_equation_ne (rank_two ρS dimS) (hD_ht w hw) (genericPoint S)
    · exact one_ne_zero
  have hsec_eq : ∀ w (hw : w ∈ contractedToDense t.r.c.f),
      sec w = S.atGen (primeEquation (D w)) := fun w hw => by
    dsimp only [sec]; rw [dite_eq_left hw]
  apply t.finite_contractedToDense_of_three_functions
  intro hinf
  let w : Fin (R + 3) → t.r.c.X := fun i => (hinf.natEmbedding _ i.val).val
  have hw_mem (i : Fin (R + 3)) : w i ∈ contractedToDense t.r.c.f :=
    (hinf.natEmbedding _ i.val).property
  have hw_inj : Function.Injective w :=
    Subtype.val_injective.comp ((hinf.natEmbedding _).injective.comp Fin.val_injective)
  have hz_inj : Function.Injective (fun i => D (w i)) := by
    intro i₁ i₂ heq
    have h1 : j (w i₁) = j (w i₂) := by
      rw [← hD_proj (w i₁) (hw_mem i₁), ← hD_proj (w i₂) (hw_mem i₂)]
      exact congrArg ν heq
    exact hw_inj (j.isEmbedding.injective h1)
  obtain ⟨a, ha_li, ha_iso⟩ := hR (fun i => D (w i)) hz_inj
  choose v hv_ne hv_loc using fun k => exists_localUnit_of_isomorphic_one (ha_iso k)
  let uS : Fin 3 → S.Fn := fun k => (∏ i : Fin (R + 3), (sec (w i)) ^ (a k i)) / v k
  have huS_ne (k : Fin 3) : uS k ≠ 0 :=
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hsec (w i))) (hv_ne k)
  have hdiv (k : Fin 3) (y : S) (hy : Order.height y = 1) :
      ordPrime ρS dimS y hy (uS k) =
        ∑ i : Fin (R + 3), a k i * divisorMult ρS dimS (primeLine (D (w i))) (sec (w i)) y :=
    ordPrime_div_of_localUnit_coeff_mul (L := fun i => primeLine (D (w i)))
      ρS dimS (fun i => hsec (w i)) (a k) (hv_ne k) (fun y _ => hv_loc k y) hy
  let T : Set t.r.c.X := range w
  have hT_fin : T.Finite := finite_range w
  have hT_sub : T ⊆ contractedToDense t.r.c.f := range_subset_iff.mpr hw_mem
  have hz_height (i : Fin (R + 3)) : Order.height (D (w i)) = 1 := hD_ht (w i) (hw_mem i)
  have hdiag (i : Fin (R + 3)) :
      divisorMult ρS dimS (primeLine (D (w i))) (sec (w i)) (D (w i)) ≠ 0 := by
    rw [hsec_eq (w i) (hw_mem i)]
    exact ne_of_gt (divisorMult_primeLine ρS dimS (hz_height i)).1
  have hoff' (i₁ i₂ : Fin (R + 3)) (hne : i₁ ≠ i₂) :
      divisorMult ρS dimS (primeLine (D (w i₁))) (sec (w i₁)) (D (w i₂)) = 0 := by
    rw [hsec_eq (w i₁) (hw_mem i₁)]
    exact (divisorMult_primeLine ρS dimS (hz_height i₁)).2 (D (w i₂)) (hz_height i₂)
      (fun heq => hne (hz_inj heq.symm))
  have hindS := multiplicative_independent_of_divisor_relation ρS dimS hz_height hdiag hoff'
    huS_ne ha_li hdiv
  let uXbar : Fin 3 → Xbar.Fn := fun k => eν.symm (uS k)
  let u : Fin 3 → t.r.c.X.Fn := fun k => j.mapFn (uXbar k)
  have hu_ne (k : Fin 3) : u k ≠ 0 :=
    (map_ne_zero_iff j.mapFn j.mapFn.injective).mpr
      ((map_ne_zero_iff eν.symm eν.symm.injective).mpr (huS_ne k))
  have hind (e d : Fin 3 →₀ ℕ) (hed : e ≠ d) :
      ¬ ∃ r : t.K, r ≠ 0 ∧ ∏ k : Fin 3, (u k) ^ (e k) = t.r.c.π.spFn r * ∏ k : Fin 3, (u k) ^ (d k) := by
    rintro ⟨r, hr, heq⟩
    apply hindS e d hed
    refine ⟨r, hr, ?_⟩
    have h1 : j.mapFn (∏ k : Fin 3, (uXbar k) ^ (e k)) = ∏ k : Fin 3, (u k) ^ (e k) := by
      rw [map_prod]
      simp only [map_pow, u]
    have h2 : j.mapFn (∏ k : Fin 3, (uXbar k) ^ (d k)) = ∏ k : Fin 3, (u k) ^ (d k) := by
      rw [map_prod]
      simp only [map_pow, u]
    have hsp : j.mapFn (ρXbar.spFn r) = t.r.c.π.spFn r := by
      rw [← j.spFn_comp, hj]
    have hj_eq : j.mapFn (∏ k : Fin 3, (uXbar k) ^ (e k)) =
        j.mapFn (ρXbar.spFn r * ∏ k : Fin 3, (uXbar k) ^ (d k)) := by
      rw [map_mul, h1, hsp, h2]
      exact heq
    have hX_eq : ∏ k : Fin 3, (uXbar k) ^ (e k) =
        ρXbar.spFn r * ∏ k : Fin 3, (uXbar k) ^ (d k) := j.mapFn.injective hj_eq
    have hS_eq := congrArg eν hX_eq
    have hsp_ν : eν (ρXbar.spFn r) = ρS.spFn r := by
      change ν.mapFn (ρXbar.spFn r) = ρS.spFn r
      rw [← ν.spFn_comp, hν]
    simpa only [map_prod, map_mul, map_pow, uXbar, RingEquiv.apply_symm_apply, hsp_ν] using hS_eq
  have hunit (k : Fin 3) (x : t.r.c.X) (hx : x ∉ ⋃ z ∈ T, closure {z}) :
      u k ∈ t.r.c.X.fnLocal x ∧ (u k)⁻¹ ∈ t.r.c.X.fnLocal x := by
    have hloc_x : LocalUnit (j x) (uXbar k) := by
      have : IsNoetherianRing (Xbar.Os (j x)) :=
        (inferInstance : IsNoetherianRing (Xbar.presheaf.stalk (j x)))
      have : IsIntegrallyClosed (Xbar.Os (j x)) := hnorm (j x)
      have hreg_both : ∀ f : Xbar.Fn, f ≠ 0 →
          (∀ y : Xbar, y ⤳ j x → IsDiscreteValuationRing (Xbar.Os y) → LocalUnit y f) →
          LocalUnit (j x) f := by
        intro f hf hdvr_u
        have h1 : (1 : Xbar.Line).Regular (j x) f :=
          LineBundle.Regular.of_dvr fun y hyx hdvr => by
            rw [regular_one]
            obtain ⟨u0, hu0⟩ := hdvr_u y hyx hdvr
            exact ⟨u0.val, hu0⟩
        have h2 : (1 : Xbar.Line).Regular (j x) f⁻¹ :=
          LineBundle.Regular.of_dvr fun y hyx hdvr => by
            rw [regular_one]
            obtain ⟨v0, hv0⟩ := LocalUnit.inv (hdvr_u y hyx hdvr)
            exact ⟨v0.val, hv0⟩
        have hloc1 : LocalUnit (j x) ((1 : Xbar.Line).coeff (j x) * f) :=
          (localUnit_iff (L := (1 : Xbar.Line)) hf).mpr ⟨h1, by rw [inv_one]; exact h2⟩
        rwa [coeff_one, one_mul] at hloc1
      have hdvr_uXbar : ∀ y : Xbar, y ⤳ j x → IsDiscreteValuationRing (Xbar.Os y) →
          LocalUnit y (uXbar k) := by
        intro y hyx hdvr
        have hy_coht : Order.coheight y = 1 := by
          have h1 : ringKrullDim (Xbar.presheaf.stalk y) = Order.coheight y :=
            ringKrullDim_stalk_eq_coheight y
          have h2 : ringKrullDim (Xbar.presheaf.stalk y) = 1 :=
            IsDiscreteValuationRing.ringKrullDim_eq_one (Xbar.Os y)
          rw [h2] at h1
          exact WithBot.coe_injective h1.symm
        have hy_ht : Order.height y = 1 := height_eq_one_of_coheight_eq_one ρXbar hdimXbar hy_coht
        have hy_iso : y ∈ isoLocus ν := hmem_iso_of_ht1 y hy_ht
        have hy_mem : y ∈ range j := by
          have hne : (range j ∩ {y}).Nonempty :=
            mem_closure_iff.mp (specializes_iff_mem_closure.mp hyx)
              (range j) j.isOpenMap.isOpen_range (mem_range_self x)
          obtain ⟨y', hy'_r, hy'_eq⟩ := hne
          rw [← mem_singleton_iff.mp hy'_eq]; exact hy'_r
        obtain ⟨x', rfl⟩ := hy_mem
        have hxx' : x ∈ closure {x'} := by
          rw [mem_closure_iff]
          intro U hU hxU
          have hmem : j x ∈ closure {j x'} := specializes_iff_mem_closure.mp hyx
          obtain ⟨y', hy'U, hy'x'⟩ :=
            mem_closure_iff.mp hmem (j '' U) (j.isOpenMap U hU) ⟨x, hxU, rfl⟩
          obtain ⟨z, hzU, rfl⟩ := hy'U
          exact ⟨z, hzU, j.isEmbedding.injective hy'x'⟩
        let V : Xbar.Opens := isoLocus ν
        let U_iso : S.Opens := ν ⁻¹ᵁ V
        have : Nonempty V.toScheme := ⟨⟨j x', hy_iso⟩⟩
        have : AlgebraicGeometry.IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
        have : IsDominant V.ι := by
          rw [isDominant_iff]; exact V.ι.isOpenMap.isOpen_range.dense ⟨j x', ⟨j x', hy_iso⟩, rfl⟩
        let e_iso : U_iso.toScheme ≅ V.toScheme := asIso (ν ∣_ V)
        let yV : V.toScheme := ⟨j x', hy_iso⟩
        let s : S := U_iso.ι (e_iso.inv yV)
        have hs : ν s = j x' := by
          dsimp only [s]
          have h1 : e_iso.hom (e_iso.inv yV) = yV := by
            change (e_iso.inv ≫ e_iso.hom) yV = yV
            rw [e_iso.inv_hom_id]; rfl
          have h2 : (U_iso.ι ≫ ν) (e_iso.inv yV) = V.ι yV := by
            have h3 : U_iso.ι ≫ ν = e_iso.hom ≫ V.ι := (morphismRestrict_ι ν V).symm
            rw [h3, Scheme.Hom.comp_apply]
            change V.ι (e_iso.hom (e_iso.inv yV)) = V.ι yV
            rw [h1]
          rw [Scheme.Hom.comp_apply] at h2
          exact h2
        obtain ⟨hs_ht, hloc_iff⟩ :=
          height_and_localUnit_of_mem_isoLocus ρXbar ρS dimS ν hν
            hy_coht hy_iso hs
        rw [← hloc_iff (uXbar k)]
        have huX_eq : ν.mapFn (uXbar k) = uS k := eν.apply_symm_apply (uS k)
        rw [huX_eq, ← ordPrime_eq_zero_iff_localUnit ρS dimS hs_ht (huS_ne k), hdiv k s hs_ht]
        apply Finset.sum_eq_zero
        intro i _
        suffices h0 : divisorMult ρS dimS (primeLine (D (w i))) (sec (w i)) s = 0 by
          rw [h0, mul_zero]
        rw [hsec_eq (w i) (hw_mem i)]
        refine (divisorMult_primeLine ρS dimS (hz_height i)).2 s hs_ht ?_
        intro hs_eq
        have hj_eq : j x' = j (w i) :=
          hs.symm.trans ((congrArg ν hs_eq).trans (hD_proj (w i) (hw_mem i)))
        have hx'w : x' = w i := j.isEmbedding.injective hj_eq
        exact hx (mem_iUnion₂.mpr ⟨w i, ⟨i, rfl⟩, hx'w ▸ hxx'⟩)
      exact hreg_both (uXbar k) ((map_ne_zero_iff eν.symm eν.symm.injective).mpr (huS_ne k))
        hdvr_uXbar
    have ⟨u0, hu0⟩ := hloc_x
    have ⟨v0, hv0⟩ := LocalUnit.inv hloc_x
    have hu0_inv : j.mapFn ((uXbar k)⁻¹) = t.r.c.X.toFn x (j.mapOs x v0.val) := by
      rw [← hv0, j.mapFn_toFn]
    refine ⟨?_, ?_⟩
    · rw [show u k = j.mapFn (uXbar k) from rfl, ← hu0, j.mapFn_toFn]
      exact t.r.c.X.toFn_mem x _
    · rw [show (u k)⁻¹ = j.mapFn ((uXbar k)⁻¹) from (map_inv₀ j.mapFn (uXbar k)).symm, hu0_inv]
      exact t.r.c.X.toFn_mem x _
  exact ⟨T, u, hT_fin, hT_sub, hu_ne, hunit, hind⟩

/-- Birational contradiction from a normal projective compactification and smooth projective
birational resolution with `PicardRankLe ρS dimS R`. -/
theorem no_birat_arithmetic_candidate_of_resolution_picardRank
    (t : ArithmeticCandidate) (hb : Birat t.r.c.f)
    {Xbar S : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar] [AlgebraicGeometry.IsIntegral S]
    (ρXbar : Xbar ⟶ Sp t.K) [IsProjective ρXbar]
    (ρS : S ⟶ Sp t.K) [IsProjective ρS] [Smooth ρS]
    (dimS : topologicalKrullDim S = 2)
    (j : t.r.c.X ⟶ Xbar) [IsOpenImmersion j] (hj : j ≫ ρXbar = t.r.c.π)
    (hnorm : ∀ y : Xbar, IsIntegrallyClosed (Xbar.Os y))
    (ν : S ⟶ Xbar) (hν : ν ≫ ρXbar = ρS) (hν_birat : Birat ν)
    (R : ℕ) (hR : PicardRankLe ρS dimS R) :
    False :=
  t.infinite_contractions hb
    (t.finite_contractedToDense_of_resolution_picardRank
      ρXbar ρS dimS j hj hnorm ν hν hν_birat R hR)

end PicardRankClosure

/-! ## Part 3: Smooth projective resolution over arbitrary char-0 fields -/

section SmoothProjectiveResolution

/-- Unconditional construction of a smooth projective integral surface `S` resolving
the projective closure `Y` of any geometrically integral quasi-projective surface
`π : X ⟶ Sp K` over an arbitrary characteristic-zero field `K`. -/
theorem exists_smooth_projective_resolution_of_fg
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] [GeometricallyIntegral π]
    (hd : topologicalKrullDim X = 2) :
    ∃ (S Y : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S)
      (_ : AlgebraicGeometry.IsIntegral Y)
      (ρS : S ⟶ Sp K) (_ : IsProjective ρS) (_ : Smooth ρS)
      (ρY : Y ⟶ Sp K) (_ : IsProjective ρY)
      (r : S ⟶ Y) (_ : IsProjective r) (_ : Birat r)
      (j₀ : X ⟶ Y) (_ : IsOpenImmersion j₀) (_ : IsDominant j₀),
      topologicalKrullDim S = 2 ∧ topologicalKrullDim Y = 2 ∧
      j₀ ≫ ρY = π ∧ r ≫ ρY = ρS := by
  have := qp_noetherian π
  have := IsQuasiProjective.isSeparated π
  obtain ⟨Y, ρY, j₀, hprojY, hgeoY, _, hdom_j₀, hj₀_over, hdimY⟩ := projective_closure π
  have := hprojY
  have := hprojY.isProper
  have := hgeoY
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρY
  have := hdom_j₀
  have hdimY2 : topologicalKrullDim Y = 2 := hdimY.trans hd
  obtain ⟨S, r, hr, _⟩ :=
    exists_resolves_projective ρY isClosed_empty (Set.empty_ne_univ (α := Y))
  have := hr.integral
  have hρS_proj : IsProjective (r ≫ ρY) := hr.projective
  have hρS_sm : Smooth (r ≫ ρY) := hr.snc.smooth
  have hr_birat : Birat r := hr.birat
  have hr_proj : IsProjective r := hr.projective_map
  have := hr.proper_comp
  have := hr_birat.isDominant
  have hdimS : topologicalKrullDim S = 2 := by
    obtain ⟨U, iU, _, _, _, _⟩ := hr_birat
    have : Nonempty U := iU.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion iU
    exact (dim_open (r ≫ ρY) iU).symm.trans ((dim_open ρY (iU ≫ r)).trans hdimY2)
  exact ⟨S, Y, hr.integral, inferInstance, r ≫ ρY, hρS_proj, hρS_sm, ρY, hprojY,
    r, hr_proj, hr_birat, j₀, inferInstance, hdom_j₀, hdimS, hdimY2, hj₀_over, rfl⟩

end SmoothProjectiveResolution

/-! ## Part 4: Global assembly for Theorem 1.2 -/

section Theorem12Assembly

/-- Smooth projective resolution of a normal projective compactification with uniform
Picard-rank bound over `t.K` for every arithmetic candidate (`main.tex` §11.3, lines 2408–2414).
For every arithmetic candidate `t`:
- `j : t.r.c.X ⟶ Xbar` is an open immersion into a **normal** projective integral
  compactification `ρXbar : Xbar ⟶ Sp t.K` (not necessarily smooth, e.g. a quadric cone
  `xy = z^2` compactifies as a normal projective quadric cone),
- `ν : S ⟶ Xbar` is a **smooth** projective birational resolution over `Sp t.K`
  (`ρS = ν ≫ ρXbar`, `Birat ν`, isomorphism over `SmoothLocusPoints ρXbar`), and
- `PicardRankLe ρS dimS R` (`Module.finrank ℚ (Pic(S) ⊗ ℚ) ≤ R` over the finitely
  generated field `t.K / ℚ`, i.e., Néron–Severi + Lang–Néron / Mordell–Weil). -/
def SmoothPicardCompactificationProperty : Prop :=
  ∀ t : ArithmeticCandidate,
    ∃ (Xbar S : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral Xbar)
      (_ : AlgebraicGeometry.IsIntegral S)
      (ρXbar : Xbar ⟶ Sp t.K) (_ : IsProjective ρXbar)
      (ρS : S ⟶ Sp t.K) (_ : IsProjective ρS) (_ : Smooth ρS)
      (j : t.r.c.X ⟶ Xbar) (_ : IsOpenImmersion j)
      (ν : S ⟶ Xbar) (_ : Birat ν)
      (dimS : topologicalKrullDim S = 2) (R : ℕ),
      j ≫ ρXbar = t.r.c.π ∧
      ν ≫ ρXbar = ρS ∧
      (∀ y : Xbar, IsIntegrallyClosed (Xbar.Os y)) ∧
      (∀ y : Xbar, y ∈ SmoothLocusPoints ρXbar → y ∈ isoLocus ν) ∧
      PicardRankLe ρS dimS R

/-- `SmoothPicardCompactificationProperty` rules out every birational arithmetic candidate. -/
theorem no_birat_arithmetic_candidate_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty)
    (t : ArithmeticCandidate) (hb : Birat t.r.c.f) : False := by
  obtain ⟨Xbar, S, _, _, ρXbar, _, ρS, _, _, j, _, ν, hν_birat, dimS, R, hj, hν, hnorm, _, hR⟩ :=
    hpic t
  exact no_birat_arithmetic_candidate_of_resolution_picardRank t hb
    ρXbar ρS dimS j hj hnorm ν hν hν_birat R hR

/-- `SmoothPicardCompactificationProperty` supplies the exact one-step reduction
hypothesis of `BiratTheorem.lean`. -/
theorem oneStep_reduction_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty) :
    ∀ t : ArithmeticCandidate, Birat t.r.c.f →
      (oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite := by
  intro t _ _
  obtain ⟨Xbar, S, _, _, ρXbar, _, ρS, _, _, j, _, ν, hν_birat, dimS, R, hj, hν, hnorm, _, hR⟩ :=
    hpic t
  exact t.finite_contractedToDense_of_resolution_picardRank
    ρXbar ρS dimS j hj hnorm ν hν hν_birat R hR

/-- Theorem 1.2 (scheme form), conditional on `SmoothPicardCompactificationProperty`:
for any characteristic-zero field `K`, integral quasi-projective surface `π : X ⟶ Sp K`,
and birational endomorphism `f : X ⟶ X` over `Sp K`, `SchemeDML f` holds. -/
theorem birat_morphism_scheme_dml_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    SchemeDML f :=
  birational_surface_theorem_of_oneStep_reduction
    (oneStep_reduction_of_smoothPicard hpic) π hdim f hf hb

/-- Theorem 1.2 (field form), conditional on `SmoothPicardCompactificationProperty`:
for any characteristic-zero field `K`, integral quasi-projective surface `π : X ⟶ Sp K`,
and birational endomorphism `f : X ⟶ X` over `Sp K`, `FieldDML π f hf` holds. -/
theorem birat_morphism_field_dml_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf :=
  birational_field_theorem_of_oneStep_reduction
    (oneStep_reduction_of_smoothPicard hpic) π hdim f hf hb

/-- Unconditional one-step contraction finiteness (Hodge index + `nOne_finite`). -/
theorem birat_oneStep_contracted_finite (t : ArithmeticCandidate) (hb : Birat t.r.c.f) :
    (oneStepContracted t.r.c.f).Finite :=
  t.finite_oneStepContracted hb

/-- Unconditional Theorem 1.2 (scheme form) reduced to the one-step contraction implication. -/
theorem birat_morphism_scheme_dml_of_oneStep_reduction
    (hred : ∀ t : ArithmeticCandidate, Birat t.r.c.f →
      (oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    SchemeDML f :=
  birational_surface_theorem_of_oneStep_reduction hred π hdim f hf hb

/-- Unconditional Theorem 1.2 (field form) reduced to the one-step contraction implication. -/
theorem birat_morphism_field_dml_of_oneStep_reduction
    (hred : ∀ t : ArithmeticCandidate, Birat t.r.c.f →
      (oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf :=
  birational_field_theorem_of_oneStep_reduction hred π hdim f hf hb

end Theorem12Assembly

end DML
