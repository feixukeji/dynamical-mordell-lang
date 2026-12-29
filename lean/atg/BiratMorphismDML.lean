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
2. `ArithmeticCandidate.finite_contractedToDense_of_smooth_picardRank`:
   instantiates all hypotheses (`hsec`, `hpos`, `hsupp`, `hoff`, `hpic`) of
   `ArithmeticCandidate.finite_contractedToDense_of_picard_rank` from a smooth
   projective compactification `j : t.r.c.X ⟶ S` over `Sp t.K` with `PicardRankLe ρ dimS R`.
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
   closed field (numerical equivalence), whereas `PicardRankLe ρ dimS R` over the
   finitely generated field `t.K / ℚ` requires bounding `Pic^0(S) ⊗ ℚ` (the rational
   points of the Picard variety of `S` over `t.K`), which is not yet in Mathlib or OAI.
2. **Singular normal compactification descent**: an `ArithmeticCandidate` surface
   `t.r.c.X` is normal (`t.r.c.normal`) rather than necessarily smooth, so embedding
   into a smooth projective `S` over `t.K` requires generalizing `BiratThreeUnits`
   from an open immersion `j : t.r.c.X ⟶ S` to a smooth projective resolution
   `r : S ⟶ Y` (`j₀ : t.r.c.X ⟶ Y`) via `O_{X,x} = ⋂_{ht p = 1} O_{X,p}`.
-/

@[expose] public noncomputable section

namespace DML

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Picard DML.Ramification DML.HodgeIndex

/-! ## Part 1: Picard-rank predicate and trivialization to local units -/

section PicardRank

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

/-- Smooth compactification with uniform Picard-rank bound over `t.K` for every
arithmetic candidate. This is the exact remaining bridge needed to deduce
unconditional Theorem 1.2 from `BiratTheorem` and `BiratThreeUnits`:
- existence of a smooth projective compactification `j : t.r.c.X ⟶ S` over `Sp t.K`
  (requiring smooth-locus / normal-surface descent when `t.r.c.X` is singular), and
- `PicardRankLe ρ dimS R` (`Module.finrank ℚ (Pic(S) ⊗ ℚ) ≤ R` over the finitely
  generated field `t.K / ℚ`, i.e., Néron–Severi + Lang–Néron / Mordell–Weil). -/
def SmoothPicardCompactificationProperty : Prop :=
  ∀ t : ArithmeticCandidate,
    ∃ (S : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S)
      (ρ : S ⟶ Sp t.K) (_ : IsProjective ρ) (_ : Smooth ρ)
      (dimS : topologicalKrullDim S = 2)
      (j : t.r.c.X ⟶ S) (_ : IsOpenImmersion j) (R : ℕ),
      j ≫ ρ = t.r.c.π ∧ PicardRankLe ρ dimS R

/-- `SmoothPicardCompactificationProperty` rules out every birational arithmetic candidate. -/
theorem no_birat_arithmetic_candidate_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty)
    (t : ArithmeticCandidate) (hb : Birat t.r.c.f) : False := by
  obtain ⟨S, _, ρ, _, _, dimS, j, _, R, hj, hR⟩ := hpic t
  exact no_birat_arithmetic_candidate_of_smooth_picardRank t hb ρ dimS j hj R hR

/-- `SmoothPicardCompactificationProperty` supplies the exact one-step reduction
hypothesis of `BiratTheorem.lean`. -/
theorem oneStep_reduction_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty) :
    ∀ t : ArithmeticCandidate, Birat t.r.c.f →
      (oneStepContracted t.r.c.f).Finite → (contractedToDense t.r.c.f).Finite := by
  intro t hb _
  obtain ⟨S, _, ρ, _, _, dimS, j, _, R, hj, hR⟩ := hpic t
  exact t.finite_contractedToDense_of_smooth_picardRank ρ dimS j hj R hR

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
