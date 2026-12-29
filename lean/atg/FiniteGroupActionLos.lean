import FiniteGroupActionRigidity

/-!
# Field transport and ultraproduct polynomial descent toolkit

Provides the two foundational layers for `FiniteGroupActionAssembly.lean`:
- **Section 1 (`FieldTransport`)**: transport of `PlanePoly`, `PlaneFunc`, and `PlaneRatMap` along
  any injective ring homomorphism `ι : K →+* L`, preserving dominance (`jacobian ≠ 0`), `planeId`,
  `ratComp`, `group2Trans`, `IsGroupTranslate`, `IsGroupTranslateEndo`, and `IsCurveProjection`.
- **Section 2 (`UltraDescentToolkit`)**: bounded-degree lifting and Łoś transfer between
  `ℕ → PlanePoly ℂ` and `PlanePoly (UltraField 𝒰)`, including `jacobianNumPoly`, `compPolyNum`,
  `homPolyClear`, and `aevalRat_div_ofFrac_mul_den`.
-/

noncomputable section

namespace DML.PlaneModelsCover.FiniteGroupAction

open Filter

/-! ### Section 1: Field transport along an injective ring homomorphism `ι : K →+* L` -/

section FieldTransport

/-- Transport a plane polynomial `K[X₀, X₁]` along a ring homomorphism `ι : K →+* L`. -/
def mapPlanePoly {K L : Type*} [Field K] [Field L] (ι : K →+* L) : PlanePoly K →+* PlanePoly L :=
  MvPolynomial.map ι

lemma mapPlanePoly_injective {K L : Type*} [Field K] [Field L]
    {ι : K →+* L} (hι : Function.Injective ι) : Function.Injective (mapPlanePoly ι) := by
  intro P Q hPQ
  ext m
  have hm := congr_arg (fun R : PlanePoly L => R.coeff m) hPQ
  simp only [mapPlanePoly, MvPolynomial.coeff_map] at hm
  exact hι hm

lemma mapPlanePoly_ne_zero {K L : Type*} [Field K] [Field L]
    {ι : K →+* L} (hι : Function.Injective ι) {P : PlanePoly K} (hP : P ≠ 0) :
    mapPlanePoly ι P ≠ 0 :=
  fun h0 => hP (mapPlanePoly_injective hι (h0.trans (map_zero _).symm))

lemma mapPlanePoly_pderiv {K L : Type*} [Field K] [Field L] (ι : K →+* L) (i : Fin 2) (P : PlanePoly K) :
    MvPolynomial.pderiv i (mapPlanePoly ι P) = mapPlanePoly ι (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [mapPlanePoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    simp only [map_mul, map_add, hp]
    congr 1
    congr 1
    by_cases hij : i = j
    · subst hij; simp [mapPlanePoly, MvPolynomial.pderiv_X]
    · simp [mapPlanePoly, MvPolynomial.pderiv_X, hij]

/-- Transport a rational function `PlaneFunc K = FractionRing (PlanePoly K)` along an injective
field homomorphism `ι : K →+* L`. -/
def mapPlaneFunc {K L : Type*} [Field K] [Field L] (ι : K →+* L) (hι : Function.Injective ι) :
    PlaneFunc K →+* PlaneFunc L :=
  IsLocalization.map (M := nonZeroDivisors (PlanePoly K)) (T := nonZeroDivisors (PlanePoly L))
    (PlaneFunc L) (mapPlanePoly ι) (by
      intro y hy
      have hne : (y : PlanePoly K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (mapPlanePoly_ne_zero hι hne))

lemma mapPlaneFunc_toFunc {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (P : PlanePoly K) :
    mapPlaneFunc ι hι (toFunc P) = toFunc (mapPlanePoly ι P) := by
  exact IsLocalization.map_eq (M := nonZeroDivisors (PlanePoly K)) (T := nonZeroDivisors (PlanePoly L))
    (S := PlaneFunc K) (Q := PlaneFunc L) (g := mapPlanePoly ι) _ P

lemma mapPlaneFunc_algebraMap {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (c : K) :
    mapPlaneFunc ι hι (algebraMap K (PlaneFunc K) c) = algebraMap L (PlaneFunc L) (ι c) := by
  have hK : algebraMap K (PlaneFunc K) c = toFunc (MvPolynomial.C c) := by
    change algebraMap K (PlaneFunc K) c = algebraMap (PlanePoly K) (PlaneFunc K) (MvPolynomial.C c)
    rw [IsScalarTower.algebraMap_apply K (PlanePoly K) (PlaneFunc K) c, MvPolynomial.algebraMap_eq]
  have hL : algebraMap L (PlaneFunc L) (ι c) = toFunc (MvPolynomial.C (ι c)) := by
    change algebraMap L (PlaneFunc L) (ι c) = algebraMap (PlanePoly L) (PlaneFunc L) (MvPolynomial.C (ι c))
    rw [IsScalarTower.algebraMap_apply L (PlanePoly L) (PlaneFunc L) (ι c), MvPolynomial.algebraMap_eq]
  rw [hK, hL, mapPlaneFunc_toFunc]
  congr 1
  simp [mapPlanePoly]

lemma mapPlaneFunc_ofFrac {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (P Q : PlanePoly K) :
    mapPlaneFunc ι hι (ofFrac P Q) = ofFrac (mapPlanePoly ι P) (mapPlanePoly ι Q) := by
  unfold ofFrac
  rw [map_div₀, mapPlaneFunc_toFunc, mapPlaneFunc_toFunc]

lemma mapPlaneFunc_injective {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) : Function.Injective (mapPlaneFunc ι hι) := by
  intro u v huv
  obtain ⟨P, Q, hQ, hPu, _⟩ := exists_relPrime_frac u
  obtain ⟨P', Q', hQ', hPv, _⟩ := exists_relPrime_frac v
  rw [hPu, hPv] at huv ⊢
  change mapPlaneFunc ι hι (ofFrac P Q) = mapPlaneFunc ι hι (ofFrac P' Q') at huv
  change ofFrac P Q = ofFrac P' Q'
  rw [mapPlaneFunc_ofFrac, mapPlaneFunc_ofFrac, ofFrac_eq_iff
    (mapPlanePoly_ne_zero hι hQ) (mapPlanePoly_ne_zero hι hQ')] at huv
  have heq : mapPlanePoly ι (P * Q') = mapPlanePoly ι (P' * Q) := by
    rw [map_mul, map_mul]; exact huv
  exact (ofFrac_eq_iff hQ hQ').mpr (mapPlanePoly_injective hι heq)

lemma mapPlaneFunc_pderivFunc {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (i : Fin 2) (u : PlaneFunc K) :
    pderivFunc i (mapPlaneFunc ι hι u) = mapPlaneFunc ι hι (pderivFunc i u) := by
  obtain ⟨P, Q, hQ, rfl, _⟩ := exists_relPrime_frac u
  change pderivFunc i (mapPlaneFunc ι hι (ofFrac P Q)) = mapPlaneFunc ι hι (pderivFunc i (ofFrac P Q))
  rw [mapPlaneFunc_ofFrac, pderivFunc_ofFrac i (mapPlanePoly_ne_zero hι hQ),
    pderivFunc_ofFrac i hQ, mapPlaneFunc_ofFrac]
  simp only [ofFrac, map_sub, map_mul, map_pow, mapPlanePoly_pderiv]

lemma mapPlaneFunc_aevalRat {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (f : PlaneRatMap K) (P : PlanePoly K) :
    aevalRat (mapPlaneFunc ι hι f.1, mapPlaneFunc ι hι f.2) (mapPlanePoly ι P) =
    mapPlaneFunc ι hι (aevalRat f P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [mapPlanePoly, MvPolynomial.map_C, aevalRat_C, aevalRat_C, mapPlaneFunc_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases j
    · simp only [Fin.zero_eta, mapPlanePoly, MvPolynomial.map_X, aevalRat_X0]
    · simp only [Fin.mk_one, mapPlanePoly, MvPolynomial.map_X, aevalRat_X1]

/-- Transport a plane rational map `PlaneRatMap K` along an injective field homomorphism `ι : K →+* L`. -/
def mapPlaneRatMap {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (f : PlaneRatMap K) : PlaneRatMap L :=
  (mapPlaneFunc ι hι f.1, mapPlaneFunc ι hι f.2)

lemma jacobian_mapPlaneRatMap {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (f : PlaneRatMap K) :
    jacobian (mapPlaneRatMap ι hι f) = mapPlaneFunc ι hι (jacobian f) := by
  unfold jacobian
  dsimp only [mapPlaneRatMap, ratTuple]
  rw [map_sub, map_mul, map_mul,
    mapPlaneFunc_pderivFunc, mapPlaneFunc_pderivFunc,
    mapPlaneFunc_pderivFunc, mapPlaneFunc_pderivFunc]

lemma jacobian_mapPlaneRatMap_ne_zero {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) {f : PlaneRatMap K} (hf : jacobian f ≠ 0) :
    jacobian (mapPlaneRatMap ι hι f) ≠ 0 := by
  rw [jacobian_mapPlaneRatMap]
  exact fun h0 => hf (mapPlaneFunc_injective ι hι (h0.trans (map_zero _).symm))

lemma mapPlaneRatMap_planeId {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) :
    mapPlaneRatMap ι hι (planeId K) = planeId L := by
  apply Prod.ext <;> dsimp only [mapPlaneRatMap, planeId] <;>
    rw [mapPlaneFunc_toFunc] <;> congr 1 <;> simp [mapPlanePoly]

lemma mapPlaneRatMap_ratPullback {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (ι : K →+* L) (hι : Function.Injective ι) (f : PlaneRatMap K) (hf : jacobian f ≠ 0) (u : PlaneFunc K) :
    ratPullback (mapPlaneRatMap ι hι f) (jacobian_mapPlaneRatMap_ne_zero ι hι hf) (mapPlaneFunc ι hι u) =
    mapPlaneFunc ι hι (ratPullback f hf u) := by
  obtain ⟨P, Q, hQ, rfl, _⟩ := exists_relPrime_frac u
  change ratPullback (mapPlaneRatMap ι hι f) (jacobian_mapPlaneRatMap_ne_zero ι hι hf)
      (mapPlaneFunc ι hι (ofFrac P Q)) = mapPlaneFunc ι hι (ratPullback f hf (ofFrac P Q))
  rw [mapPlaneFunc_ofFrac, ratPullback_ofFrac _ _ _ _ (mapPlanePoly_ne_zero hι hQ),
    ratPullback_ofFrac _ _ _ _ hQ, map_div₀]
  dsimp only [mapPlaneRatMap]
  rw [mapPlaneFunc_aevalRat ι hι f P, mapPlaneFunc_aevalRat ι hι f Q]

lemma mapPlaneRatMap_ratComp {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (ι : K →+* L) (hι : Function.Injective ι) (f g : PlaneRatMap K) (hg : jacobian g ≠ 0) :
    ratComp (mapPlaneRatMap ι hι f) (mapPlaneRatMap ι hι g) (jacobian_mapPlaneRatMap_ne_zero ι hι hg) =
    mapPlaneRatMap ι hι (ratComp f g hg) := by
  apply Prod.ext <;> dsimp only [ratComp, mapPlaneRatMap] <;>
    exact mapPlaneRatMap_ratPullback ι hι g hg _

lemma mapPlaneRatMap_isBirationalInv {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (ι : K →+* L) (hι : Function.Injective ι) {Φ Ψ : PlaneRatMap K}
    (hinv : IsBirationalInv Φ Ψ) :
    IsBirationalInv (mapPlaneRatMap ι hι Φ) (mapPlaneRatMap ι hι Ψ) := by
  refine ⟨jacobian_mapPlaneRatMap_ne_zero ι hι hinv.1,
    jacobian_mapPlaneRatMap_ne_zero ι hι hinv.2.1, ?_, ?_⟩
  · exact (mapPlaneRatMap_ratComp ι hι Ψ Φ hinv.1).trans (by rw [hinv.2.2.1, mapPlaneRatMap_planeId])
  · exact (mapPlaneRatMap_ratComp ι hι Φ Ψ hinv.2.1).trans (by rw [hinv.2.2.2, mapPlaneRatMap_planeId])

lemma isGroupTranslate_mapPlaneRatMap {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) {ty : Group2Type} {τ : PlaneRatMap K}
    (hτ : IsGroupTranslate ty τ) : IsGroupTranslate ty (mapPlaneRatMap ι hι τ) := by
  cases ty with
  | Ga2 =>
    obtain ⟨c₀, c₁, rfl⟩ := hτ
    exact ⟨ι c₀, ι c₁, by
      apply Prod.ext <;> dsimp only [mapPlaneRatMap] <;>
        rw [mapPlaneFunc_toFunc] <;> congr 1 <;> simp [mapPlanePoly]⟩
  | GaGm =>
    obtain ⟨c₀, c₁, hc₁, rfl⟩ := hτ
    exact ⟨ι c₀, ι c₁, fun h0 => hc₁ (hι (h0.trans (map_zero ι).symm)), by
      apply Prod.ext <;> dsimp only [mapPlaneRatMap] <;>
        rw [mapPlaneFunc_toFunc] <;> congr 1 <;> simp [mapPlanePoly]⟩
  | Gm2 =>
    obtain ⟨c₀, c₁, hc₀, hc₁, rfl⟩ := hτ
    exact ⟨ι c₀, ι c₁, fun h0 => hc₀ (hι (h0.trans (map_zero ι).symm)),
      fun h0 => hc₁ (hι (h0.trans (map_zero ι).symm)), by
      apply Prod.ext <;> dsimp only [mapPlaneRatMap] <;>
        rw [mapPlaneFunc_toFunc] <;> congr 1 <;> simp [mapPlanePoly]⟩

/-- Transport a `Group2Endo` along an injective field homomorphism `ι : K →+* L`. -/
def mapGroup2Endo {K L : Type*} [Field K] [Field L] (ι : K →+* L) (hι : Function.Injective ι) :
    Group2Endo K → Group2Endo L
  | .ga2 a b c d hdet =>
    .ga2 (ι a) (ι b) (ι c) (ι d) (fun h0 => hdet (hι (by
      simpa [map_sub, map_mul] using h0.trans (map_zero ι).symm)))
  | .gagm a c₁ m ha hc₁ hm =>
    .gagm (ι a) (ι c₁) m (fun h0 => ha (hι (h0.trans (map_zero ι).symm)))
      (fun h0 => hc₁ (hι (h0.trans (map_zero ι).symm))) hm
  | .gm2 c₀ c₁ m n p q hc₀ hc₁ hdet =>
    .gm2 (ι c₀) (ι c₁) m n p q (fun h0 => hc₀ (hι (h0.trans (map_zero ι).symm)))
      (fun h0 => hc₁ (hι (h0.trans (map_zero ι).symm))) hdet

lemma mapGroup2Endo_ty {K L : Type*} [Field K] [Field L] (ι : K →+* L) (hι : Function.Injective ι)
    (E : Group2Endo K) : (mapGroup2Endo ι hι E).ty = E.ty := by cases E <;> rfl

lemma mapGroup2Endo_toRatMap {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (hι : Function.Injective ι) (E : Group2Endo K) :
    mapPlaneRatMap ι hι E.toRatMap = (mapGroup2Endo ι hι E).toRatMap := by
  cases E with
  | ga2 a b c d hdet =>
    apply Prod.ext <;> dsimp only [mapGroup2Endo, Group2Endo.toRatMap, mapPlaneRatMap] <;>
      rw [mapPlaneFunc_toFunc] <;> congr 1 <;> simp [mapPlanePoly]
  | gagm a c₁ m ha hc₁ hm =>
    apply Prod.ext
    · dsimp only [mapGroup2Endo, Group2Endo.toRatMap, mapPlaneRatMap]
      rw [mapPlaneFunc_toFunc]; congr 1; simp [mapPlanePoly]
    · dsimp only [mapGroup2Endo, Group2Endo.toRatMap, mapPlaneRatMap, intPowFunc]
      cases m with
      | ofNat n =>
        change mapPlaneFunc ι hι (toFunc (MvPolynomial.C c₁) * toFunc (MvPolynomial.X 1) ^ (n : ℤ)) =
          toFunc (MvPolynomial.C (ι c₁)) * toFunc (MvPolynomial.X 1) ^ (n : ℤ)
        rw [zpow_natCast, zpow_natCast, map_mul, mapPlaneFunc_toFunc, map_pow, mapPlaneFunc_toFunc]
        have hX1 : mapPlanePoly ι (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 := by simp [mapPlanePoly]
        have hC : mapPlanePoly ι (MvPolynomial.C c₁) = MvPolynomial.C (ι c₁) := by simp [mapPlanePoly]
        rw [hX1, hC]
      | negSucc n =>
        change mapPlaneFunc ι hι (toFunc (MvPolynomial.C c₁) * (toFunc (MvPolynomial.X 1) ^ (n + 1))⁻¹) =
          toFunc (MvPolynomial.C (ι c₁)) * (toFunc (MvPolynomial.X 1) ^ (n + 1))⁻¹
        rw [map_mul, map_inv₀, mapPlaneFunc_toFunc, map_pow, mapPlaneFunc_toFunc]
        have hX1 : mapPlanePoly ι (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 := by simp [mapPlanePoly]
        have hC : mapPlanePoly ι (MvPolynomial.C c₁) = MvPolynomial.C (ι c₁) := by simp [mapPlanePoly]
        rw [hX1, hC]
  | gm2 c₀ c₁ m n p q hc₀ hc₁ hdet =>
    have hz : ∀ (i : Fin 2) (z : ℤ),
        mapPlaneFunc ι hι (intPowFunc (MvPolynomial.X i) z) =
        intPowFunc (MvPolynomial.X i) z := fun i z => by
      unfold intPowFunc
      cases z with
      | ofNat k =>
        change mapPlaneFunc ι hι (toFunc (MvPolynomial.X i) ^ (k : ℤ)) = toFunc (MvPolynomial.X i) ^ (k : ℤ)
        rw [zpow_natCast, zpow_natCast, map_pow, mapPlaneFunc_toFunc]
        congr 1; simp [mapPlanePoly]
      | negSucc k =>
        change mapPlaneFunc ι hι ((toFunc (MvPolynomial.X i) ^ (k + 1))⁻¹) = (toFunc (MvPolynomial.X i) ^ (k + 1))⁻¹
        rw [map_inv₀, map_pow, mapPlaneFunc_toFunc]
        congr 1; congr 1; simp [mapPlanePoly]
    apply Prod.ext <;> dsimp only [mapGroup2Endo, Group2Endo.toRatMap, mapPlaneRatMap] <;>
      simp only [map_mul, mapPlaneFunc_toFunc, hz] <;>
      congr 1 <;> simp [mapPlanePoly]

lemma isGroupTranslateEndo_mapPlaneRatMap {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (ι : K →+* L) (hι : Function.Injective ι) {h : PlaneRatMap K}
    (hg : IsGroupTranslateEndo h) : IsGroupTranslateEndo (mapPlaneRatMap ι hι h) := by
  obtain ⟨E, τ, Φ, Ψ, hτ, hΦ, hΨ, hh, hΦΨ, hconj⟩ := hg
  have hτ' : IsGroupTranslate (mapGroup2Endo ι hι E).ty (mapPlaneRatMap ι hι τ) := by
    rw [mapGroup2Endo_ty]; exact isGroupTranslate_mapPlaneRatMap ι hι hτ
  refine ⟨mapGroup2Endo ι hι E, mapPlaneRatMap ι hι τ, mapPlaneRatMap ι hι Φ, mapPlaneRatMap ι hι Ψ,
    hτ', jacobian_mapPlaneRatMap_ne_zero ι hι hΦ, jacobian_mapPlaneRatMap_ne_zero ι hι hΨ,
    jacobian_mapPlaneRatMap_ne_zero ι hι hh, mapPlaneRatMap_isBirationalInv ι hι hΦΨ, ?_⟩
  have h1 := mapPlaneRatMap_ratComp ι hι Φ h hh
  have h2 := mapPlaneRatMap_ratComp ι hι (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ
  have h3 := mapPlaneRatMap_ratComp ι hι τ E.toRatMap E.jacobian_ne_zero
  calc ratComp (mapPlaneRatMap ι hι Φ) (mapPlaneRatMap ι hι h) (jacobian_mapPlaneRatMap_ne_zero ι hι hh)
      = mapPlaneRatMap ι hι (ratComp Φ h hh) := h1
    _ = mapPlaneRatMap ι hι (ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ) := by rw [hconj]
    _ = ratComp (mapPlaneRatMap ι hι (ratComp τ E.toRatMap E.jacobian_ne_zero)) (mapPlaneRatMap ι hι Φ)
          (jacobian_mapPlaneRatMap_ne_zero ι hι hΦ) := h2.symm
    _ = ratComp (ratComp (mapPlaneRatMap ι hι τ) (mapPlaneRatMap ι hι E.toRatMap)
          (jacobian_mapPlaneRatMap_ne_zero ι hι E.jacobian_ne_zero)) (mapPlaneRatMap ι hι Φ)
          (jacobian_mapPlaneRatMap_ne_zero ι hι hΦ) := by rw [h3]
    _ = ratComp (ratComp (mapPlaneRatMap ι hι τ) (mapGroup2Endo ι hι E).toRatMap
          (mapGroup2Endo ι hι E).jacobian_ne_zero) (mapPlaneRatMap ι hι Φ)
          (jacobian_mapPlaneRatMap_ne_zero ι hι hΦ) :=
          by
            have h4 : ratComp (mapPlaneRatMap ι hι τ) (mapPlaneRatMap ι hι E.toRatMap)
                (jacobian_mapPlaneRatMap_ne_zero ι hι E.jacobian_ne_zero) =
                ratComp (mapPlaneRatMap ι hι τ) (mapGroup2Endo ι hι E).toRatMap
                (mapGroup2Endo ι hι E).jacobian_ne_zero :=
              ratComp_congr_right _ _ (mapGroup2Endo_toRatMap ι hι E)
            exact congrArg (fun x => ratComp x (mapPlaneRatMap ι hι Φ) (jacobian_mapPlaneRatMap_ne_zero ι hι hΦ)) h4

lemma isCurveProjection_mapPlaneRatMap {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (ι : K →+* L) (hι : Function.Injective ι) {h : PlaneRatMap K} (hh : jacobian h ≠ 0)
    (hcp : IsCurveProjection h hh) :
    IsCurveProjection (mapPlaneRatMap ι hι h) (jacobian_mapPlaneRatMap_ne_zero ι hι hh) := by
  obtain ⟨u, P_g, Q_g, hu_nc, hQg, hcp_eq⟩ := hcp
  refine ⟨mapPlaneFunc ι hι u, P_g.map ι, Q_g.map ι, ?_, ?_, ?_⟩
  · intro c hc
    have hdp0 : pderivFunc 0 (mapPlaneFunc ι hι u) = 0 := by
      rw [hc, pderivFunc_const]
    have hdp1 : pderivFunc 1 (mapPlaneFunc ι hι u) = 0 := by
      rw [hc, pderivFunc_const]
    have hdpK : pderivFunc 0 u = 0 ∧ pderivFunc 1 u = 0 := by
      have h0 : mapPlaneFunc ι hι (pderivFunc 0 u) = mapPlaneFunc ι hι 0 := by
        rw [← mapPlaneFunc_pderivFunc, map_zero]; exact hdp0
      have h1 : mapPlaneFunc ι hι (pderivFunc 1 u) = mapPlaneFunc ι hι 0 := by
        rw [← mapPlaneFunc_pderivFunc, map_zero]; exact hdp1
      exact ⟨mapPlaneFunc_injective ι hι h0, mapPlaneFunc_injective ι hι h1⟩
    obtain ⟨cK, hcK⟩ := planeFunc_pderiv_both_zero_eq_C u hdpK.1 hdpK.2
    exact hu_nc cK hcK
  · intro h0
    apply hQg
    ext m
    have hm := congr_arg (fun r : Polynomial L => r.coeff m) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    rw [Polynomial.coeff_zero]
    exact hι (hm.trans (map_zero ι).symm)
  · rw [mapPlaneRatMap_ratPullback ι hι h hh u, hcp_eq]
    have haeval_map : ∀ (R : Polynomial K),
        Polynomial.aeval (mapPlaneFunc ι hι u) (R.map ι) =
        mapPlaneFunc ι hι (Polynomial.aeval u R) := fun R => by
      induction R using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          map_mul, map_pow, mapPlaneFunc_algebraMap]
    rw [haeval_map P_g, haeval_map Q_g, map_div₀]

end FieldTransport

/-! ### Section 2: Ultraproduct polynomial descent toolkit (`UltraField 𝒰 → ℂ`) -/

section UltraDescentToolkit

lemma coeff_eq_zero_of_deg_lt {k : Type*} [CommRing k] {B : ℕ} {P : PlanePoly k}
    (hP : P.totalDegree ≤ B) {m : Fin 2 →₀ ℕ} (hm : ¬ (m 0 + m 1 ≤ B)) :
    P.coeff m = 0 := by
  by_contra hne
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [sum_fin2_eq] at hle
  omega

lemma compPolyDen_ne_zero {k : Type*} [CommRing k] [IsDomain k] (D₁ : ℕ) {s₁ s₂ : PlanePoly k}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) : compPolyDen D₁ s₁ s₂ ≠ 0 :=
  mul_ne_zero (pow_ne_zero D₁ hs₁) (pow_ne_zero D₁ hs₂)

lemma liftPolySeq_eq_of_le (𝒰 : Ultrafilter ℕ) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (P : ℕ → PlanePoly ℂ) (hP : ∀ n, (P n).totalDegree ≤ D₁) :
    liftPolySeq 𝒰 D₂ P = liftPolySeq 𝒰 D₁ P := by
  ext m
  by_cases hm : m 0 + m 1 ≤ D₁
  · rw [liftPolySeq_coeff 𝒰 D₂ P m (fun n => (hP n).trans hD),
      liftPolySeq_coeff 𝒰 D₁ P m hP]
  · rw [liftPolySeq_coeff_eq_mk 𝒰 D₂ P (fun n => (hP n).trans hD) m,
      coeff_eq_zero_of_deg_lt (liftPolySeq_totalDegree_le 𝒰 D₁ P hP) hm]
    have h0 : UltraField.mk 𝒰 (fun n => (P n).coeff m) = 0 := by
      have : (fun n => (P n).coeff m) = (fun _ => (0 : ℂ)) := funext fun n => coeff_eq_zero_of_deg_lt (hP n) hm
      rw [this]; rfl
    exact h0

lemma liftPolySeq_ofConst (𝒰 : Ultrafilter ℕ) (D : ℕ) (P : PlanePoly ℂ) (hP : P.totalDegree ≤ D) :
    liftPolySeq 𝒰 D (fun _ => P) = MvPolynomial.map (UltraField.diagRingHom 𝒰) P := by
  ext m
  rw [liftPolySeq_coeff_eq_mk 𝒰 D (fun _ => P) (fun _ => hP) m, MvPolynomial.coeff_map]
  by_cases hm : m 0 + m 1 ≤ D
  · rfl
  · rw [coeff_eq_zero_of_deg_lt hP hm, map_zero]
    rfl

lemma liftPolySeq_X (𝒰 : Ultrafilter ℕ) (D : ℕ) (hD : 1 ≤ D) (i : Fin 2) :
    liftPolySeq 𝒰 D (fun _ => (MvPolynomial.X i : PlanePoly ℂ)) = MvPolynomial.X i := by
  have hdeg : (MvPolynomial.X i : PlanePoly ℂ).totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree_X]; exact hD
  rw [liftPolySeq_ofConst 𝒰 D (MvPolynomial.X i) hdeg]
  simp [MvPolynomial.map_X]

lemma liftPolySeq_C (𝒰 : Ultrafilter ℕ) (D : ℕ) (c : ℕ → ℂ) :
    liftPolySeq 𝒰 D (fun n => MvPolynomial.C (c n)) = MvPolynomial.C (UltraField.mk 𝒰 c) := by
  ext m
  rw [liftPolySeq_coeff_eq_mk 𝒰 D _ (fun _ => by simp) m, MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · subst hm; simp [MvPolynomial.coeff_C]
  · simp [MvPolynomial.coeff_C, Ne.symm hm]
    rfl

lemma liftPolySeq_add (𝒰 : Ultrafilter ℕ) (D : ℕ) (A B : ℕ → PlanePoly ℂ)
    (hA : ∀ n, (A n).totalDegree ≤ D) (hB : ∀ n, (B n).totalDegree ≤ D) :
    liftPolySeq 𝒰 D (fun n => A n + B n) = liftPolySeq 𝒰 D A + liftPolySeq 𝒰 D B := by
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    liftPolySeq_coeff_eq_mk 𝒰 D _ (fun n => (MvPolynomial.totalDegree_add _ _).trans (max_le (hA n) (hB n))) m,
    liftPolySeq_coeff_eq_mk 𝒰 D A hA m, liftPolySeq_coeff_eq_mk 𝒰 D B hB m]
  change UltraField.mk 𝒰 (fun n => (A n).coeff m + (B n).coeff m) = _
  rw [UltraField.mk_add]; rfl

lemma liftPolySeq_sub (𝒰 : Ultrafilter ℕ) (D : ℕ) (A B : ℕ → PlanePoly ℂ)
    (hA : ∀ n, (A n).totalDegree ≤ D) (hB : ∀ n, (B n).totalDegree ≤ D) :
    liftPolySeq 𝒰 D (fun n => A n - B n) = liftPolySeq 𝒰 D A - liftPolySeq 𝒰 D B := by
  ext m
  have hdeg : ∀ n, (A n - B n).totalDegree ≤ D := fun n =>
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (hA n) (hB n))
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    liftPolySeq_coeff_eq_mk 𝒰 D _ hdeg m,
    liftPolySeq_coeff_eq_mk 𝒰 D A hA m,
    liftPolySeq_coeff_eq_mk 𝒰 D B hB m]
  exact UltraField.mk_sub (fun n => (A n).coeff m) (fun n => (B n).coeff m)

lemma liftPolySeq_pderiv (𝒰 : Ultrafilter ℕ) (D : ℕ) (A : ℕ → PlanePoly ℂ)
    (hA : ∀ n, (A n).totalDegree ≤ D) (i : Fin 2) :
    liftPolySeq 𝒰 D (fun n => MvPolynomial.pderiv i (A n)) = MvPolynomial.pderiv i (liftPolySeq 𝒰 D A) := by
  ext m
  have hdeg : ∀ n, (MvPolynomial.pderiv i (A n)).totalDegree ≤ D := fun n =>
    (pderiv_totalDegree_le i (A n)).trans ((Nat.sub_le _ 1).trans (hA n))
  rw [liftPolySeq_coeff_eq_mk 𝒰 D _ hdeg m, liftPolySeq_coeff_pderiv 𝒰 D A hA i m]

lemma liftPolySeq_jacobianNumPoly (𝒰 : Ultrafilter ℕ) (D : ℕ)
    (p₁ q₁ p₂ q₂ : ℕ → PlanePoly ℂ)
    (hp₁ : ∀ n, (p₁ n).totalDegree ≤ D) (hq₁ : ∀ n, (q₁ n).totalDegree ≤ D)
    (hp₂ : ∀ n, (p₂ n).totalDegree ≤ D) (hq₂ : ∀ n, (q₂ n).totalDegree ≤ D) :
    liftPolySeq 𝒰 (4 * D + 2 * D) (fun n => jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)) =
    jacobianNumPoly (liftPolySeq 𝒰 D p₁) (liftPolySeq 𝒰 D q₁)
      (liftPolySeq 𝒰 D p₂) (liftPolySeq 𝒰 D q₂) := by
  have hd : ∀ (p q : ℕ → PlanePoly ℂ),
      (∀ n, (p n).totalDegree ≤ D) → (∀ n, (q n).totalDegree ≤ D) → ∀ i : Fin 2,
      liftPolySeq 𝒰 (2 * D) (fun n => MvPolynomial.pderiv i (p n) * q n - p n * MvPolynomial.pderiv i (q n)) =
      (MvPolynomial.pderiv i (liftPolySeq 𝒰 D p) * liftPolySeq 𝒰 D q -
        liftPolySeq 𝒰 D p * MvPolynomial.pderiv i (liftPolySeq 𝒰 D q)) := fun p q hp hq i => by
    have hpi : ∀ n, (MvPolynomial.pderiv i (p n)).totalDegree ≤ D := fun n =>
      (pderiv_totalDegree_le i (p n)).trans ((Nat.sub_le _ 1).trans (hp n))
    have hqi : ∀ n, (MvPolynomial.pderiv i (q n)).totalDegree ≤ D := fun n =>
      (pderiv_totalDegree_le i (q n)).trans ((Nat.sub_le _ 1).trans (hq n))
    have h1 : ∀ n, (MvPolynomial.pderiv i (p n) * q n).totalDegree ≤ D + D := fun n =>
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hpi n) (hq n))
    have h2 : ∀ n, (p n * MvPolynomial.pderiv i (q n)).totalDegree ≤ D + D := fun n =>
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp n) (hqi n))
    have h1' : ∀ n, (MvPolynomial.pderiv i (p n) * q n).totalDegree ≤ 2 * D := fun n => by
      rw [two_mul]; exact h1 n
    have h2' : ∀ n, (p n * MvPolynomial.pderiv i (q n)).totalDegree ≤ 2 * D := fun n => by
      rw [two_mul]; exact h2 n
    rw [liftPolySeq_sub 𝒰 (2 * D) _ _ h1' h2',
      liftPolySeq_eq_of_le 𝒰 (by omega : D + D ≤ 2 * D) _ h1,
      liftPolySeq_eq_of_le 𝒰 (by omega : D + D ≤ 2 * D) _ h2,
      liftPolySeq_mul 𝒰 D D _ _ hpi hq, liftPolySeq_mul 𝒰 D D _ _ hp hqi,
      liftPolySeq_pderiv 𝒰 D p hp i, liftPolySeq_pderiv 𝒰 D q hq i]
  have hsub : ∀ (p q : ℕ → PlanePoly ℂ),
      (∀ n, (p n).totalDegree ≤ D) → (∀ n, (q n).totalDegree ≤ D) → ∀ i : Fin 2,
      ∀ n, (MvPolynomial.pderiv i (p n) * q n - p n * MvPolynomial.pderiv i (q n)).totalDegree ≤ 2 * D :=
    fun p q hp hq i n => by
      have hpi : (MvPolynomial.pderiv i (p n)).totalDegree ≤ D :=
        (pderiv_totalDegree_le i (p n)).trans ((Nat.sub_le _ 1).trans (hp n))
      have hqi : (MvPolynomial.pderiv i (q n)).totalDegree ≤ D :=
        (pderiv_totalDegree_le i (q n)).trans ((Nat.sub_le _ 1).trans (hq n))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [two_mul]; exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hpi (hq n))
      · rw [two_mul]; exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp n) hqi)
  have hsub0 := hsub p₁ q₁ hp₁ hq₁ 0
  have hsub1 := hsub p₂ q₂ hp₂ hq₂ 1
  have hsub2 := hsub p₁ q₁ hp₁ hq₁ 1
  have hsub3 := hsub p₂ q₂ hp₂ hq₂ 0
  have hA_deg : ∀ n, ((MvPolynomial.pderiv 0 (p₁ n) * q₁ n - p₁ n * MvPolynomial.pderiv 0 (q₁ n)) *
      (MvPolynomial.pderiv 1 (p₂ n) * q₂ n - p₂ n * MvPolynomial.pderiv 1 (q₂ n))).totalDegree ≤ 2 * D + 2 * D := fun n =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hsub0 n) (hsub1 n))
  have hB_deg : ∀ n, ((MvPolynomial.pderiv 1 (p₁ n) * q₁ n - p₁ n * MvPolynomial.pderiv 1 (q₁ n)) *
      (MvPolynomial.pderiv 0 (p₂ n) * q₂ n - p₂ n * MvPolynomial.pderiv 0 (q₂ n))).totalDegree ≤ 2 * D + 2 * D := fun n =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hsub2 n) (hsub3 n))
  have hA_deg' : ∀ n, ((MvPolynomial.pderiv 0 (p₁ n) * q₁ n - p₁ n * MvPolynomial.pderiv 0 (q₁ n)) *
      (MvPolynomial.pderiv 1 (p₂ n) * q₂ n - p₂ n * MvPolynomial.pderiv 1 (q₂ n))).totalDegree ≤ 4 * D := fun n => by
    have := hA_deg n; omega
  have hB_deg' : ∀ n, ((MvPolynomial.pderiv 1 (p₁ n) * q₁ n - p₁ n * MvPolynomial.pderiv 1 (q₁ n)) *
      (MvPolynomial.pderiv 0 (p₂ n) * q₂ n - p₂ n * MvPolynomial.pderiv 0 (q₂ n))).totalDegree ≤ 4 * D := fun n => by
    have := hB_deg n; omega
  have hC_deg : ∀ n, (q₁ n * q₂ n).totalDegree ≤ 2 * D := fun n => by
    rw [two_mul]; exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hq₁ n) (hq₂ n))
  have hAB_deg : ∀ n, (((MvPolynomial.pderiv 0 (p₁ n) * q₁ n - p₁ n * MvPolynomial.pderiv 0 (q₁ n)) *
      (MvPolynomial.pderiv 1 (p₂ n) * q₂ n - p₂ n * MvPolynomial.pderiv 1 (q₂ n)) -
      (MvPolynomial.pderiv 1 (p₁ n) * q₁ n - p₁ n * MvPolynomial.pderiv 1 (q₁ n)) *
      (MvPolynomial.pderiv 0 (p₂ n) * q₂ n - p₂ n * MvPolynomial.pderiv 0 (q₂ n)))).totalDegree ≤ 4 * D := fun n =>
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (hA_deg' n) (hB_deg' n))
  unfold jacobianNumPoly
  rw [liftPolySeq_mul 𝒰 (4 * D) (2 * D) _ _ hAB_deg hC_deg,
    liftPolySeq_sub 𝒰 (4 * D) _ _ hA_deg' hB_deg',
    liftPolySeq_eq_of_le 𝒰 (by omega : 2 * D + 2 * D ≤ 4 * D) _ hA_deg,
    liftPolySeq_eq_of_le 𝒰 (by omega : 2 * D + 2 * D ≤ 4 * D) _ hB_deg,
    liftPolySeq_mul 𝒰 (2 * D) (2 * D) _ _ hsub0 hsub1,
    liftPolySeq_mul 𝒰 (2 * D) (2 * D) _ _ hsub2 hsub3,
    liftPolySeq_eq_of_le 𝒰 (by omega : D + D ≤ 2 * D) _ (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hq₁ n) (hq₂ n))),
    liftPolySeq_mul 𝒰 D D _ _ hq₁ hq₂,
    hd p₁ q₁ hp₁ hq₁ 0, hd p₂ q₂ hp₂ hq₂ 1, hd p₁ q₁ hp₁ hq₁ 1, hd p₂ q₂ hp₂ hq₂ 0]

lemma eventually_liftPolySeq_ne_zero (𝒰 : Ultrafilter ℕ) {B : ℕ}
    (F : ℕ → PlanePoly ℂ) (hdeg : ∀ n, (F n).totalDegree ≤ B)
    (hne : liftPolySeq 𝒰 B F ≠ 0) : {n : ℕ | F n ≠ 0} ∈ 𝒰 := by
  have hnot : ¬ (∀ m ∈ monoFin2 B, UltraField.mk 𝒰 (fun n => (F n).coeff m) = 0) := by
    intro hall
    apply hne
    ext m
    rw [liftPolySeq_coeff_eq_mk 𝒰 B F hdeg m]
    by_cases hm : m 0 + m 1 ≤ B
    · rw [AddMonoidAlgebra.coeff_zero]
      exact hall m (mem_monoFin2_iff.mpr hm)
    · rw [AddMonoidAlgebra.coeff_zero]
      have h0 : (fun n => (F n).coeff m) = (fun _ => (0 : ℂ)) := funext fun n => coeff_eq_zero_of_deg_lt (hdeg n) hm
      rw [h0]; rfl
  push Not at hnot
  obtain ⟨m, _, hm_ne⟩ := hnot
  exact 𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp hm_ne)
    fun n hn h0 => hn (by rw [h0]; exact rfl)

lemma eventually_liftPolySeq_eq_zero (𝒰 : Ultrafilter ℕ) {B : ℕ}
    (F : ℕ → PlanePoly ℂ) (hdeg : ∀ n, (F n).totalDegree ≤ B)
    (h0 : liftPolySeq 𝒰 B F = 0) : {n : ℕ | F n = 0} ∈ 𝒰 := by
  have h1 : ⋂ m ∈ monoFin2 B, {n : ℕ | (F n).coeff m = 0} ∈ 𝒰 :=
    UltraField.biInter_finset_mem_ultra (monoFin2 B) _ fun m _ => by
      rw [← UltraField.mk_eq_zero_iff, ← liftPolySeq_coeff_eq_mk 𝒰 B F hdeg m, h0, AddMonoidAlgebra.coeff_zero]
      rfl
  have hsub : (⋂ m ∈ monoFin2 B, {n : ℕ | (F n).coeff m = 0}) ⊆ {n : ℕ | F n = 0} := by
    intro n hn
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hm : m 0 + m 1 ≤ B
    · exact (Set.mem_iInter₂.mp hn) m (mem_monoFin2_iff.mpr hm)
    · exact coeff_eq_zero_of_deg_lt (hdeg n) hm
  exact 𝒰.sets_of_superset h1 hsub

lemma exists_liftPolySeq_of_ultra (𝒰 : Ultrafilter ℕ) (D : ℕ) (P : PlanePoly (UltraField 𝒰))
    (hP : P.totalDegree ≤ D) :
    ∃ Pseq : ℕ → PlanePoly ℂ, (∀ n, (Pseq n).totalDegree ≤ D) ∧ liftPolySeq 𝒰 D Pseq = P := by
  have hrep : ∀ m : Fin 2 →₀ ℕ, ∃ c : ℕ → ℂ, UltraField.mk 𝒰 c = P.coeff m :=
    fun m => Quotient.exists_rep (P.coeff m)
  choose c hc using hrep
  let Pseq : ℕ → PlanePoly ℂ := fun n => ∑ m ∈ monoFin2 D, MvPolynomial.monomial m (c m n)
  have hdeg : ∀ n, (Pseq n).totalDegree ≤ D := fun n => by
    refine (MvPolynomial.totalDegree_finsetSum (monoFin2 D) _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le m _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact mem_monoFin2_iff.mp hm
  refine ⟨Pseq, hdeg, ?_⟩
  have hterm : ∀ m ∈ monoFin2 D,
      liftPolySeq 𝒰 D (fun n => MvPolynomial.monomial m (c m n)) = MvPolynomial.monomial m (P.coeff m) := fun m hm_in => by
    have hm_le : m 0 + m 1 ≤ D := mem_monoFin2_iff.mp hm_in
    have hprod_eq : ∀ n, MvPolynomial.monomial m (c m n) =
        MvPolynomial.C (c m n) * (MvPolynomial.X 0 : PlanePoly ℂ) ^ (m 0) *
          (MvPolynomial.X 1 : PlanePoly ℂ) ^ (m 1) := fun n => by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
    have hdeg0 : ((MvPolynomial.X 0 : PlanePoly ℂ) ^ (m 0)).totalDegree ≤ m 0 := by simp
    have hdeg1 : ((MvPolynomial.X 1 : PlanePoly ℂ) ^ (m 1)).totalDegree ≤ m 1 := by simp
    have hdeg01 : ∀ n, (MvPolynomial.C (c m n) * (MvPolynomial.X 0 : PlanePoly ℂ) ^ (m 0)).totalDegree ≤ m 0 := fun _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hdeg0)
    have hdeg_all : ∀ n, (MvPolynomial.C (c m n) * (MvPolynomial.X 0 : PlanePoly ℂ) ^ (m 0) *
        (MvPolynomial.X 1 : PlanePoly ℂ) ^ (m 1)).totalDegree ≤ m 0 + m 1 := fun n =>
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hdeg01 n) hdeg1)
    simp_rw [hprod_eq]
    have hpow0 : liftPolySeq 𝒰 (m 0) (fun _ => (MvPolynomial.X 0 : PlanePoly ℂ) ^ (m 0)) =
        MvPolynomial.X 0 ^ (m 0) := by
      have h := liftPolySeq_pow 𝒰 1 (fun _ => (MvPolynomial.X 0 : PlanePoly ℂ)) (fun _ => by simp) (m 0)
      rw [mul_one, liftPolySeq_X 𝒰 1 le_rfl 0] at h; exact h
    have hpow1 : liftPolySeq 𝒰 (m 1) (fun _ => (MvPolynomial.X 1 : PlanePoly ℂ) ^ (m 1)) =
        MvPolynomial.X 1 ^ (m 1) := by
      have h := liftPolySeq_pow 𝒰 1 (fun _ => (MvPolynomial.X 1 : PlanePoly ℂ)) (fun _ => by simp) (m 1)
      rw [mul_one, liftPolySeq_X 𝒰 1 le_rfl 1] at h; exact h
    rw [liftPolySeq_eq_of_le 𝒰 hm_le _ hdeg_all,
      liftPolySeq_mul 𝒰 (m 0) (m 1) _ _ hdeg01 (fun _ => hdeg1),
      liftPolySeq_C_mul 𝒰 (m 0) (c m) _ (fun _ => hdeg0),
      hpow0, hpow1, hc m, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  have hsum := liftPolySeq_finset_sum 𝒰 D (monoFin2 D)
    (fun m n => MvPolynomial.monomial m (c m n))
    (fun m hm n => (MvPolynomial.totalDegree_monomial_le m _).trans
      (by rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; exact mem_monoFin2_iff.mp hm))
  rw [Finset.sum_congr rfl hterm] at hsum
  rw [hsum]
  conv_rhs => rw [P.as_sum]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro m hm
    have hle := (MvPolynomial.le_totalDegree hm).trans hP
    rw [sum_fin2_eq] at hle
    exact mem_monoFin2_iff.mpr hle
  · intro m _ hm
    exact MvPolynomial.monomial_eq_zero.mpr (MvPolynomial.notMem_support_iff.mp hm)

/-- Clear denominators of `Polynomial.aeval (toFunc U / toFunc V) r` in `PlanePoly k`. -/
def homPolyClear {k : Type*} [CommRing k] (B : ℕ) (r : Polynomial k) (U V : PlanePoly k) : PlanePoly k :=
  ∑ i ∈ Finset.range (B + 1), MvPolynomial.C (r.coeff i) * U ^ i * V ^ (B - i)

lemma totalDegree_homPolyClear_le {k : Type*} [CommRing k] (B D_U D_V : ℕ)
    (r : Polynomial k) (U V : PlanePoly k) (hU : U.totalDegree ≤ D_U) (hV : V.totalDegree ≤ D_V) :
    (homPolyClear B r U V).totalDegree ≤ B * max D_U D_V := by
  unfold homPolyClear
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hi_le : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (MvPolynomial.C (r.coeff i) * U ^ i).totalDegree ≤ i * D_U := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left i hU)
  have h2 : (V ^ (B - i)).totalDegree ≤ (B - i) * D_V :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (B - i) hV)
  calc (MvPolynomial.C (r.coeff i) * U ^ i * V ^ (B - i)).totalDegree
      ≤ (MvPolynomial.C (r.coeff i) * U ^ i).totalDegree + (V ^ (B - i)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ i * D_U + (B - i) * D_V := Nat.add_le_add h1 h2
    _ ≤ i * max D_U D_V + (B - i) * max D_U D_V :=
        Nat.add_le_add (Nat.mul_le_mul_left i (le_max_left _ _)) (Nat.mul_le_mul_left (B - i) (le_max_right _ _))
    _ = (i + (B - i)) * max D_U D_V := (add_mul _ _ _).symm
    _ = B * max D_U D_V := by rw [Nat.add_sub_of_le hi_le]

lemma aeval_frac_mul_pow_eq_homPolyClear {k : Type*} [Field k] {B : ℕ}
    {r : Polynomial k} (hr : r.natDegree ≤ B) {U V : PlanePoly k} (hV : V ≠ 0) :
    Polynomial.aeval (toFunc U / toFunc V) r * toFunc V ^ B = toFunc (homPolyClear B r U V) := by
  have hVF : toFunc V ≠ 0 := toFunc_ne_zero_iff.mpr hV
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hr), Finset.sum_mul, homPolyClear, toFunc_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, toFunc_mul, toFunc_mul, toFunc_pow, toFunc_pow, toFunc_C, div_pow]
  have hVsplit : toFunc V ^ B = toFunc V ^ i * toFunc V ^ (B - i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hi_le, pow_add]
  have hVi : toFunc V ^ i ≠ 0 := pow_ne_zero i hVF
  have hVBi : toFunc V ^ (B - i) ≠ 0 := pow_ne_zero (B - i) hVF
  have hstep : (algebraMap k (PlaneFunc k)) (r.coeff i) * (toFunc U ^ i / toFunc V ^ i) * toFunc V ^ B =
      (algebraMap k (PlaneFunc k)) (r.coeff i) * toFunc U ^ i * (toFunc V ^ B / toFunc V ^ i) := by
    rw [hVsplit]; field_simp [hVi, hVBi]
  rw [hstep, hVsplit, mul_div_cancel_left₀ _ hVi]

lemma exists_liftUnivar_of_ultra (𝒰 : Ultrafilter ℕ) (B : ℕ) (r : Polynomial (UltraField 𝒰))
    (_hr : r.natDegree ≤ B) :
    ∃ rseq : ℕ → Polynomial ℂ, (∀ n, (rseq n).natDegree ≤ B) ∧
      (∀ i ≤ B, UltraField.mk 𝒰 (fun n => (rseq n).coeff i) = r.coeff i) := by
  have hrep : ∀ i : ℕ, ∃ c : ℕ → ℂ, UltraField.mk 𝒰 c = r.coeff i :=
    fun i => Quotient.exists_rep (r.coeff i)
  choose c hc using hrep
  let rseq : ℕ → Polynomial ℂ := fun n => ∑ i ∈ Finset.range (B + 1), Polynomial.monomial i (c i n)
  refine ⟨rseq, fun n => ?_, fun i hi => ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · have hcoeff : ∀ n, (rseq n).coeff i = c i n := fun n => by
      dsimp only [rseq]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hji)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    simp_rw [hcoeff]
    exact hc i

lemma liftPolySeq_homPolyClear (𝒰 : Ultrafilter ℕ) (B D_U D_V : ℕ)
    (r : ℕ → Polynomial ℂ) (U V : ℕ → PlanePoly ℂ)
    (hU : ∀ n, (U n).totalDegree ≤ D_U) (hV : ∀ n, (V n).totalDegree ≤ D_V)
    (R : Polynomial (UltraField 𝒰))
    (hR : ∀ i ≤ B, UltraField.mk 𝒰 (fun n => (r n).coeff i) = R.coeff i) :
    liftPolySeq 𝒰 (B * max D_U D_V) (fun n => homPolyClear B (r n) (U n) (V n)) =
    homPolyClear B R (liftPolySeq 𝒰 D_U U) (liftPolySeq 𝒰 D_V V) := by
  unfold homPolyClear
  have hterm_deg : ∀ i ∈ Finset.range (B + 1), ∀ n,
      (MvPolynomial.C ((r n).coeff i) * U n ^ i * V n ^ (B - i)).totalDegree ≤ B * max D_U D_V := by
    intro i hi n
    have hi_le : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (MvPolynomial.C ((r n).coeff i) * U n ^ i).totalDegree ≤ i * D_U := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left i (hU n))
    have h2 : (V n ^ (B - i)).totalDegree ≤ (B - i) * D_V :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (B - i) (hV n))
    calc (MvPolynomial.C ((r n).coeff i) * U n ^ i * V n ^ (B - i)).totalDegree
        ≤ (MvPolynomial.C ((r n).coeff i) * U n ^ i).totalDegree + (V n ^ (B - i)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ i * D_U + (B - i) * D_V := Nat.add_le_add h1 h2
      _ ≤ i * max D_U D_V + (B - i) * max D_U D_V :=
          Nat.add_le_add (Nat.mul_le_mul_left i (le_max_left _ _))
            (Nat.mul_le_mul_left (B - i) (le_max_right _ _))
      _ = (i + (B - i)) * max D_U D_V := (add_mul _ _ _).symm
      _ = B * max D_U D_V := by rw [Nat.add_sub_of_le hi_le]
  have hterm : ∀ i ∈ Finset.range (B + 1),
      liftPolySeq 𝒰 (B * max D_U D_V) (fun n => MvPolynomial.C ((r n).coeff i) * U n ^ i * V n ^ (B - i)) =
      MvPolynomial.C (R.coeff i) * (liftPolySeq 𝒰 D_U U) ^ i * (liftPolySeq 𝒰 D_V V) ^ (B - i) := by
    intro i hi
    have hi_le : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ∀ n, (MvPolynomial.C ((r n).coeff i) * U n ^ i).totalDegree ≤ i * D_U := fun n => by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left i (hU n))
    have h2 : ∀ n, (V n ^ (B - i)).totalDegree ≤ (B - i) * D_V := fun n =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (B - i) (hV n))
    have hle : i * D_U + (B - i) * D_V ≤ B * max D_U D_V := by
      calc i * D_U + (B - i) * D_V
          ≤ i * max D_U D_V + (B - i) * max D_U D_V :=
            Nat.add_le_add (Nat.mul_le_mul_left i (le_max_left _ _))
              (Nat.mul_le_mul_left (B - i) (le_max_right _ _))
        _ = (i + (B - i)) * max D_U D_V := (add_mul _ _ _).symm
        _ = B * max D_U D_V := by rw [Nat.add_sub_of_le hi_le]
    rw [liftPolySeq_eq_of_le 𝒰 hle _ (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (h1 n) (h2 n))),
      liftPolySeq_mul 𝒰 (i * D_U) ((B - i) * D_V) _ _ h1 h2,
      liftPolySeq_C_mul 𝒰 (i * D_U) (fun n => (r n).coeff i) _
        (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left i (hU n))),
      liftPolySeq_pow 𝒰 D_U U hU i, liftPolySeq_pow 𝒰 D_V V hV (B - i), hR i hi_le]
  rw [liftPolySeq_finset_sum 𝒰 (B * max D_U D_V) (Finset.range (B + 1)) _ hterm_deg]
  exact Finset.sum_congr rfl hterm

lemma ofFrac_den_ne_zero_of_jacobian_ne_zero {k : Type*} [Field k] [CharZero k]
    {r₁ s₁ r₂ s₂ : PlanePoly k} (hf : jacobian (ofFrac r₁ s₁, ofFrac r₂ s₂) ≠ 0) :
    s₁ ≠ 0 ∧ s₂ ≠ 0 := by
  refine ⟨fun h0 => hf ?_, fun h0 => hf ?_⟩
  · have hz : ofFrac r₁ s₁ = 0 := by rw [ofFrac, h0, toFunc_zero, div_zero]
    unfold jacobian; dsimp only [ratTuple]; rw [hz, pderivFunc_zero, pderivFunc_zero]; ring
  · have hz : ofFrac r₂ s₂ = 0 := by rw [ofFrac, h0, toFunc_zero, div_zero]
    unfold jacobian; dsimp only [ratTuple]; rw [hz, pderivFunc_zero, pderivFunc_zero]; ring

/-- Explicit cleared-denominator composition of two `ofFrac` maps. -/
lemma ratComp_ofFrac_pair {k : Type*} [Field k] [CharZero k] {D₁ : ℕ}
    {r₁ s₁ r₂ s₂ a₁ b₁ a₂ b₂ : PlanePoly k}
    (hr₁ : r₁.totalDegree ≤ D₁) (hs₁ : s₁.totalDegree ≤ D₁) (hs₁_nz : s₁ ≠ 0)
    (hr₂ : r₂.totalDegree ≤ D₁) (hs₂ : s₂.totalDegree ≤ D₁) (hs₂_nz : s₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hg : jacobian (ofFrac a₁ b₁, ofFrac a₂ b₂) ≠ 0) :
    ratComp (ofFrac r₁ s₁, ofFrac r₂ s₂) (ofFrac a₁ b₁, ofFrac a₂ b₂) hg =
      (ofFrac (compPolyNum D₁ r₁ a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂) /
         ofFrac (compPolyNum D₁ s₁ a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂),
       ofFrac (compPolyNum D₁ r₂ a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂) /
         ofFrac (compPolyNum D₁ s₂ a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂)) := by
  apply Prod.ext
  · dsimp only [ratComp]
    have h1 : ratPullback (ofFrac a₁ b₁, ofFrac a₂ b₂) hg (ofFrac r₁ s₁) =
        aevalRat (ofFrac a₁ b₁, ofFrac a₂ b₂) r₁ / aevalRat (ofFrac a₁ b₁, ofFrac a₂ b₂) s₁ :=
      ratPullback_ofFrac (ofFrac a₁ b₁, ofFrac a₂ b₂) hg r₁ s₁ hs₁_nz
    rw [h1, aevalRat_ofFrac_eq_compPoly (r₁ := a₁) (r₂ := a₂) hr₁ hb₁ hb₂,
      aevalRat_ofFrac_eq_compPoly (r₁ := a₁) (r₂ := a₂) hs₁ hb₁ hb₂]
  · dsimp only [ratComp]
    have h2 : ratPullback (ofFrac a₁ b₁, ofFrac a₂ b₂) hg (ofFrac r₂ s₂) =
        aevalRat (ofFrac a₁ b₁, ofFrac a₂ b₂) r₂ / aevalRat (ofFrac a₁ b₁, ofFrac a₂ b₂) s₂ :=
      ratPullback_ofFrac (ofFrac a₁ b₁, ofFrac a₂ b₂) hg r₂ s₂ hs₂_nz
    rw [h2, aevalRat_ofFrac_eq_compPoly (r₁ := a₁) (r₂ := a₂) hr₂ hb₁ hb₂,
      aevalRat_ofFrac_eq_compPoly (r₁ := a₁) (r₂ := a₂) hs₂ hb₁ hb₂]

/-- Cleared pullback of a polynomial `P` along `(ofFrac N₀ Dd / ofFrac M₀ Dd, ofFrac N₁ Dd / ofFrac M₁ Dd)`:
since `ofFrac N₀ Dd / ofFrac M₀ Dd = toFunc N₀ / toFunc M₀`, the common denominator is `M₀ ^ D₁ * M₁ ^ D₁`. -/
lemma aevalRat_div_ofFrac_mul_den {k : Type*} [Field k] {D₁ : ℕ}
    (P N₀ M₀ N₁ M₁ Dd : PlanePoly k) (hP : P.totalDegree ≤ D₁)
    (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) (hDd : Dd ≠ 0) :
    aevalRat (ofFrac N₀ Dd / ofFrac M₀ Dd, ofFrac N₁ Dd / ofFrac M₁ Dd) P *
      toFunc (M₀ ^ D₁ * M₁ ^ D₁) =
    toFunc (compPolyNum D₁ P N₀ M₀ N₁ M₁) := by
  have hDdF : toFunc Dd ≠ 0 := toFunc_ne_zero_iff.mpr hDd
  have h0 : ofFrac N₀ Dd / ofFrac M₀ Dd = ofFrac N₀ M₀ := by
    unfold ofFrac; rw [div_div_div_cancel_right₀ hDdF]
  have h1 : ofFrac N₁ Dd / ofFrac M₁ Dd = ofFrac N₁ M₁ := by
    unfold ofFrac; rw [div_div_div_cancel_right₀ hDdF]
  rw [h0, h1, aevalRat_ofFrac_eq_compPoly hP hM₀ hM₁]
  unfold ofFrac
  change toFunc (compPolyNum D₁ P N₀ M₀ N₁ M₁) / toFunc (compPolyDen D₁ M₀ M₁) *
      toFunc (compPolyDen D₁ M₀ M₁) = toFunc (compPolyNum D₁ P N₀ M₀ N₁ M₁)
  exact div_mul_cancel₀ _ (toFunc_ne_zero_iff.mpr (compPolyDen_ne_zero D₁ hM₀ hM₁))

/-- Lift a polynomial product equality `A * B = C * E` to `{n | A_n * B_n = C_n * E_n} ∈ 𝒰`. -/
lemma eventually_mul_eq_mul (𝒰 : Ultrafilter ℕ) {D₁ D₂ : ℕ}
    (A B C E : ℕ → PlanePoly ℂ)
    (hA : ∀ n, (A n).totalDegree ≤ D₁) (hB : ∀ n, (B n).totalDegree ≤ D₂)
    (hC : ∀ n, (C n).totalDegree ≤ D₁) (hE : ∀ n, (E n).totalDegree ≤ D₂)
    (heq : liftPolySeq 𝒰 D₁ A * liftPolySeq 𝒰 D₂ B = liftPolySeq 𝒰 D₁ C * liftPolySeq 𝒰 D₂ E) :
    {n : ℕ | A n * B n = C n * E n} ∈ 𝒰 := by
  have h1 : ∀ n, (A n * B n).totalDegree ≤ D₁ + D₂ := fun n =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA n) (hB n))
  have h2 : ∀ n, (C n * E n).totalDegree ≤ D₁ + D₂ := fun n =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hC n) (hE n))
  have h0 : liftPolySeq 𝒰 (D₁ + D₂) (fun n => A n * B n - C n * E n) = 0 := by
    rw [liftPolySeq_sub 𝒰 (D₁ + D₂) _ _ h1 h2,
      liftPolySeq_mul 𝒰 D₁ D₂ A B hA hB,
      liftPolySeq_mul 𝒰 D₁ D₂ C E hC hE, sub_eq_zero]
    exact heq
  exact 𝒰.sets_of_superset
    (eventually_liftPolySeq_eq_zero 𝒰 _ (fun n => (MvPolynomial.totalDegree_sub _ _).trans (max_le (h1 n) (h2 n))) h0)
    fun n hn => sub_eq_zero.mp hn

/-- Cancel nonzero denominators in `ratComp g f = (ofFrac P₀ Q, ofFrac P₁ Q)`. -/
lemma compPoly_eq_of_ratComp_eq_frac {k : Type*} [Field k] [CharZero k] {D₁ : ℕ}
    {r₁ s₁ r₂ s₂ a₁ b₁ a₂ b₂ P₀ Q P₁ : PlanePoly k}
    (hr₁ : r₁.totalDegree ≤ D₁) (hs₁ : s₁.totalDegree ≤ D₁) (hs₁_nz : s₁ ≠ 0)
    (hr₂ : r₂.totalDegree ≤ D₁) (hs₂ : s₂.totalDegree ≤ D₁) (hs₂_nz : s₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hQ : Q ≠ 0)
    (hg : jacobian (ofFrac a₁ b₁, ofFrac a₂ b₂) ≠ 0)
    (heq : ratComp (ofFrac r₁ s₁, ofFrac r₂ s₂) (ofFrac a₁ b₁, ofFrac a₂ b₂) hg = (ofFrac P₀ Q, ofFrac P₁ Q)) :
    compPolyNum D₁ r₁ a₁ b₁ a₂ b₂ * Q = compPolyNum D₁ s₁ a₁ b₁ a₂ b₂ * P₀ ∧
    compPolyNum D₁ r₂ a₁ b₁ a₂ b₂ * Q = compPolyNum D₁ s₂ a₁ b₁ a₂ b₂ * P₁ := by
  have hden_ne : toFunc (compPolyDen D₁ b₁ b₂) ≠ 0 := toFunc_ne_zero_iff.mpr (compPolyDen_ne_zero D₁ hb₁ hb₂)
  have hc := ratComp_ofFrac_pair hr₁ hs₁ hs₁_nz hr₂ hs₂ hs₂_nz hb₁ hb₂ hg
  rw [heq] at hc
  have hcoord : ∀ (r s : PlanePoly k) (hs : s.totalDegree ≤ D₁) (hs_nz : s ≠ 0) (P : PlanePoly k),
      ofFrac P Q = ofFrac (compPolyNum D₁ r a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂) /
        ofFrac (compPolyNum D₁ s a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂) →
      compPolyNum D₁ r a₁ b₁ a₂ b₂ * Q = compPolyNum D₁ s a₁ b₁ a₂ b₂ * P := by
    intro r s hs hs_nz P h
    have hs_ne : compPolyNum D₁ s a₁ b₁ a₂ b₂ ≠ 0 := by
      intro h0
      have h1 := aevalRat_ofFrac_eq_compPoly (r₁ := a₁) (r₂ := a₂) hs hb₁ hb₂
      rw [h0] at h1
      exact aevalRat_ne_zero_of_jacobian_ne_zero hg hs_nz
        (h1.trans (by rw [ofFrac, toFunc_zero, zero_div]))
    have h1 : toFunc (compPolyNum D₁ r a₁ b₁ a₂ b₂) / toFunc (compPolyNum D₁ s a₁ b₁ a₂ b₂) =
        toFunc P / toFunc Q := by
      change ofFrac (compPolyNum D₁ r a₁ b₁ a₂ b₂) (compPolyNum D₁ s a₁ b₁ a₂ b₂) = ofFrac P Q
      rw [h]; unfold ofFrac; rw [div_div_div_cancel_right₀ hden_ne]
    rw [div_eq_div_iff (toFunc_ne_zero_iff.mpr hs_ne) (toFunc_ne_zero_iff.mpr hQ)] at h1
    rw [mul_comm (toFunc P)] at h1
    exact toFunc_injective (by rw [toFunc_mul, toFunc_mul]; exact h1)
  exact ⟨hcoord r₁ s₁ hs₁ hs₁_nz P₀ (congr_arg Prod.fst hc),
         hcoord r₂ s₂ hs₂ hs₂_nz P₁ (congr_arg Prod.snd hc)⟩

lemma compPoly_eq_of_ratComp_eq_id {k : Type*} [Field k] [CharZero k] {D₁ : ℕ}
    {r₁ s₁ r₂ s₂ a₁ b₁ a₂ b₂ : PlanePoly k}
    (hr₁ : r₁.totalDegree ≤ D₁) (hs₁ : s₁.totalDegree ≤ D₁) (hs₁_nz : s₁ ≠ 0)
    (hr₂ : r₂.totalDegree ≤ D₁) (hs₂ : s₂.totalDegree ≤ D₁) (hs₂_nz : s₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hg : jacobian (ofFrac a₁ b₁, ofFrac a₂ b₂) ≠ 0)
    (hid : ratComp (ofFrac r₁ s₁, ofFrac r₂ s₂) (ofFrac a₁ b₁, ofFrac a₂ b₂) hg = planeId k) :
    compPolyNum D₁ r₁ a₁ b₁ a₂ b₂ = compPolyNum D₁ s₁ a₁ b₁ a₂ b₂ * MvPolynomial.X 0 ∧
    compPolyNum D₁ s₁ a₁ b₁ a₂ b₂ ≠ 0 ∧
    compPolyNum D₁ r₂ a₁ b₁ a₂ b₂ = compPolyNum D₁ s₂ a₁ b₁ a₂ b₂ * MvPolynomial.X 1 ∧
    compPolyNum D₁ s₂ a₁ b₁ a₂ b₂ ≠ 0 := by
  have h := compPoly_eq_of_ratComp_eq_frac hr₁ hs₁ hs₁_nz hr₂ hs₂ hs₂_nz hb₁ hb₂ one_ne_zero hg
    (P₀ := MvPolynomial.X 0) (P₁ := MvPolynomial.X 1) (by rw [hid, planeId, ofFrac_div_one, ofFrac_div_one])
  have h1 : compPolyNum D₁ r₁ a₁ b₁ a₂ b₂ = compPolyNum D₁ s₁ a₁ b₁ a₂ b₂ * MvPolynomial.X 0 :=
    (mul_one (compPolyNum D₁ r₁ a₁ b₁ a₂ b₂)).symm.trans h.1
  have h2 : compPolyNum D₁ r₂ a₁ b₁ a₂ b₂ = compPolyNum D₁ s₂ a₁ b₁ a₂ b₂ * MvPolynomial.X 1 :=
    (mul_one (compPolyNum D₁ r₂ a₁ b₁ a₂ b₂)).symm.trans h.2
  refine ⟨h1, ?_, h2, ?_⟩
  · intro hs0
    have h1' := aevalRat_ofFrac_eq_compPoly (r₁ := a₁) (r₂ := a₂) hs₁ hb₁ hb₂
    rw [hs0] at h1'
    exact aevalRat_ne_zero_of_jacobian_ne_zero hg hs₁_nz
      (h1'.trans (by rw [ofFrac, toFunc_zero, zero_div]))
  · intro hs0
    have h2' := aevalRat_ofFrac_eq_compPoly (r₁ := a₁) (r₂ := a₂) hs₂ hb₁ hb₂
    rw [hs0] at h2'
    exact aevalRat_ne_zero_of_jacobian_ne_zero hg hs₂_nz
      (h2'.trans (by rw [ofFrac, toFunc_zero, zero_div]))

lemma ratComp_eq_planeId_of_compPoly_eq {k : Type*} [Field k] [CharZero k] {D₁ : ℕ}
    {r₁ s₁ r₂ s₂ a₁ b₁ a₂ b₂ : PlanePoly k}
    (hr₁ : r₁.totalDegree ≤ D₁) (hs₁ : s₁.totalDegree ≤ D₁) (hs₁_nz : s₁ ≠ 0)
    (hr₂ : r₂.totalDegree ≤ D₁) (hs₂ : s₂.totalDegree ≤ D₁) (hs₂_nz : s₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hg : jacobian (ofFrac a₁ b₁, ofFrac a₂ b₂) ≠ 0)
    (h0 : compPolyNum D₁ r₁ a₁ b₁ a₂ b₂ = compPolyNum D₁ s₁ a₁ b₁ a₂ b₂ * MvPolynomial.X 0)
    (hs0 : compPolyNum D₁ s₁ a₁ b₁ a₂ b₂ ≠ 0)
    (h1 : compPolyNum D₁ r₂ a₁ b₁ a₂ b₂ = compPolyNum D₁ s₂ a₁ b₁ a₂ b₂ * MvPolynomial.X 1)
    (hs1 : compPolyNum D₁ s₂ a₁ b₁ a₂ b₂ ≠ 0) :
    ratComp (ofFrac r₁ s₁, ofFrac r₂ s₂) (ofFrac a₁ b₁, ofFrac a₂ b₂) hg = planeId k := by
  rw [ratComp_ofFrac_pair hr₁ hs₁ hs₁_nz hr₂ hs₂ hs₂_nz hb₁ hb₂ hg]
  have hden_ne : toFunc (compPolyDen D₁ b₁ b₂) ≠ 0 := toFunc_ne_zero_iff.mpr (compPolyDen_ne_zero D₁ hb₁ hb₂)
  have hcoord : ∀ (r s : PlanePoly k) (i : Fin 2),
      compPolyNum D₁ r a₁ b₁ a₂ b₂ = compPolyNum D₁ s a₁ b₁ a₂ b₂ * MvPolynomial.X i →
      compPolyNum D₁ s a₁ b₁ a₂ b₂ ≠ 0 →
      ofFrac (compPolyNum D₁ r a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂) /
        ofFrac (compPolyNum D₁ s a₁ b₁ a₂ b₂) (compPolyDen D₁ b₁ b₂) = toFunc (MvPolynomial.X i) := by
    intro r s i hr hs_nz
    unfold ofFrac
    rw [div_div_div_cancel_right₀ hden_ne, hr, toFunc_mul,
      mul_div_cancel_left₀ _ (toFunc_ne_zero_iff.mpr hs_nz)]
  exact Prod.ext (hcoord r₁ s₁ 0 h0 hs0) (hcoord r₂ s₂ 1 h1 hs1)

end UltraDescentToolkit

end DML.PlaneModelsCover.FiniteGroupAction
