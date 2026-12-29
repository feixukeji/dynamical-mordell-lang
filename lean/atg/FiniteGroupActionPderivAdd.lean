import FiniteGroupActionUnivarAdd

/-!
# Zariski-density, pullback, and additive-translation derivative lemmas (§16.3)

Provides:
- `inGroup2_group2Mul`, `infinite_proj0_of_zariski_dense`, `infinite_proj1_of_zariski_dense`,
  `zariski_dense_filter_nonzero`
- `ratMap_ext_of_pullback`, `equiv_pullback_left`, `group2Trans_mul_eq`, `swPoly`, `swPoly_invol`
- `planeFunc_pderiv1_zero_of_mul_inv`
- `pderiv0_zero_of_add_inv_all`
-/

noncomputable section

namespace DML.PlaneModelsCover.FiniteGroupAction

/-! ### Zariski-density and pullback helpers -/

lemma inGroup2_group2Mul {k : Type*} [Field k] (ty : Group2Type)
    {s t : Fin 2 → k} (hs : InGroup2 (k := k) ty s) (ht : InGroup2 (k := k) ty t) :
    InGroup2 (k := k) ty (group2Mul ty s t) := by
  cases ty with
  | Ga2 => trivial
  | GaGm => exact mul_ne_zero hs ht
  | Gm2 => exact ⟨mul_ne_zero hs.1 ht.1, mul_ne_zero hs.2 ht.2⟩
lemma infinite_proj0_of_zariski_dense {k : Type*} [Field k] [CharZero k]
    {H : Set (Fin 2 → k)}
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0) :
    Set.Infinite {t : k | ∃ s : k, ![t, s] ∈ H} := by
  classical
  by_contra hfin; rw [Set.not_infinite] at hfin
  let Q : PlanePoly k := ∏ c ∈ hfin.toFinset, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c)
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ h0 => by
    have h1 := congr_arg (MvPolynomial.eval ![c + 1, 0]) h0
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at h1
    change c + 1 - c = 0 at h1; exact one_ne_zero (by linear_combination h1)
  obtain ⟨v, hv, hne⟩ := hH Q hQ_ne
  have hmem : v 0 ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset hfin).mpr ⟨v 1, (by ext j; fin_cases j <;> rfl : v = ![v 0, v 1]) ▸ hv⟩
  exact hne (by dsimp only [Q]; rw [map_prod]; exact Finset.prod_eq_zero hmem (by simp))

lemma infinite_proj1_of_zariski_dense {k : Type*} [Field k] [CharZero k]
    {H : Set (Fin 2 → k)}
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0) :
    Set.Infinite {s : k | ∃ t : k, ![t, s] ∈ H} := by
  classical
  by_contra hfin; rw [Set.not_infinite] at hfin
  let Q : PlanePoly k := ∏ c ∈ hfin.toFinset, (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c)
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ h0 => by
    have h1 := congr_arg (MvPolynomial.eval ![0, c + 1]) h0
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at h1
    change c + 1 - c = 0 at h1; exact one_ne_zero (by linear_combination h1)
  obtain ⟨v, hv, hne⟩ := hH Q hQ_ne
  have hmem : v 1 ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset hfin).mpr ⟨v 0, (by ext j; fin_cases j <;> rfl : v = ![v 0, v 1]) ▸ hv⟩
  exact hne (by dsimp only [Q]; rw [map_prod]; exact Finset.prod_eq_zero hmem (by simp))

lemma zariski_dense_filter_nonzero {k : Type*} [Field k] [CharZero k]
    {H : Set (Fin 2 → k)}
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    {G : PlanePoly k} (hG : G ≠ 0) :
    ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t G ≠ 0 ∧ MvPolynomial.eval t F ≠ 0 := by
  intro F hF
  by_contra hno; push Not at hno
  have hvan : ∀ t ∈ H, MvPolynomial.eval t (G * F) = 0 := fun t ht => by
    rw [map_mul]
    by_cases hGt : MvPolynomial.eval t G = 0
    · rw [hGt, zero_mul]
    · rw [hno t ht hGt, mul_zero]
  exact absurd (poly_eq_zero_of_zariski_dense hH hvan) (mul_ne_zero hG hF)

lemma ratMap_ext_of_pullback {k : Type*} [Field k] [CharZero k]
    {f₁ f₂ : PlaneRatMap k} (hf₁ : jacobian f₁ ≠ 0) (hf₂ : jacobian f₂ ≠ 0)
    (h : ∀ u : PlaneFunc k, ratPullback f₁ hf₁ u = ratPullback f₂ hf₂ u) : f₁ = f₂ := by
  apply Prod.ext
  · have h0 := h (toFunc (MvPolynomial.X 0))
    rwa [ratPullback_toFunc, ratPullback_toFunc, aevalRat_X0, aevalRat_X0] at h0
  · have h1 := h (toFunc (MvPolynomial.X 1))
    rwa [ratPullback_toFunc, ratPullback_toFunc, aevalRat_X1, aevalRat_X1] at h1

lemma equiv_pullback_left {k : Type*} [Field k] [CharZero k]
    {ty : Group2Type} {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    {t c : Fin 2 → k} (ht : InGroup2 (k := k) ty t) (hc : InGroup2 (k := k) ty c)
    (heq : ratComp h (group2Trans ty t) (isGroupTranslate_dom (group2Trans_isGroupTranslate ty ht)) =
      ratComp (group2Trans ty c) h hh)
    (f : PlaneFunc k) :
    ratPullback (group2Trans ty t) (isGroupTranslate_dom (group2Trans_isGroupTranslate ty ht))
      (ratPullback h hh f) =
    ratPullback h hh
      (ratPullback (group2Trans ty c) (isGroupTranslate_dom (group2Trans_isGroupTranslate ty hc)) f) := by
  have hdom_t := isGroupTranslate_dom (group2Trans_isGroupTranslate ty ht)
  have hdom_c := isGroupTranslate_dom (group2Trans_isGroupTranslate ty hc)
  rw [ratPullback_ratComp hh hdom_t f, ratPullback_ratComp hdom_c hh f]
  exact ratPullback_congr _ _ heq f

lemma group2Trans_mul_eq {k : Type*} [Field k] [CharZero k]
    (ty : Group2Type) {s t : Fin 2 → k}
    (hs : InGroup2 (k := k) ty s) (ht : InGroup2 (k := k) ty t) :
    ratComp (group2Trans ty t) (group2Trans ty s)
      (isGroupTranslate_dom (group2Trans_isGroupTranslate ty hs)) =
    group2Trans ty (group2Mul ty s t) := by
  have hdom_s := isGroupTranslate_dom (group2Trans_isGroupTranslate ty hs)
  have hdom_t := isGroupTranslate_dom (group2Trans_isGroupTranslate ty ht)
  have hdom_st := isGroupTranslate_dom (group2Trans_isGroupTranslate ty (inGroup2_group2Mul ty hs ht))
  apply ratMap_ext_of_pullback (jacobian_ratComp_ne_zero hdom_s hdom_t) hdom_st
  intro u
  obtain ⟨A, B, _, hAB, _⟩ := exists_relPrime_frac u
  have hA : ratPullback (ratComp (group2Trans ty t) (group2Trans ty s) hdom_s)
      (jacobian_ratComp_ne_zero hdom_s hdom_t) (toFunc A) =
      ratPullback (group2Trans ty (group2Mul ty s t)) hdom_st (toFunc A) := by
    rw [← ratPullback_ratComp hdom_t hdom_s (toFunc A),
        group2Trans_eval_poly ty t hdom_t A,
        group2Trans_eval_poly ty s hdom_s (group2ShiftPoly ty t A),
        group2Trans_eval_poly ty (group2Mul ty s t) hdom_st A,
        group2ShiftPoly_comp]
  have hB : ratPullback (ratComp (group2Trans ty t) (group2Trans ty s) hdom_s)
      (jacobian_ratComp_ne_zero hdom_s hdom_t) (toFunc B) =
      ratPullback (group2Trans ty (group2Mul ty s t)) hdom_st (toFunc B) := by
    rw [← ratPullback_ratComp hdom_t hdom_s (toFunc B),
        group2Trans_eval_poly ty t hdom_t B,
        group2Trans_eval_poly ty s hdom_s (group2ShiftPoly ty t B),
        group2Trans_eval_poly ty (group2Mul ty s t) hdom_st B,
        group2ShiftPoly_comp]
  rw [hAB, map_div₀, map_div₀, hA, hB]

def swPoly {k : Type*} [CommSemiring k] : PlanePoly k ≃ₐ[k] PlanePoly k :=
  MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)

lemma swPoly_invol {k : Type*} [CommSemiring k] (R : PlanePoly k) :
    swPoly (swPoly R) = R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [swPoly, MvPolynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, map_mul, ha]; congr 1
    fin_cases j <;> simp [swPoly, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

/-! ### `∂₁ w = 0` under `X₁`-scaling invariance -/

lemma planeFunc_pderiv1_zero_of_mul_inv {k : Type*} [Field k] [CharZero k]
    {P Q : PlanePoly k} (hQ : Q ≠ 0) (w : PlaneFunc k) (hw : w = toFunc P / toFunc Q)
    (S : Set k) (hS : Set.Infinite S) (hS0 : ∀ t ∈ S, t ≠ 0)
    (hinv : ∀ t ∈ S,
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X 1) P) /
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X 1) Q) =
      toFunc P / toFunc Q) :
    pderivFunc 1 w = 0 := by
  let ψ : PlaneRatMap k := (toFunc (MvPolynomial.X 1), toFunc (MvPolynomial.X 0))
  have hψ_dom : jacobian ψ ≠ 0 := by
    unfold jacobian; rw [pderivFunc_X, pderivFunc_X, pderivFunc_X, pderivFunc_X]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_zero, zero_sub,
      show (1 : Fin 2) ≠ 0 by decide, mul_one]
    intro h0
    have h1 : (-1 : PlaneFunc k) ≠ 0 := by
      rw [show (-1 : PlaneFunc k) = toFunc (MvPolynomial.C (-1 : k)) by rw [toFunc_C, map_neg, map_one]]
      exact toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
    exact h1 h0
  have hsw_pb : ∀ R : PlanePoly k, toFunc (swPoly R) = aevalRat ψ R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C a => simp [swPoly, toFunc_C]
    | add a b ha hb => rw [map_add, map_add, toFunc_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, toFunc_mul, ha]; congr 1
      fin_cases j
      · change toFunc (swPoly (MvPolynomial.X (0 : Fin 2))) = aevalRat ψ (MvPolynomial.X (0 : Fin 2))
        have h0 : swPoly (MvPolynomial.X (0 : Fin 2)) = (MvPolynomial.X (1 : Fin 2) : PlanePoly k) := by
          dsimp only [swPoly]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            show Equiv.swap (0 : Fin 2) 1 0 = 1 by decide]
        rw [h0, aevalRat_X0 ψ]
      · change toFunc (swPoly (MvPolynomial.X (1 : Fin 2))) = aevalRat ψ (MvPolynomial.X (1 : Fin 2))
        have h1 : swPoly (MvPolynomial.X (1 : Fin 2)) = (MvPolynomial.X (0 : Fin 2) : PlanePoly k) := by
          dsimp only [swPoly]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide]
        rw [h1, aevalRat_X1 ψ]
  have hswC : ∀ a : k, swPoly (MvPolynomial.C a) = MvPolynomial.C a := fun a => by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
  have hsw_Q : swPoly Q ≠ 0 := fun h0 => hQ (swPoly.injective (by rw [h0, map_zero]))
  have hsw_inv : ∀ t ∈ S,
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) (swPoly P)) /
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) (swPoly Q)) =
      toFunc (swPoly P) / toFunc (swPoly Q) := fun t ht => by
    have hsw_aeval : ∀ R : PlanePoly k,
        toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) (swPoly R)) =
        toFunc (swPoly (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X 1) R)) := fun R => by
      induction R using MvPolynomial.induction_on with
      | C c =>
        rw [hswC c, MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hswC c]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, toFunc_add, toFunc_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, map_mul, map_mul, map_mul, toFunc_mul, toFunc_mul, ha]; congr 1
        fin_cases j
        · change toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i)
              (swPoly (MvPolynomial.X 0))) =
            toFunc (swPoly (MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X 1) (MvPolynomial.X 0)))
          have h0 : swPoly (MvPolynomial.X (0 : Fin 2)) = (MvPolynomial.X (1 : Fin 2) : PlanePoly k) := by
            dsimp only [swPoly]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
              show Equiv.swap (0 : Fin 2) 1 0 = 1 by decide]
          simp only [h0, MvPolynomial.aeval_X, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        · change toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i)
              (swPoly (MvPolynomial.X 1))) =
            toFunc (swPoly (MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X 1) (MvPolynomial.X 1)))
          have h1' : swPoly (MvPolynomial.X (1 : Fin 2)) = (MvPolynomial.X (0 : Fin 2) : PlanePoly k) := by
            dsimp only [swPoly]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
              show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide]
          simp only [h1', MvPolynomial.aeval_X, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            map_mul, hswC]
    have h1 := congr_arg (ratPullback ψ hψ_dom) (hinv t ht)
    rw [map_div₀, map_div₀, ratPullback_toFunc, ratPullback_toFunc, ratPullback_toFunc, ratPullback_toFunc,
        ← hsw_pb P, ← hsw_pb Q,
        ← hsw_pb (MvPolynomial.aeval _ P), ← hsw_pb (MvPolynomial.aeval _ Q)] at h1
    rw [hsw_aeval P, hsw_aeval Q]; exact h1
  have hd0 := planeFunc_pderiv0_zero_of_mul_inv hsw_Q (toFunc (swPoly P) / toFunc (swPoly Q)) rfl S hS hS0 hsw_inv
  have h1 := congr_arg (ratPullback ψ hψ_dom) hd0
  have hpderiv_sw : ∀ f : PlaneFunc k, ratPullback ψ hψ_dom (pderivFunc 0 f) = pderivFunc 1 (ratPullback ψ hψ_dom f) := fun f => by
    have h := pderivFunc_ratPullback 1 ψ hψ_dom f
    have h1' : pderivFunc 1 ψ.1 = 1 := by dsimp only [ψ]; rw [pderivFunc_X]; simp
    have h0 : pderivFunc 1 ψ.2 = 0 := by dsimp only [ψ]; rw [pderivFunc_X]; simp
    rw [h1', h0, mul_one, mul_zero, add_zero] at h; exact h.symm
  rw [hpderiv_sw] at h1
  have hw' : ratPullback ψ hψ_dom (toFunc (swPoly P) / toFunc (swPoly Q)) = w := by
    rw [map_div₀, ratPullback_toFunc, ratPullback_toFunc, ← hsw_pb (swPoly P), ← hsw_pb (swPoly Q),
        swPoly_invol, swPoly_invol, hw]
  rw [hw', map_zero] at h1; exact h1
/-! ### `∂₀ g = 0` under ALL `X₀`-translations -/
private def polyToFin1 {k : Type*} [CommSemiring k] : Polynomial k →+* MvPolynomial (Fin 1) k :=
  Polynomial.eval₂RingHom (MvPolynomial.C : k →+* MvPolynomial (Fin 1) k) (MvPolynomial.X (0 : Fin 1))
private lemma polyToFin1_C {k : Type*} [CommSemiring k] (c : k) :
    polyToFin1 (Polynomial.C c) = MvPolynomial.C c := by
  simp [polyToFin1]
private lemma polyToFin1_X {k : Type*} [CommSemiring k] :
    polyToFin1 (Polynomial.X : Polynomial k) = MvPolynomial.X (0 : Fin 1) := by
  simp [polyToFin1]
private def fin1EquivPoly {k : Type*} [CommSemiring k] :
    MvPolynomial (Fin 1) k →+* Polynomial k :=
  (Polynomial.mapRingHom (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingHom).comp
    (MvPolynomial.finSuccEquiv k 0).toRingHom
private lemma fin1EquivPoly_injective {k : Type*} [CommSemiring k] :
    Function.Injective (fin1EquivPoly (k := k)) :=
  (Polynomial.map_injective _ (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).injective).comp
    (MvPolynomial.finSuccEquiv k 0).injective
private lemma fin1EquivPoly_C {k : Type*} [CommSemiring k] (c : k) :
    fin1EquivPoly (MvPolynomial.C c) = Polynomial.C c := by
  change ((MvPolynomial.finSuccEquiv k 0 (MvPolynomial.C c)).map
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingHom) = Polynomial.C c
  rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
  change ((Polynomial.C (MvPolynomial.C c)).map
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingHom) = Polynomial.C c
  rw [Polynomial.map_C]
  congr 1
  have h1 : (MvPolynomial.isEmptyAlgEquiv k (Fin 0)) (MvPolynomial.C c) = c := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; simp
  exact h1
private lemma finSuccEquiv_X0 {k : Type*} [CommSemiring k] (n : ℕ) :
    MvPolynomial.finSuccEquiv k n (MvPolynomial.X (0 : Fin (n + 1))) = Polynomial.X := by
  rw [MvPolynomial.finSuccEquiv_apply,
      MvPolynomial.eval₂Hom_X' (R := k) (S₁ := Polynomial (MvPolynomial (Fin n) k))]; rfl
private lemma fin1EquivPoly_X {k : Type*} [CommSemiring k] :
    fin1EquivPoly (k := k) (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := by
  change ((MvPolynomial.finSuccEquiv k 0 (MvPolynomial.X (0 : Fin 1))).map
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingHom) = Polynomial.X
  rw [finSuccEquiv_X0, Polynomial.map_X]
private lemma fin1EquivPoly_polyToFin1 {k : Type*} [CommSemiring k] (r : Polynomial k) :
    fin1EquivPoly (polyToFin1 r) = r := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToFin1_C, polyToFin1_X,
        map_mul, map_pow, fin1EquivPoly_C, fin1EquivPoly_X, Polynomial.C_mul_X_pow_eq_monomial]
private lemma fin1EquivPoly_eval {k : Type*} [CommSemiring k] (a₁ : k) (r : MvPolynomial (Fin 1) k) :
    (fin1EquivPoly (k := k) r).eval a₁ = MvPolynomial.eval (fun _ : Fin 1 => a₁) r := by
  induction r using MvPolynomial.induction_on with
  | C c => rw [fin1EquivPoly_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | mul_X a j ha =>
    simp only [map_mul, Polynomial.eval_mul, ha]; congr 1
    fin_cases j; simp only [Fin.zero_eta, fin1EquivPoly_X, Polynomial.eval_X, MvPolynomial.eval_X]
private lemma exists_eval_fin1_ne_zero {k : Type*} [Field k] [IsAlgClosed k]
    {r : MvPolynomial (Fin 1) k} (hr : r ≠ 0) :
    ∃ a₁ : k, MvPolynomial.eval (fun _ : Fin 1 => a₁) r ≠ 0 := by
  let s : Polynomial k := fin1EquivPoly r
  have hs : s ≠ 0 := fun h0 => hr (fin1EquivPoly_injective (h0.trans (map_zero _).symm))
  obtain ⟨a₁, ha₁⟩ := (Set.infinite_univ.sdiff (finite_eval_zero hs)).nonempty
  exact ⟨a₁, by rw [← fin1EquivPoly_eval]; exact ha₁.2⟩
private lemma eval_aeval_X0_shift {k : Type*} [CommSemiring k] (t : k) (x : Fin 2 → k)
    (R : PlanePoly k) :
    MvPolynomial.eval x (MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) R) =
    MvPolynomial.eval ![x 0 + t, x 1] R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1; fin_cases j <;> simp [show (1 : Fin 2) ≠ 0 by decide]
private lemma rename_succ_finSuccEquiv {k : Type*} [CommSemiring k] (x : MvPolynomial (Fin 1) k) :
    MvPolynomial.finSuccEquiv k 1 (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) x) = Polynomial.C x := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]; rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, map_mul, map_mul, ha, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ]
private lemma pderiv0_rename_succ {k : Type*} [CommSemiring k] (x : MvPolynomial (Fin 1) k) :
    MvPolynomial.pderiv 0 (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) x) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a j ha =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha,
        MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, mul_zero, add_zero]
/-- Any polynomial `f` over a char-0 domain satisfying `f(X + 1) = f` is constant (`f = C (f.coeff 0)`). -/
private lemma poly_eq_C_of_shift_one {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {f : Polynomial R} (hf : f.comp (Polynomial.X + 1) = f) :
    f = Polynomial.C (f.coeff 0) := by
  have hderiv_shift : ∀ g : Polynomial R, g.comp (Polynomial.X + 1) = g →
      g.derivative.comp (Polynomial.X + 1) = g.derivative := fun g hg => by
    have hd := congr_arg Polynomial.derivative hg
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_one, add_zero, one_mul] at hd
    exact hd
  have hdeg0_of_deriv0 : ∀ g : Polynomial R, g.derivative = 0 → g.natDegree = 0 := fun g hd => by
    by_contra hne
    have hge : 1 ≤ g.natDegree := by omega
    have hlc := congr_arg (fun p : Polynomial R => p.coeff (g.natDegree - 1)) hd
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        show g.natDegree - 1 + 1 = g.natDegree by omega] at hlc
    have hrc : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0] at hne; simp at hne)
    have h1 : ((g.natDegree - 1 : ℕ) : R) + 1 = (g.natDegree : R) := by
      rw [Nat.cast_sub hge, Nat.cast_one, sub_add_cancel]
    rw [h1] at hlc
    exact mul_ne_zero hrc (Nat.cast_ne_zero.mpr (by omega)) hlc
  suffices ∀ n : ℕ, ∀ g : Polynomial R, g.comp (Polynomial.X + 1) = g → g.natDegree = n →
      g = Polynomial.C (g.coeff 0) from this f.natDegree f hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hdeg
    by_cases hn0 : n = 0
    · exact Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hn0)
    · have hd_shift := hderiv_shift g hg
      have hd_lt : g.derivative.natDegree < n := by
        rw [← hdeg]; exact Polynomial.natDegree_derivative_lt (by omega)
      have hdC : g.derivative = Polynomial.C (g.derivative.coeff 0) :=
        ih g.derivative.natDegree hd_lt g.derivative hd_shift rfl
      set c := g.derivative.coeff 0
      let L : Polynomial R := g - Polynomial.C c * Polynomial.X
      have hLd0 : L.derivative = 0 := by
        dsimp only [L]; rw [Polynomial.derivative_sub, Polynomial.derivative_mul,
            Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one, hdC, sub_self]
      have hLdeg0 : L.natDegree = 0 := hdeg0_of_deriv0 L hLd0
      have hLC : L = Polynomial.C (L.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hLdeg0
      have hg_eq : g = Polynomial.C c * Polynomial.X + Polynomial.C (L.coeff 0) := by
        have := sub_eq_iff_eq_add.mp hLC
        rw [this]; ring
      have hcomp_eq : Polynomial.C c * (Polynomial.X + 1) + Polynomial.C (L.coeff 0) =
          Polynomial.C c * Polynomial.X + Polynomial.C (L.coeff 0) := by
        calc Polynomial.C c * (Polynomial.X + 1) + Polynomial.C (L.coeff 0)
            = (Polynomial.C c * Polynomial.X + Polynomial.C (L.coeff 0)).comp (Polynomial.X + 1) := by
              simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
          _ = g.comp (Polynomial.X + 1) := by rw [← hg_eq]
          _ = Polynomial.C c * Polynomial.X + Polynomial.C (L.coeff 0) := hg.trans hg_eq
      have h0 := congr_arg (fun p : Polynomial R => p.coeff 0) hcomp_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, Polynomial.coeff_one_zero, mul_zero, mul_one, zero_add] at h0
      have hgd0 : g.derivative = 0 := by rw [hdC, show c = 0 by linear_combination h0, map_zero]
      have := hdeg0_of_deriv0 g hgd0; omega
private lemma pderiv0_zero_of_poly_add_inv {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {R : PlanePoly k}
    (hinv : ∀ t : k, MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) R = R) :
    MvPolynomial.pderiv 0 R = 0 := by
  by_cases hR0 : R = 0
  · rw [hR0, map_zero]
  let r : Polynomial (MvPolynomial (Fin 1) k) := MvPolynomial.finSuccEquiv k 1 R
  have hr_ne : r ≠ 0 := fun h0 => hR0 ((MvPolynomial.finSuccEquiv k 1).injective (by simpa [r] using h0))
  have hd0 : r.natDegree = 0 := by
    by_contra hdne
    let d : ℕ := r.natDegree
    obtain ⟨a₁, ha₁⟩ := exists_eval_fin1_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr_ne)
    let s : Polynomial k := r.map (MvPolynomial.eval (fun _ : Fin 1 => a₁))
    have hs_deg : s.natDegree = d := by
      have hle : s.natDegree ≤ d := Polynomial.natDegree_map_le
      have hge : d ≤ s.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact ha₁)
      omega
    have hs_shift : ∀ τ t : k, s.eval (τ + t) = s.eval τ := fun τ t => by
      have hev : ∀ u : k, s.eval u = MvPolynomial.eval (Fin.cons u (fun _ : Fin 1 => a₁)) R := fun u => by
        change ((MvPolynomial.finSuccEquiv k 1 R).map (MvPolynomial.eval (fun _ : Fin 1 => a₁))).eval u = _
        rw [eval_finSuccEquiv_map]
      have hcons : ∀ u : k, Fin.cons u (fun _ : Fin 1 => a₁) = ![u, a₁] := fun u => by
        ext j; fin_cases j <;> rfl
      rw [hev (τ + t), hev τ, hcons (τ + t), hcons τ]
      have hsh := eval_aeval_X0_shift t ![τ, a₁] R
      have hvec : ![( ![τ, a₁] ) 0 + t, ( ![τ, a₁] ) 1] = ![τ + t, a₁] := by ext j; fin_cases j <;> simp
      rw [hvec] at hsh; rw [← hsh, hinv t]
    have hcomp : s.comp (Polynomial.X + 1) = s :=
      Polynomial.funext fun τ => by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        simpa using hs_shift τ 1
    have hsC := poly_eq_C_of_shift_one hcomp
    have := congr_arg Polynomial.natDegree hsC
    rw [Polynomial.natDegree_C, hs_deg] at this; exact hdne this
  have hC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hR : R = MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (r.coeff 0) := by
    apply (MvPolynomial.finSuccEquiv k 1).injective
    change r = MvPolynomial.finSuccEquiv k 1 (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (r.coeff 0))
    rw [rename_succ_finSuccEquiv]; exact hC
  rw [hR]; exact pderiv0_rename_succ _
private lemma polyToFin1_pow_ne_zero {k : Type*} [Field k] {c₀ : Polynomial k} (hc₀ : c₀ ≠ 0) :
    polyToFin1 (c₀ ^ 2) ≠ 0 := fun h0 =>
  pow_ne_zero 2 hc₀ (by rw [← fin1EquivPoly_polyToFin1 (c₀ ^ 2), h0, map_zero])
private lemma comp_finSuccEquiv_shift {k : Type*} [CommSemiring k] (t : k) (R : PlanePoly k) :
    (MvPolynomial.finSuccEquiv k 1 R).comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)) =
    MvPolynomial.finSuccEquiv k 1 (MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) R) := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    have hca : MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (MvPolynomial.C c) =
        MvPolynomial.C c := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    rw [hca, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    change (Polynomial.C (MvPolynomial.C c)).comp _ = Polynomial.C (MvPolynomial.C c)
    rw [Polynomial.C_comp]
  | add a b ha hb => rw [map_add, Polynomial.add_comp, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, Polynomial.mul_comp, map_mul, map_mul, ha, MvPolynomial.aeval_X]
    congr 1; fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, map_add]
      rw [finSuccEquiv_X0, Polynomial.X_comp, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]; rfl
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, MvPolynomial.finSuccEquiv_X_succ, Polynomial.C_comp]
private lemma coprime_shift_const {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {c₀ : Polynomial k} {P Q : PlanePoly k} (hc₀ : c₀ ≠ 0)
    {dK p'K q'K aK bK : Polynomial (FractionRing (Polynomial k))}
    (hp'K : Polynomial.mapRingHom ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp fin1EquivPoly)
        (MvPolynomial.finSuccEquiv k 1 P) = dK * p'K)
    (hq'K : Polynomial.mapRingHom ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp fin1EquivPoly)
        (MvPolynomial.finSuccEquiv k 1 Q) = dK * q'K)
    (hdK_ne : dK ≠ 0) (hq'K_ne : q'K ≠ 0) (habK : aK * p'K + bK * q'K = 1)
    {P' Q' A B : Polynomial (MvPolynomial (Fin 1) k)}
    (hφP' : Polynomial.mapRingHom ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp fin1EquivPoly) P' =
      Polynomial.C (algebraMap (Polynomial k) _ c₀) * p'K)
    (hφQ' : Polynomial.mapRingHom ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp fin1EquivPoly) Q' =
      Polynomial.C (algebraMap (Polynomial k) _ c₀) * q'K)
    (hφA : Polynomial.mapRingHom ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp fin1EquivPoly) A =
      Polynomial.C (algebraMap (Polynomial k) _ c₀) * aK)
    (hφB : Polynomial.mapRingHom ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp fin1EquivPoly) B =
      Polynomial.C (algebraMap (Polynomial k) _ c₀) * bK)
    (hPQ : ∀ t : k,
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) P * Q =
      P * MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q) :
    P' = Polynomial.C (P'.coeff 0) ∧ Q' = Polynomial.C (Q'.coeff 0) ∧ Q' ≠ 0 := by
  let e : PlanePoly k ≃ₐ[k] Polynomial (MvPolynomial (Fin 1) k) := MvPolynomial.finSuccEquiv k 1
  let ι : Polynomial k →+* FractionRing (Polynomial k) := algebraMap _ _
  let φ : Polynomial (MvPolynomial (Fin 1) k) →+* Polynomial (FractionRing (Polynomial k)) :=
    Polynomial.mapRingHom (ι.comp fin1EquivPoly)
  have hφ_inj : Function.Injective φ :=
    Polynomial.map_injective (ι.comp fin1EquivPoly)
      (fun a b h => fin1EquivPoly_injective (IsFractionRing.injective (Polynomial k) _ h))
  have hφC : ∀ r : Polynomial k, φ (Polynomial.C (polyToFin1 r)) = Polynomial.C (ι r) := fun r => by
    change Polynomial.map (ι.comp fin1EquivPoly) (Polynomial.C (polyToFin1 r)) = _
    rw [Polynomial.map_C]; congr 1; exact congr_arg ι (fin1EquivPoly_polyToFin1 r)
  have hφC' : ∀ a : MvPolynomial (Fin 1) k, φ (Polynomial.C a) = Polynomial.C (ι (fin1EquivPoly a)) := fun _ =>
    Polynomial.map_C _
  have hιc₀_ne : (ι c₀) ≠ 0 :=
    fun h0 => hc₀ (IsFractionRing.injective (Polynomial k) _ (h0.trans (map_zero _).symm))
  have hQ'_ne : Q' ≠ 0 := fun h0 => mul_ne_zero (Polynomial.C_ne_zero.mpr hιc₀_ne) hq'K_ne
    (by rw [← hφQ', h0, map_zero])
  let c₀2P : Polynomial (MvPolynomial (Fin 1) k) := Polynomial.C (polyToFin1 (c₀ ^ 2))
  have hbez_int : A * P' + B * Q' = c₀2P := by
    apply hφ_inj
    rw [map_add, map_mul, map_mul, hφA, hφP', hφB, hφQ', hφC, map_pow, sq]
    have hC2 : (Polynomial.C (ι c₀) : Polynomial (FractionRing (Polynomial k))) ^ 2 =
        Polynomial.C (ι c₀ * ι c₀) := by rw [sq, ← Polynomial.C_mul]
    linear_combination Polynomial.C (ι c₀ * ι c₀) * habK + (aK * p'K + bK * q'K) * hC2
  have hP'Q' : ∀ t : k, P'.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)) * Q' =
      P' * Q'.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)) := fun t => by
    apply hφ_inj
    have hcomp_φ : ∀ (t : k) (R : Polynomial (MvPolynomial (Fin 1) k)),
        φ (R.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t))) =
        (φ R).comp (Polynomial.X + Polynomial.C (ι (Polynomial.C t))) := fun t R => by
      have hφX : φ Polynomial.X = Polynomial.X := Polynomial.map_X _
      induction R using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.add_comp, map_add, map_add, Polynomial.add_comp, ha, hb]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.C_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, map_pow,
            hφC' a, hφX, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
        congr 2
        change Polynomial.map (ι.comp fin1EquivPoly) (Polynomial.X + Polynomial.C (MvPolynomial.C t)) = _
        rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, RingHom.comp_apply, fin1EquivPoly_C]
    rw [map_mul, map_mul, hcomp_φ t P', hcomp_φ t Q', hφP', hφQ']
    have hpq_t' : p'K.comp (Polynomial.X + Polynomial.C (ι (Polynomial.C t))) * q'K =
        p'K * q'K.comp (Polynomial.X + Polynomial.C (ι (Polynomial.C t))) := by
      have hφ_comp : ∀ R : PlanePoly k,
          φ (e (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) R)) =
          (φ (e R)).comp (Polynomial.X + Polynomial.C (ι (Polynomial.C t))) := fun R => by
        rw [← comp_finSuccEquiv_shift t R, hcomp_φ t (e R)]
      have h1 := congr_arg (fun R => φ (e R)) (hPQ t)
      simp only [map_mul] at h1
      rw [hφ_comp P, hφ_comp Q, hp'K, hq'K] at h1
      simp only [Polynomial.mul_comp] at h1
      have hdKc_ne : dK.comp (Polynomial.X + Polynomial.C (ι (Polynomial.C t))) ≠ 0 := fun h0 =>
        hdK_ne (by
          have := congr_arg (fun p => p.comp (Polynomial.X - Polynomial.C (ι (Polynomial.C t)))) h0
          simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp] using this)
      apply mul_left_cancel₀ (mul_ne_zero hdK_ne hdKc_ne); linear_combination h1
    simp only [Polynomial.mul_comp, Polynomial.C_comp]
    linear_combination (Polynomial.C (ι c₀) ^ 2) * hpq_t'
  have hQ'_dvd : ∀ t : k, Q' ∣ c₀2P * Q'.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)) := fun t => by
    refine ⟨A * P'.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)) +
      B * Q'.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)), ?_⟩
    dsimp only [c₀2P] at hbez_int ⊢
    linear_combination - Q'.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)) * hbez_int - A * hP'Q' t
  have hQ'_deg : Q'.natDegree = 0 := by
    by_contra hne
    let lcQ : MvPolynomial (Fin 1) k := Q'.leadingCoeff
    have hlcQ_ne : lcQ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ'_ne
    let f1 : Polynomial k := fin1EquivPoly lcQ * (c₀ ^ 2)
    have hf1_ne : f1 ≠ 0 := mul_ne_zero
      (fun h0 => hlcQ_ne (fin1EquivPoly_injective (h0.trans (map_zero _).symm))) (pow_ne_zero 2 hc₀)
    obtain ⟨a₁, ha₁⟩ := (Set.infinite_univ.sdiff (finite_eval_zero hf1_ne)).nonempty
    have hf1_a₁ : f1.eval a₁ ≠ 0 := ha₁.2
    have hlc_a₁ : MvPolynomial.eval (fun _ : Fin 1 => a₁) lcQ ≠ 0 := fun h0 =>
      hf1_a₁ (by dsimp only [f1]; rw [Polynomial.eval_mul, fin1EquivPoly_eval, h0, zero_mul])
    let s : Polynomial k := Q'.map (MvPolynomial.eval (fun _ : Fin 1 => a₁))
    have hs_deg : s.natDegree = Q'.natDegree := by
      have hle : s.natDegree ≤ Q'.natDegree := Polynomial.natDegree_map_le
      have hge : Q'.natDegree ≤ s.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hlc_a₁)
      omega
    have hs_ne : s ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hs_deg; omega
    have hs_deg_ne : s.degree ≠ 0 := fun h0 => by
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
    obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root s hs_deg_ne
    have hroots : ∀ (t : k) (n : ℕ), s.eval (r₀ + (n : k) * t) = 0 := fun t n => by
      induction n with
      | zero => simpa [Polynomial.IsRoot] using hr₀
      | succ m ih =>
        obtain ⟨u, hu⟩ := hQ'_dvd t
        have hmap : Polynomial.C ((c₀ ^ 2).eval a₁) * s.comp (Polynomial.X + Polynomial.C t) =
            s * (u.map (MvPolynomial.eval (fun _ : Fin 1 => a₁))) := by
          have hX_map : (Polynomial.X + Polynomial.C t : Polynomial k) =
              Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => a₁))
                (Polynomial.X + Polynomial.C (MvPolynomial.C t)) := by simp
          have hu' : Polynomial.C (polyToFin1 (c₀ ^ 2)) *
              Q'.comp (Polynomial.X + Polynomial.C (MvPolynomial.C t)) = Q' * u := hu
          have hm := congr_arg (Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => a₁))) hu'
          simp only [Polynomial.map_mul, Polynomial.map_C, ← fin1EquivPoly_eval,
              fin1EquivPoly_polyToFin1] at hm
          dsimp only [s]; rw [hX_map, ← Polynomial.map_comp]; exact hm
        have hev := congr_arg (Polynomial.eval (r₀ + (m : k) * t)) hmap
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, ih, zero_mul] at hev
        have hc2_ev : (c₀ ^ 2).eval a₁ ≠ 0 := by
          have hf1' : (fin1EquivPoly lcQ).eval a₁ * (c₀ ^ 2).eval a₁ ≠ 0 := by
            simpa only [f1, Polynomial.eval_mul] using hf1_a₁
          exact (mul_ne_zero_iff.mp hf1').2
        have hs0 : s.eval (r₀ + (m : k) * t + t) = 0 := (mul_eq_zero.mp hev).resolve_left hc2_ev
        rwa [show r₀ + ((m + 1 : ℕ) : k) * t = r₀ + (m : k) * t + t by push_cast; ring]
    have hroots1 : ∀ n : ℕ, s.eval (r₀ + (n : k)) = 0 := fun n => by simpa using hroots 1 n
    have hinj : Function.Injective (fun n : ℕ => r₀ + (n : k)) := fun a b hab =>
      Nat.cast_injective (by linear_combination hab)
    exact (Set.infinite_range_of_injective hinj |>.mono (by rintro _ ⟨n, rfl⟩; exact hroots1 n))
      (finite_eval_zero hs_ne)
  have hQ'C : Q' = Polynomial.C (Q'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ'_deg
  have hP'_inv1 : P'.comp (Polynomial.X + 1) = P' := by
    have h1 := hP'Q' 1
    have hQ'c : Q'.comp (Polynomial.X + 1) = Q' := by rw [hQ'C, Polynomial.C_comp]
    have h1' : P'.comp (Polynomial.X + 1) * Q' = P' * Q'.comp (Polynomial.X + 1) := by
      simpa only [map_one] using h1
    exact mul_right_cancel₀ hQ'_ne (by rwa [hQ'c] at h1')
  exact ⟨poly_eq_C_of_shift_one hP'_inv1, hQ'C, hQ'_ne⟩
private lemma poly_relPrime_of_add_shift {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {P Q : PlanePoly k} (hQ : Q ≠ 0)
    (hPQ : ∀ t : k,
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) P * Q =
      P * MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q) :
    ∃ (c₀ : Polynomial k) (P' Q' : Polynomial (MvPolynomial (Fin 1) k)),
      c₀ ≠ 0 ∧ Q' ≠ 0 ∧ Q' = Polynomial.C (Q'.coeff 0) ∧
      (∃ D : PlanePoly k,
        toFunc D ≠ 0 ∧
        toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2))) * toFunc P =
          toFunc D * toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (P'.coeff 0)) ∧
        toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2))) * toFunc Q =
          toFunc D * toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (Q'.coeff 0))) := by
  classical
  let e : PlanePoly k ≃ₐ[k] Polynomial (MvPolynomial (Fin 1) k) := MvPolynomial.finSuccEquiv k 1
  let p : Polynomial (MvPolynomial (Fin 1) k) := e P
  let q : Polynomial (MvPolynomial (Fin 1) k) := e Q
  have hq_ne : q ≠ 0 := fun hq0 => hQ (e.injective (by simpa [q] using hq0))
  let K := FractionRing (Polynomial k)
  let ι : Polynomial k →+* K := algebraMap (Polynomial k) K
  let φ : Polynomial (MvPolynomial (Fin 1) k) →+* Polynomial K :=
    Polynomial.mapRingHom (ι.comp fin1EquivPoly)
  have hφ_inj : Function.Injective φ :=
    Polynomial.map_injective (ι.comp fin1EquivPoly)
      (fun a b h => fin1EquivPoly_injective (IsFractionRing.injective (Polynomial k) K h))
  let pK : Polynomial K := φ p
  let qK : Polynomial K := φ q
  have hqK_ne : qK ≠ 0 := fun h0 => hq_ne (hφ_inj (h0.trans (map_zero _).symm))
  let dK : Polynomial K := EuclideanDomain.gcd pK qK
  obtain ⟨p'K, hp'K⟩ := EuclideanDomain.gcd_dvd_left pK qK
  obtain ⟨q'K, hq'K⟩ := EuclideanDomain.gcd_dvd_right pK qK
  change pK = dK * p'K at hp'K
  change qK = dK * q'K at hq'K
  have hdK_ne : dK ≠ 0 := fun hd0 => hqK_ne (by rw [hd0, zero_mul] at hq'K; exact hq'K)
  have hq'K_ne : q'K ≠ 0 := fun h0 => hqK_ne (by rw [h0, mul_zero] at hq'K; exact hq'K)
  obtain ⟨aK, bK, habK⟩ : IsCoprime p'K q'K := by
    refine ⟨EuclideanDomain.gcdA pK qK, EuclideanDomain.gcdB pK qK, ?_⟩
    apply mul_left_cancel₀ hdK_ne
    have hbez := EuclideanDomain.gcd_eq_gcd_ab pK qK
    calc dK * (EuclideanDomain.gcdA pK qK * p'K + EuclideanDomain.gcdB pK qK * q'K)
        = dK * p'K * EuclideanDomain.gcdA pK qK + dK * q'K * EuclideanDomain.gcdB pK qK := by ring
      _ = pK * EuclideanDomain.gcdA pK qK + qK * EuclideanDomain.gcdB pK qK := by rw [← hp'K, ← hq'K]
      _ = dK := hbez.symm
      _ = dK * 1 := (mul_one dK).symm
  have hden : ∀ (x : K), ∃ (a b : Polynomial k), b ≠ 0 ∧ x * ι b = ι a := fun x => by
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial k)) x
    exact ⟨a, b.1, mem_nonZeroDivisors_iff_ne_zero.mp b.2, hb⟩
  let denOf : K → Polynomial k := fun x => (hden x).choose_spec.choose
  have hden_ne : ∀ x : K, denOf x ≠ 0 := fun x => (hden x).choose_spec.choose_spec.1
  have hden_spec : ∀ x : K, x * ι (denOf x) = ι (hden x).choose := fun x => (hden x).choose_spec.choose_spec.2
  let S : Finset (Polynomial k) :=
    (dK.support.image (fun i => denOf (dK.coeff i))) ∪ (p'K.support.image (fun i => denOf (p'K.coeff i))) ∪
    (q'K.support.image (fun i => denOf (q'K.coeff i))) ∪ (aK.support.image (fun i => denOf (aK.coeff i))) ∪
    (bK.support.image (fun i => denOf (bK.coeff i)))
  let c₀ : Polynomial k := ∏ b ∈ S, b
  have hc₀_ne : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => by
    simp only [S, Finset.mem_union, Finset.mem_image] at hb
    rcases hb with ((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) <;> exact hden_ne _
  have hclr_one : ∀ (F : Polynomial K) (hF : F.support.image (fun i => denOf (F.coeff i)) ⊆ S) (i : ℕ),
      ∃ a : MvPolynomial (Fin 1) k, ι c₀ * F.coeff i = ι (fin1EquivPoly a) := fun F hsub i => by
    by_cases hi : i ∈ F.support
    · let a := (hden (F.coeff i)).choose; let b := denOf (F.coeff i)
      have hb_mem : b ∈ S := hsub (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      refine ⟨polyToFin1 (a * ∏ x ∈ S.erase b, x), ?_⟩
      have hprod : ι c₀ = ι b * ι (∏ x ∈ S.erase b, x) := by
        dsimp only [c₀]; rw [← Finset.mul_prod_erase S (fun x => x) hb_mem, map_mul]
      rw [fin1EquivPoly_polyToFin1, map_mul, ← hden_spec (F.coeff i), hprod]; ring
    · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero, map_zero]⟩
  have hclr_any : ∀ (F : Polynomial K), F.support.image (fun i => denOf (F.coeff i)) ⊆ S →
      ∃ G : Polynomial (MvPolynomial (Fin 1) k), φ G = Polynomial.C (ι c₀) * F := fun F hsub => by
    refine ⟨∑ i ∈ F.support, Polynomial.monomial i (hclr_one F hsub i).choose, ?_⟩
    change Polynomial.map (ι.comp fin1EquivPoly) _ = _; rw [Polynomial.map_sum]
    conv_rhs => rw [F.as_sum_support_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_monomial, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_monomial]
    congr 1; exact ((hclr_one F hsub i).choose_spec).symm
  have hd_sub : dK.support.image (fun i => denOf (dK.coeff i)) ⊆ S := fun _ hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have hp'_sub : p'K.support.image (fun i => denOf (p'K.coeff i)) ⊆ S := fun _ hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have hq'_sub : q'K.support.image (fun i => denOf (q'K.coeff i)) ⊆ S := fun _ hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have ha_sub : aK.support.image (fun i => denOf (aK.coeff i)) ⊆ S := fun _ hx =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hb_sub : bK.support.image (fun i => denOf (bK.coeff i)) ⊆ S := fun _ hx =>
    Finset.mem_union_right _ hx
  obtain ⟨D, hφD⟩ := hclr_any dK hd_sub; obtain ⟨P', hφP'⟩ := hclr_any p'K hp'_sub
  obtain ⟨Q', hφQ'⟩ := hclr_any q'K hq'_sub; obtain ⟨A, hφA⟩ := hclr_any aK ha_sub
  obtain ⟨B, hφB⟩ := hclr_any bK hb_sub
  let c₀P : Polynomial (MvPolynomial (Fin 1) k) := Polynomial.C (polyToFin1 c₀)
  have hφC : ∀ r : Polynomial k, φ (Polynomial.C (polyToFin1 r)) = Polynomial.C (ι r) := fun r => by
    change Polynomial.map (ι.comp fin1EquivPoly) (Polynomial.C (polyToFin1 r)) = _
    rw [Polynomial.map_C]; congr 1; exact congr_arg ι (fin1EquivPoly_polyToFin1 r)
  have hιc₀_ne : (ι c₀ : K) ≠ 0 :=
    fun h0 => hc₀_ne (IsFractionRing.injective (Polynomial k) K (h0.trans (map_zero _).symm))
  have hrel_c : c₀P * c₀P * p = D * P' ∧ c₀P * c₀P * q = D * Q' := by
    constructor
    · apply hφ_inj; rw [map_mul, map_mul, map_mul, hφC, hφD, hφP']
      linear_combination (Polynomial.C (ι c₀) * Polynomial.C (ι c₀)) * hp'K
    · apply hφ_inj; rw [map_mul, map_mul, map_mul, hφC, hφD, hφQ']
      linear_combination (Polynomial.C (ι c₀) * Polynomial.C (ι c₀)) * hq'K
  obtain ⟨hP'C, hQ'C, hQ'_ne⟩ :=
    coprime_shift_const (P := P) (Q := Q) hc₀_ne hp'K hq'K hdK_ne hq'K_ne habK hφP' hφQ' hφA hφB hPQ
  have hc₀P2 : c₀P * c₀P = Polynomial.C (polyToFin1 (c₀ ^ 2)) := by
    dsimp only [c₀P]; rw [← Polynomial.C_mul, ← map_mul, sq]
  have hP_eq : MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2)) * P =
      e.symm D * MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (P'.coeff 0) := by
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply, rename_succ_finSuccEquiv, rename_succ_finSuccEquiv, ← hc₀P2]
    exact hrel_c.1.trans (by conv_lhs => rw [hP'C])
  have hQ_eq : MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2)) * Q =
      e.symm D * MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (Q'.coeff 0) := by
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply, rename_succ_finSuccEquiv, rename_succ_finSuccEquiv, ← hc₀P2]
    exact hrel_c.2.trans (by conv_lhs => rw [hQ'C])
  have hc₀_poly_ne : polyToFin1 (c₀ ^ 2) ≠ 0 := polyToFin1_pow_ne_zero hc₀_ne
  have hdF_ne : toFunc (e.symm D) ≠ 0 := fun h0 =>
    mul_ne_zero (Polynomial.C_ne_zero.mpr hιc₀_ne) hdK_ne
      (by rw [← hφD, show D = e (e.symm D) from (e.apply_symm_apply D).symm,
          toFunc_injective (h0.trans toFunc_zero.symm), map_zero, map_zero])
  have hc₀F_ne : toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2))) ≠ 0 := fun h0 =>
    hc₀_poly_ne (by have h1 := congr_arg e (toFunc_injective (h0.trans toFunc_zero.symm)); rwa [rename_succ_finSuccEquiv, map_zero, Polynomial.C_eq_zero] at h1)
  refine ⟨c₀, P', Q', hc₀_ne, hQ'_ne, hQ'C, e.symm D, hdF_ne,
    by rw [← toFunc_mul, ← toFunc_mul, hP_eq], by rw [← toFunc_mul, ← toFunc_mul, hQ_eq]⟩
lemma pderiv0_zero_of_add_inv_all {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : PlaneFunc k)
    (h0 : ∀ t : k, ratPullback (group2Trans .Ga2 ![t, 0])
      (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := ![t, 0]) trivial)) g = g) :
    pderivFunc 0 g = 0 := by
  obtain ⟨P, Q, hQ, hg_eq, _⟩ := exists_relPrime_frac g
  have htr : ∀ (t : k) (R : PlanePoly k), group2ShiftPoly .Ga2 ![t, 0] R =
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) R := fun t R => by
    unfold group2ShiftPoly
    have hf : group2TransPoly .Ga2 ![t, 0] = fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i := by
      ext i; fin_cases i <;> simp [group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]
    rw [hf]
  have hPQ : ∀ t : k,
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) P * Q =
      P * MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q := fun t => by
    have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := ![t, 0]) trivial)
    have h1 := h0 t
    rw [hg_eq, map_div₀, group2Trans_eval_poly .Ga2 ![t, 0] hdom P,
        group2Trans_eval_poly .Ga2 ![t, 0] hdom Q, htr t P, htr t Q,
        div_eq_div_iff (toFunc_ne_zero_iff.mpr (aeval_shiftX0_ne_zero hQ t)) (toFunc_ne_zero_iff.mpr hQ)] at h1
    apply toFunc_injective; rw [toFunc_mul, toFunc_mul]; exact h1
  by_cases hP0 : P = 0
  · rw [hg_eq, hP0, toFunc_zero, zero_div, pderivFunc_zero]
  obtain ⟨c₀, P', Q', hc₀_ne, hQ'_ne, hQ'C, D, hdF_ne, hP_eq, hQ_eq⟩ :=
    poly_relPrime_of_add_shift hQ hPQ
  have hc₀F_ne : toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2))) ≠ 0 := fun h0 =>
    polyToFin1_pow_ne_zero hc₀_ne (by
      have h1 := congr_arg (MvPolynomial.finSuccEquiv k 1) (toFunc_injective (h0.trans toFunc_zero.symm))
      rwa [rename_succ_finSuccEquiv, map_zero, Polynomial.C_eq_zero] at h1)
  have hRq_ne : toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (Q'.coeff 0)) ≠ 0 := fun h0 => by
    apply hQ'_ne
    have hq0 : MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (Q'.coeff 0) = 0 :=
      toFunc_injective (h0.trans toFunc_zero.symm)
    have hq1 : Polynomial.C (Q'.coeff 0) = 0 := by rw [← rename_succ_finSuccEquiv, hq0, map_zero]
    exact hQ'C.trans hq1
  have hg_simp : g = toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (P'.coeff 0)) /
      toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (Q'.coeff 0)) := by
    have h1 : toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2))) * g =
        toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (polyToFin1 (c₀ ^ 2))) *
          (toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (P'.coeff 0)) /
            toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (Q'.coeff 0))) := by
      rw [hg_eq, ← mul_div_assoc, hP_eq, ← mul_div_assoc, div_eq_div_iff (toFunc_ne_zero_iff.mpr hQ) hRq_ne]
      linear_combination - toFunc (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (P'.coeff 0)) * hQ_eq
    exact mul_left_cancel₀ hc₀F_ne h1
  have hS_inv : ∀ (t : k) (x : MvPolynomial (Fin 1) k),
      MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i)
        (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) x) =
      MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) x := fun t x => by
    apply (MvPolynomial.finSuccEquiv k 1).injective
    rw [← comp_finSuccEquiv_shift t, rename_succ_finSuccEquiv, Polynomial.C_comp]
  have hdS0 : MvPolynomial.pderiv 0 (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (P'.coeff 0)) = 0 :=
    pderiv0_zero_of_poly_add_inv (hS_inv · (P'.coeff 0))
  have hdQ0 : MvPolynomial.pderiv 0 (MvPolynomial.rename (Fin.succ : Fin 1 → Fin 2) (Q'.coeff 0)) = 0 :=
    pderiv0_zero_of_poly_add_inv (hS_inv · (Q'.coeff 0))
  rw [hg_simp, pderivFunc_div 0 _ _ hRq_ne, pderivFunc_toFunc, pderivFunc_toFunc, hdS0, hdQ0]
  simp [toFunc_zero]

end DML.PlaneModelsCover.FiniteGroupAction
