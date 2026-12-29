import FiniteGroupActionUnivar

/-!
# Univariate additive-multiplicative rigidity (§16.3)

Proves `univar_add_mul_eq_const_of_add`: a univariate rational function `w(X₁)` (`pderivFunc 0 w = 0`)
satisfying `w(x + t) = w(x) * w(t)` for all `x` (off poles) and all `t ∈ S` (`S` infinite, `q(t) ≠ 0`)
over an algebraically closed field of characteristic zero is constant.
-/

noncomputable section

namespace DML.PlaneModelsCover.FiniteGroupAction

private lemma eval_aeval_X_add_C {k : Type*} [CommSemiring k] (t x : k) (r : Polynomial k) :
    (Polynomial.aeval (Polynomial.X + Polynomial.C t) r).eval x = r.eval (x + t) := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.algebraMap_eq]

private lemma comp_X_add_C_ne_zero {k : Type*} [Field k] [CharZero k]
    {q : Polynomial k} (hq : q ≠ 0) (t : k) : q.comp (Polynomial.X + Polynomial.C t) ≠ 0 := by
  intro hzero
  have ht_ne : t ≠ 0 := fun ht_eq => hq (by
    have h1 : q = q.comp (Polynomial.X + Polynomial.C 0) := by simp
    rw [h1, ← ht_eq]; exact hzero)
  obtain ⟨r, hr⟩ : ∃ r : k, q.eval r = 0 := by
    by_contra hno; push Not at hno
    refine hq (Polynomial.funext fun y => ?_)
    rw [Polynomial.eval_zero]
    by_cases hy : y = 0
    · subst hy
      have h2 := congr_arg (Polynomial.eval (-t)) hzero
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          neg_add_cancel, Polynomial.eval_zero] at h2
      exact h2
    · obtain ⟨z, hz⟩ : ∃ z : k, z + t = y := ⟨y - t, by ring⟩
      have h2 := congr_arg (Polynomial.eval z) hzero
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_zero, hz] at h2
      exact h2
  have hshift_zero : ∀ n : ℕ, q.eval (r + (n : k) * t) = 0 := fun n => by
    induction n with
    | zero => simp [hr]
    | succ m ih =>
      have hev := congr_arg (Polynomial.eval (r + (m : k) * t)) hzero
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_zero] at hev
      rw [show r + ((m + 1 : ℕ) : k) * t = r + (m : k) * t + t by push_cast; ring]
      exact hev
  have hinj : Function.Injective (fun n : ℕ => r + (n : k) * t) := fun a b hab => by
    have h1 : ((a : k) - (b : k)) * t = 0 := by linear_combination hab
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right ht_ne))
  exact (Set.infinite_range_of_injective hinj |>.mono (by rintro _ ⟨n, rfl⟩; exact hshift_zero n))
    (finite_eval_zero hq)

/-- Logarithmic derivative relation for an exponential univariate rational function
`w(x + t) = w(x) * (p(t) / q(t))`: with `A = p' q - p q'` and `B = A' q - 2 A q'`, we have
`B(X + t) * (A * q) = (A(X + t) * q(X + t)) * B` for all `t ∈ S`. -/
private lemma univar_add_mul_log_deriv_rel {k : Type*} [Field k] [CharZero k]
    (p q : Polynomial k) (hq : q ≠ 0)
    (S : Set k) (hSq : ∀ t ∈ S, q.eval t ≠ 0)
    (hadd : ∀ (x : k) (t : k), t ∈ S → q.eval x ≠ 0 → q.eval (x + t) ≠ 0 →
      (p.eval (x + t) : k) * (q.eval x) * (q.eval t) =
        (p.eval x) * (p.eval t) * (q.eval (x + t)))
    (t : k) (ht : t ∈ S) :
    let A : Polynomial k := p.derivative * q - p * q.derivative
    let B : Polynomial k := A.derivative * q - 2 * A * q.derivative
    (B.comp (Polynomial.X + Polynomial.C t)) * (A * q) =
      ((A.comp (Polynomial.X + Polynomial.C t)) * q.comp (Polynomial.X + Polynomial.C t)) * B := by
  intro A B
  classical
  have hpoly_t : ∀ t ∈ S,
      Polynomial.aeval (Polynomial.X + Polynomial.C t) p * q * Polynomial.C (q.eval t) =
      p * Polynomial.C (p.eval t) * Polynomial.aeval (Polynomial.X + Polynomial.C t) q := by
    intro t ht
    let L := Polynomial.aeval (Polynomial.X + Polynomial.C t) p * q * Polynomial.C (q.eval t)
    let R := p * Polynomial.C (p.eval t) * Polynomial.aeval (Polynomial.X + Polynomial.C t) q
    have hD0 : L - R = 0 := by
      by_contra hne
      have hfin_qt : Set.Finite {x : k | q.eval (x + t) = 0} :=
        Set.Finite.subset (q.roots.toFinset.finite_toSet.image (fun y => y - t)) fun x hx =>
          ⟨x + t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx), by ring⟩
      obtain ⟨x, _, h⟩ :=
        (Set.infinite_univ.sdiff (((finite_eval_zero hne).union (finite_eval_zero hq)).union hfin_qt)).nonempty
      simp only [Set.mem_union, not_or] at h
      apply h.1.1
      simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, sub_eq_zero, L, R, Polynomial.eval_mul,
        Polynomial.eval_C, eval_aeval_X_add_C]
      exact hadd x t ht h.1.2 h.2
    exact sub_eq_zero.mp hD0
  have hderiv_aeval_add : ∀ (t : k) (r : Polynomial k),
      (Polynomial.aeval (Polynomial.X + Polynomial.C t) r).derivative =
      Polynomial.aeval (Polynomial.X + Polynomial.C t) r.derivative := fun t r => by
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
        Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.algebraMap_eq]
  have haev_comp : ∀ r : Polynomial k,
      Polynomial.aeval (Polynomial.X + Polynomial.C t) r = r.comp (Polynomial.X + Polynomial.C t) := fun r => by
    induction r using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, Polynomial.add_comp, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.C_comp, Polynomial.X_comp, map_mul, map_pow]
      simp [Polynomial.aeval_C, Polynomial.aeval_X]
  have hA_eq_t :
      (A.comp (Polynomial.X + Polynomial.C t)) * q ^ 2 * Polynomial.C (q.eval t) =
      A * (q.comp (Polynomial.X + Polynomial.C t)) ^ 2 * Polynomial.C (p.eval t) := by
    set U := Polynomial.aeval (Polynomial.X + Polynomial.C t) p
    set V := Polynomial.aeval (Polynomial.X + Polynomial.C t) q
    have hA_comp : A.comp (Polynomial.X + Polynomial.C t) = U.derivative * V - U * V.derivative := by
      dsimp only [A, U, V]
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
          ← haev_comp p.derivative, ← haev_comp q.derivative, ← haev_comp p, ← haev_comp q,
          ← hderiv_aeval_add t p, ← hderiv_aeval_add t q]
    have hd_raw := congr_arg Polynomial.derivative (hpoly_t t ht)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero] at hd_raw
    change (U.derivative * q + U * q.derivative) * Polynomial.C (q.eval t) =
      p.derivative * Polynomial.C (p.eval t) * V +
      p * Polynomial.C (p.eval t) * V.derivative at hd_raw
    rw [hA_comp]
    have hUV : U * (q * Polynomial.C (q.eval t)) = p * Polynomial.C (p.eval t) * V := by
      rw [← mul_assoc]; exact hpoly_t t ht
    dsimp only [A]
    change (U.derivative * V - U * V.derivative) * q ^ 2 * Polynomial.C (q.eval t) =
      (p.derivative * q - p * q.derivative) * V ^ 2 * Polynomial.C (p.eval t)
    linear_combination V * q * hd_raw - q.derivative * V * hUV - V.derivative * q * hUV
  have hderiv_comp : ∀ r : Polynomial k,
      (r.comp (Polynomial.X + Polynomial.C t)).derivative =
      r.derivative.comp (Polynomial.X + Polynomial.C t) := fun r => by
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul]
  have hAd := congr_arg Polynomial.derivative hA_eq_t
  simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
    mul_zero, add_zero, hderiv_comp, Nat.reduceSub, pow_one] at hAd
  have h2C : (2 : Polynomial k) = Polynomial.C (2 : k) := (map_ofNat Polynomial.C 2).symm
  have hB_eq_t : (B.comp (Polynomial.X + Polynomial.C t)) * q ^ 3 * Polynomial.C (q.eval t) =
      B * (q.comp (Polynomial.X + Polynomial.C t)) ^ 3 * Polynomial.C (p.eval t) := by
    change ((A.derivative * q - 2 * A * q.derivative).comp (Polynomial.X + Polynomial.C t)) *
        q ^ 3 * Polynomial.C (q.eval t) =
      (A.derivative * q - 2 * A * q.derivative) *
        (q.comp (Polynomial.X + Polynomial.C t)) ^ 3 * Polynomial.C (p.eval t)
    rw [h2C, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
        Polynomial.mul_comp, Polynomial.C_comp]
    linear_combination
      q * (q.comp (Polynomial.X + Polynomial.C t)) * hAd -
      Polynomial.C (2 : k) * q.derivative * (q.comp (Polynomial.X + Polynomial.C t)) * hA_eq_t -
      Polynomial.C (2 : k) * q * (q.derivative.comp (Polynomial.X + Polynomial.C t)) * hA_eq_t
  have hne : q ^ 3 * (q.comp (Polynomial.X + Polynomial.C t)) * Polynomial.C (q.eval t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hq) (comp_X_add_C_ne_zero hq t))
      (Polynomial.C_ne_zero.mpr (hSq t ht))
  refine mul_right_cancel₀ hne ?_
  linear_combination (A * q * q.comp (Polynomial.X + Polynomial.C t)) * hB_eq_t -
    (B * q * (q.comp (Polynomial.X + Polynomial.C t)) ^ 2) * hA_eq_t

/-- If `A, q ∈ k[X]` (`A ≠ 0`, `q ≠ 0`, char 0) satisfy `B(X + t) * (A * q) = A(X + t) * q(X + t) * B`
for infinitely many `t ∈ S` where `B = A' q - 2 A q'`, then `B = 0`. -/
private lemma univar_log_deriv_zero_of_add_inv {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (A q : Polynomial k) (hAne : A ≠ 0) (hq : q ≠ 0)
    (S : Set k) (hS : Set.Infinite S)
    (hB_rel : ∀ t ∈ S,
      let B : Polynomial k := A.derivative * q - 2 * A * q.derivative
      (B.comp (Polynomial.X + Polynomial.C t)) * (A * q) =
        ((A.comp (Polynomial.X + Polynomial.C t)) * q.comp (Polynomial.X + Polynomial.C t)) * B) :
    A.derivative * q - 2 * A * q.derivative = 0 := by
  classical
  by_contra hBne
  set B : Polynomial k := A.derivative * q - 2 * A * q.derivative
  let sw : PlanePoly k ≃ₐ[k] PlanePoly k := MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)
  have hsw_sw : ∀ R : PlanePoly k, sw (sw R) = R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C a => simp [sw, MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, ha]
      congr 1; fin_cases j <;> simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  have hsw_pb : ∀ R : PlanePoly k, toFunc (sw R) =
      aevalRat (toFunc (MvPolynomial.X 1), toFunc (MvPolynomial.X 0)) R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C a => simp [sw, toFunc_C]
    | add a b ha hb => rw [map_add, map_add, toFunc_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, toFunc_mul, ha]; congr 1
      fin_cases j <;> simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  let ψ : PlaneRatMap k := (toFunc (MvPolynomial.X 1), toFunc (MvPolynomial.X 0))
  have hψ_dom : jacobian ψ ≠ 0 := by
    unfold jacobian
    rw [pderivFunc_X, pderivFunc_X, pderivFunc_X, pderivFunc_X]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_zero, zero_sub,
      show (1 : Fin 2) ≠ 0 by decide, mul_one]
    intro h0
    have h1 : (-1 : PlaneFunc k) ≠ 0 := by
      rw [show (-1 : PlaneFunc k) = toFunc (MvPolynomial.C (-1 : k)) by rw [toFunc_C, map_neg, map_one]]
      exact toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
    exact h1 h0
  have hsw_pderiv0 : ∀ r : Polynomial k,
      MvPolynomial.pderiv 0 (sw (univarToPlane r)) = sw (univarToPlane r.derivative) := fun r => by
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      simp only [map_mul, map_pow, univarToPlane_C, univarToPlane_X]
      have hswX : sw (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by
        simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      rw [hswX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow,
          MvPolynomial.pderiv_X]
      simp [sw, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply]
      ring
  have hsw_pderiv1 : ∀ r : Polynomial k, MvPolynomial.pderiv 1 (sw (univarToPlane r)) = 0 := fun r => by
    induction r using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, univarToPlane_C, univarToPlane_X]
      have hpow : MvPolynomial.pderiv 1 (sw (MvPolynomial.X (1 : Fin 2)) ^ n : PlanePoly k) = 0 := by
        have hswX : sw (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by
          simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        rw [hswX, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
        simp [show (0 : Fin 2) ≠ 1 by decide]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpow, mul_zero, zero_add]
      have hC : MvPolynomial.pderiv 1 (sw (MvPolynomial.C c : PlanePoly k)) = 0 := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]
      rw [hC, mul_zero]
  have hu_sw_inv : ∀ t ∈ S,
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw (univarToPlane B))) /
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw (univarToPlane (A * q)))) =
      toFunc (sw (univarToPlane B)) / toFunc (sw (univarToPlane (A * q))) := by
    intro t ht
    have hsw_aeval : ∀ r : Polynomial k,
        toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw (univarToPlane r))) =
        toFunc (sw (univarToPlane (r.comp (Polynomial.X + Polynomial.C t)))) := fun r => by
      have haev_eq : MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw (univarToPlane r)) =
          sw (univarToPlane (r.comp (Polynomial.X + Polynomial.C t))) := by
        induction r using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [Polynomial.add_comp, map_add, map_add, map_add, map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
              Polynomial.C_comp, Polynomial.X_comp]
          simp only [map_mul, map_pow, univarToPlane_C, univarToPlane_X]
          simp [sw, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply,
            MvPolynomial.rename_X, univarToPlane_X, univarToPlane_C]
      exact congr_arg toFunc haev_eq
    have hraw :
        toFunc (univarToPlane (B.comp (Polynomial.X + Polynomial.C t))) /
          toFunc (univarToPlane (A.comp (Polynomial.X + Polynomial.C t)) *
            univarToPlane (q.comp (Polynomial.X + Polynomial.C t))) =
        toFunc (univarToPlane B) / toFunc (univarToPlane (A * q)) := by
      simp only [map_mul, toFunc_mul]
      have h1 := congr_arg (fun r : Polynomial k => toFunc (univarToPlane r)) (hB_rel t ht)
      simp only [map_mul, toFunc_mul] at h1
      have hAt_ne : toFunc (univarToPlane (A.comp (Polynomial.X + Polynomial.C t))) ≠ 0 :=
        fun h0 => comp_X_add_C_ne_zero hAne t ((toFunc_univarToPlane_eq_zero_iff _).mp h0)
      have hqt_ne : toFunc (univarToPlane (q.comp (Polynomial.X + Polynomial.C t))) ≠ 0 :=
        fun h0 => comp_X_add_C_ne_zero hq t ((toFunc_univarToPlane_eq_zero_iff _).mp h0)
      have hA_ne : toFunc (univarToPlane A) ≠ 0 :=
        fun h0 => hAne ((toFunc_univarToPlane_eq_zero_iff _).mp h0)
      have hQ_ne : toFunc (univarToPlane q) ≠ 0 :=
        fun h0 => hq ((toFunc_univarToPlane_eq_zero_iff _).mp h0)
      rw [div_eq_div_iff (mul_ne_zero hAt_ne hqt_ne) (mul_ne_zero hA_ne hQ_ne)]
      linear_combination h1
    have hpb := congr_arg (ratPullback ψ hψ_dom) hraw
    rw [map_div₀, map_div₀,
        ratPullback_toFunc ψ hψ_dom, ratPullback_toFunc ψ hψ_dom,
        ratPullback_toFunc ψ hψ_dom, ratPullback_toFunc ψ hψ_dom] at hpb
    change aevalRat ψ _ / aevalRat ψ _ = aevalRat ψ _ / aevalRat ψ _ at hpb
    have hnum : aevalRat ψ (univarToPlane (B.comp (Polynomial.X + Polynomial.C t))) =
        toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw (univarToPlane B))) := by
      rw [hsw_aeval B, ← hsw_pb]
    have hden1 : aevalRat ψ (univarToPlane (A.comp (Polynomial.X + Polynomial.C t)) *
          univarToPlane (q.comp (Polynomial.X + Polynomial.C t))) =
        toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw (univarToPlane (A * q)))) := by
      rw [map_mul, ← hsw_pb, ← hsw_pb, ← hsw_aeval A, ← hsw_aeval q, ← toFunc_mul]
      congr 1
      conv_lhs =>
        rw [← map_mul (MvPolynomial.aeval _), ← map_mul sw, ← map_mul univarToPlane]
    rw [hnum, hden1, ← hsw_pb, ← hsw_pb] at hpb
    exact hpb
  have hAq_ne : univarToPlane (A * q) ≠ 0 :=
    fun h0 => mul_ne_zero hAne hq (by
      have := congr_arg univarOfPlane h0; rwa [roundtrip_univarToPlane, map_zero] at this)
  have hsw_Aq_ne : sw (univarToPlane (A * q)) ≠ 0 := fun h0 =>
    hAq_ne (sw.injective (by rw [h0, map_zero]))
  have hd0 := planeFunc_pderiv0_zero_of_add_inv hsw_Aq_ne
    (toFunc (sw (univarToPlane B)) / toFunc (sw (univarToPlane (A * q)))) rfl S hS hu_sw_inv
  have hd1 : pderivFunc 1 (toFunc (sw (univarToPlane B)) / toFunc (sw (univarToPlane (A * q)))) = 0 := by
    have hQ_ne' : toFunc (sw (univarToPlane (A * q))) ≠ 0 := toFunc_ne_zero_iff.mpr hsw_Aq_ne
    rw [pderivFunc_div 1 _ _ hQ_ne', pderivFunc_toFunc, pderivFunc_toFunc,
        hsw_pderiv1 B, hsw_pderiv1 (A * q), toFunc_zero]
    simp
  obtain ⟨c₁, hc₁⟩ := planeFunc_eq_C_of_pderiv_zero hd0 hd1
  have hB_eq : B = Polynomial.C c₁ * (A * q) := by
    have h1 : sw (univarToPlane B) = MvPolynomial.C c₁ * sw (univarToPlane (A * q)) := by
      apply toFunc_injective
      rw [toFunc_mul]
      exact (div_eq_iff (toFunc_ne_zero_iff.mpr hsw_Aq_ne)).mp hc₁
    have h2 : univarToPlane B = MvPolynomial.C c₁ * univarToPlane (A * q) := by
      have := congr_arg sw h1
      rwa [hsw_sw, map_mul, hsw_sw, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        MvPolynomial.algebraMap_eq] at this
    have h3 := congr_arg univarOfPlane h2
    rwa [roundtrip_univarToPlane, map_mul, univarOfPlane_C, roundtrip_univarToPlane] at h3
  have hcoeff : B.coeff (A.natDegree + q.natDegree) = 0 := by
    have hlt1 : (A.derivative * q).natDegree < A.natDegree + q.natDegree := by
      by_cases hAd0 : A.derivative = 0
      · rw [hAd0, zero_mul, Polynomial.natDegree_zero]
        have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero fun h0 => by
          obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
          have hq'd0 : q.derivative = 0 := by rw [← hc, Polynomial.derivative_C]
          exact hBne (by simp [B, hAd0, hq'd0])
        omega
      · have h1 := Polynomial.natDegree_mul hAd0 hq
        have hAne0 : A.natDegree ≠ 0 := fun h0 => by
          obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
          have hAd0' : A.derivative = 0 := by rw [← hc, Polynomial.derivative_C]
          exact hAd0 hAd0'
        have h2 : A.derivative.natDegree < A.natDegree :=
          Polynomial.natDegree_derivative_lt hAne0
        omega
    have hlt2 : (2 * A * q.derivative).natDegree < A.natDegree + q.natDegree := by
      by_cases hqd0 : q.derivative = 0
      · rw [hqd0, mul_zero, Polynomial.natDegree_zero]
        have hApos : 0 < A.natDegree := Nat.pos_of_ne_zero fun h0 => by
          obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
          have hAd0' : A.derivative = 0 := by rw [← hc, Polynomial.derivative_C]
          exact hBne (by simp [B, hAd0', hqd0])
        omega
      · have h2A : (2 : Polynomial k) * A ≠ 0 := mul_ne_zero (by norm_num) hAne
        have h1 := Polynomial.natDegree_mul h2A hqd0
        have h2 : ((2 : Polynomial k) * A).natDegree = A.natDegree := by
          rw [show (2 : Polynomial k) = Polynomial.C (2 : k) from (map_ofNat Polynomial.C 2).symm,
              Polynomial.natDegree_C_mul (two_ne_zero)]
        have hqne0 : q.natDegree ≠ 0 := fun h0 => by
          obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
          have hqd0' : q.derivative = 0 := by rw [← hc, Polynomial.derivative_C]
          exact hqd0 hqd0'
        have h3 : q.derivative.natDegree < q.natDegree :=
          Polynomial.natDegree_derivative_lt hqne0
        omega
    dsimp only [B]
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hlt1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, sub_self]
  have hc₁0 : c₁ = 0 := by
    have hval : (Polynomial.C c₁ * (A * q)).coeff (A.natDegree + q.natDegree) = 0 := by
      rw [← hB_eq, hcoeff]
    rw [Polynomial.coeff_C_mul, ← Polynomial.natDegree_mul hAne hq,
        ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul] at hval
    have hA_lc : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAne
    have hq_lc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    exact (mul_eq_zero.mp hval).resolve_right (mul_ne_zero hA_lc hq_lc)
  rw [hc₁0, map_zero, zero_mul] at hB_eq
  exact hBne hB_eq

/-- A univariate rational function `w(X₁)` (`pderivFunc 0 w = 0`) satisfying
`w(x + t) = w(x) * w(t)` for all `x` (off poles) and all `t ∈ S` (`S` infinite, `q(t) ≠ 0`)
over an algebraically closed field of characteristic zero is constant. -/
theorem univar_add_mul_eq_const_of_add {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (w : PlaneFunc k) (hw0 : pderivFunc 0 w = 0)
    (p q : Polynomial k) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hw_eq : w = toFunc (univarToPlane p) / toFunc (univarToPlane q))
    (S : Set k) (hS : Set.Infinite S) (hSq : ∀ t ∈ S, q.eval t ≠ 0)
    (hadd : ∀ (x : k) (t : k), t ∈ S → q.eval x ≠ 0 → q.eval (x + t) ≠ 0 →
      (p.eval (x + t) : k) * (q.eval x) * (q.eval t) =
        (p.eval x) * (p.eval t) * (q.eval (x + t))) :
    ∃ c : k, w = toFunc (MvPolynomial.C c) := by
  classical
  have hQ_ne : toFunc (univarToPlane q) ≠ 0 := fun h0 => hq ((toFunc_univarToPlane_eq_zero_iff q).mp h0)
  by_cases hp_zero : p = 0
  · exact ⟨0, by rw [hw_eq, hp_zero]; simp [toFunc_zero]⟩
  have hSp : ∀ t ∈ S, p.eval t ≠ 0 := by
    intro t ht hp0
    have hfin_qt : Set.Finite {x : k | q.eval (x + t) = 0} :=
      Set.Finite.subset (q.roots.toFinset.finite_toSet.image (fun y => y - t)) fun x hx =>
        ⟨x + t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx), by ring⟩
    have hfin_pt : Set.Finite {x : k | p.eval (x + t) = 0} :=
      Set.Finite.subset (p.roots.toFinset.finite_toSet.image (fun y => y - t)) fun x hx =>
        ⟨x + t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_zero).mpr hx), by ring⟩
    obtain ⟨x, _, h⟩ :=
      (Set.infinite_univ.sdiff (((finite_eval_zero hq).union hfin_qt).union ((finite_eval_zero hp_zero).union hfin_pt))).nonempty
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
    have hEq := hadd x t ht h.1.1 h.1.2
    rw [hp0, mul_zero, zero_mul] at hEq
    exact h.2.2 (mul_left_cancel₀ (mul_ne_zero h.1.1 (hSq t ht)) (by linear_combination hEq))
  let A : Polynomial k := p.derivative * q - p * q.derivative
  have hA0 : A = 0 := by
    by_contra hAne
    let B : Polynomial k := A.derivative * q - 2 * A * q.derivative
    have hB_rel : ∀ t ∈ S,
        (B.comp (Polynomial.X + Polynomial.C t)) * (A * q) =
        ((A.comp (Polynomial.X + Polynomial.C t)) * q.comp (Polynomial.X + Polynomial.C t)) * B :=
      fun t ht => univar_add_mul_log_deriv_rel p q hq S hSq hadd t ht
    have hB0 : B = 0 := univar_log_deriv_zero_of_add_inv A q hAne hq S hS hB_rel
    let v : PlaneFunc k := toFunc (univarToPlane A) / (toFunc (univarToPlane q)) ^ 2
    let sw : PlanePoly k ≃ₐ[k] PlanePoly k := MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)
    have hsw_sw : ∀ R : PlanePoly k, sw (sw R) = R := fun R => by
      induction R using MvPolynomial.induction_on with
      | C a => simp [sw, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, map_mul, ha]
        congr 1; fin_cases j <;> simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hsw_pderiv0 : ∀ r : Polynomial k,
        MvPolynomial.pderiv 0 (sw (univarToPlane r)) = sw (univarToPlane r.derivative) := fun r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
        simp only [map_mul, map_pow, univarToPlane_C, univarToPlane_X]
        have hswX : sw (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by
          simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        rw [hswX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow,
            MvPolynomial.pderiv_X]
        simp [sw, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply]
        ring
    have hsw_pderiv1 : ∀ r : Polynomial k, MvPolynomial.pderiv 1 (sw (univarToPlane r)) = 0 := fun r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, univarToPlane_C, univarToPlane_X]
        have hpow : MvPolynomial.pderiv 1 (sw (MvPolynomial.X (1 : Fin 2)) ^ n : PlanePoly k) = 0 := by
          have hswX : sw (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by
            simp [sw, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
          rw [hswX, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
          simp [show (0 : Fin 2) ≠ 1 by decide]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpow, mul_zero, zero_add]
        have hC : MvPolynomial.pderiv 1 (sw (MvPolynomial.C c : PlanePoly k)) = 0 := by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]
        rw [hC, mul_zero]
    have hq2_ne : sw (univarToPlane (q ^ 2)) ≠ 0 := fun h0 => pow_ne_zero 2 hq (by
      have h1 : univarToPlane (q ^ 2) = 0 := sw.injective (by rw [h0, map_zero])
      have h2 := congr_arg univarOfPlane h1
      rw [roundtrip_univarToPlane, map_zero] at h2
      exact h2)
    have hd0 : pderivFunc 0 (toFunc (sw (univarToPlane A)) / toFunc (sw (univarToPlane (q ^ 2)))) = 0 := by
      have hB0_sw : MvPolynomial.pderiv 0 (sw (univarToPlane A)) * sw (univarToPlane (q ^ 2)) -
          sw (univarToPlane A) * MvPolynomial.pderiv 0 (sw (univarToPlane (q ^ 2))) = 0 := by
        rw [hsw_pderiv0 A, hsw_pderiv0 (q ^ 2),
            ← map_mul sw, ← map_mul univarToPlane,
            ← map_mul sw, ← map_mul univarToPlane,
            ← map_sub sw, ← map_sub univarToPlane]
        have hqB : A.derivative * q ^ 2 - A * (q ^ 2).derivative = q * B := by
          change A.derivative * q ^ 2 - A * (q ^ 2).derivative = q * (A.derivative * q - 2 * A * q.derivative)
          rw [Polynomial.derivative_pow]; simp [map_ofNat]; ring
        rw [hqB, hB0, mul_zero, map_zero, map_zero]
      rw [pderivFunc_div 0 _ _ (toFunc_ne_zero_iff.mpr hq2_ne), pderivFunc_toFunc, pderivFunc_toFunc,
          ← toFunc_mul, ← toFunc_mul, ← toFunc_sub, hB0_sw, toFunc_zero, zero_div]
    have hd1 : pderivFunc 1 (toFunc (sw (univarToPlane A)) / toFunc (sw (univarToPlane (q ^ 2)))) = 0 := by
      rw [pderivFunc_div 1 _ _ (toFunc_ne_zero_iff.mpr hq2_ne), pderivFunc_toFunc, pderivFunc_toFunc,
          hsw_pderiv1 A, hsw_pderiv1 (q ^ 2), toFunc_zero]; simp
    obtain ⟨c₂, hc₂0⟩ := planeFunc_eq_C_of_pderiv_zero hd0 hd1
    have hA_eq : A = Polynomial.C c₂ * q ^ 2 := by
      have h1 : sw (univarToPlane A) = MvPolynomial.C c₂ * sw (univarToPlane (q ^ 2)) := by
        apply toFunc_injective; rw [toFunc_mul, toFunc_C]
        exact (div_eq_iff (toFunc_ne_zero_iff.mpr hq2_ne)).mp hc₂0
      have h2 : univarToPlane A = MvPolynomial.C c₂ * univarToPlane (q ^ 2) := by
        have h3 := congr_arg sw h1
        rwa [hsw_sw, map_mul, hsw_sw, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          MvPolynomial.algebraMap_eq] at h3
      have h4 := congr_arg univarOfPlane h2
      rwa [roundtrip_univarToPlane, map_mul, univarOfPlane_C, roundtrip_univarToPlane] at h4
    have hc₂_ne : c₂ ≠ 0 := fun h => hAne (by rw [hA_eq, h, map_zero, zero_mul])
    have hc₂ : v = toFunc (MvPolynomial.C c₂) := by
      dsimp only [v]
      rw [hA_eq]
      simp only [map_mul, map_pow, univarToPlane_C, toFunc_mul, toFunc_pow]
      exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hQ_ne)
    have hc₂_ne : c₂ ≠ 0 := fun h0 => hAne (by
      have h1 : toFunc (univarToPlane A) / toFunc (univarToPlane q) ^ 2 = 0 := by
        dsimp only [v] at hc₂; rw [hc₂, h0, map_zero, toFunc_zero]
      have hA0' : toFunc (univarToPlane A) = 0 :=
        (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 hQ_ne)
      have hA0'' := congr_arg univarOfPlane (toFunc_injective (hA0'.trans toFunc_zero.symm))
      rw [roundtrip_univarToPlane, map_zero] at hA0''
      exact hA0'')
    have hv_shift : ∀ t ∈ S,
        toFunc (MvPolynomial.C c₂) =
        toFunc (MvPolynomial.C c₂) * algebraMap k (PlaneFunc k) (p.eval t / q.eval t) := by
      intro t ht
      have hsh : toFunc (univarToPlane (A.comp (Polynomial.X + Polynomial.C t))) /
          (toFunc (univarToPlane (q.comp (Polynomial.X + Polynomial.C t)))) ^ 2 =
          v * algebraMap k (PlaneFunc k) (p.eval t / q.eval t) := by
        have hrel : (A.comp (Polynomial.X + Polynomial.C t)) * q ^ 2 * Polynomial.C (q.eval t) =
            A * (q.comp (Polynomial.X + Polynomial.C t)) ^ 2 * Polynomial.C (p.eval t) := by
          have hpoly_t : ∀ t ∈ S,
              Polynomial.aeval (Polynomial.X + Polynomial.C t) p * q * Polynomial.C (q.eval t) =
              p * Polynomial.C (p.eval t) * Polynomial.aeval (Polynomial.X + Polynomial.C t) q := by
            intro t' ht'
            let L := Polynomial.aeval (Polynomial.X + Polynomial.C t') p * q * Polynomial.C (q.eval t')
            let R := p * Polynomial.C (p.eval t') * Polynomial.aeval (Polynomial.X + Polynomial.C t') q
            have hD0 : L - R = 0 := by
              by_contra hne
              have hfin_qt : Set.Finite {x : k | q.eval (x + t') = 0} :=
                Set.Finite.subset (q.roots.toFinset.finite_toSet.image (fun y => y - t')) fun x hx =>
                  ⟨x + t', Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx), by ring⟩
              obtain ⟨x, _, h⟩ :=
                (Set.infinite_univ.sdiff (((finite_eval_zero hne).union (finite_eval_zero hq)).union hfin_qt)).nonempty
              simp only [Set.mem_union, not_or] at h
              apply h.1.1
              simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, sub_eq_zero, L, R, Polynomial.eval_mul,
                Polynomial.eval_C, eval_aeval_X_add_C]
              exact hadd x t' ht' h.1.2 h.2
            exact sub_eq_zero.mp hD0
          have hderiv_aeval_add : ∀ (t' : k) (r : Polynomial k),
              (Polynomial.aeval (Polynomial.X + Polynomial.C t') r).derivative =
              Polynomial.aeval (Polynomial.X + Polynomial.C t') r.derivative := fun t' r => by
            induction r using Polynomial.induction_on' with
            | add a b ha hb => simp only [map_add, ha, hb]
            | monomial n c =>
              simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.derivative_mul, Polynomial.derivative_C,
                zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
                Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.algebraMap_eq]
          have haev_comp : ∀ r : Polynomial k,
              Polynomial.aeval (Polynomial.X + Polynomial.C t) r = r.comp (Polynomial.X + Polynomial.C t) := fun r => by
            induction r using Polynomial.induction_on' with
            | add a b ha hb => rw [map_add, Polynomial.add_comp, ha, hb]
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
                  Polynomial.C_comp, Polynomial.X_comp, map_mul, map_pow]
              simp [Polynomial.aeval_C, Polynomial.aeval_X]
          set U := Polynomial.aeval (Polynomial.X + Polynomial.C t) p
          set V := Polynomial.aeval (Polynomial.X + Polynomial.C t) q
          have hA_comp : A.comp (Polynomial.X + Polynomial.C t) = U.derivative * V - U * V.derivative := by
            dsimp only [A, U, V]
            rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
                ← haev_comp p.derivative, ← haev_comp q.derivative, ← haev_comp p, ← haev_comp q,
                ← hderiv_aeval_add t p, ← hderiv_aeval_add t q]
          have hd_raw := congr_arg Polynomial.derivative (hpoly_t t ht)
          simp only [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero] at hd_raw
          change (U.derivative * q + U * q.derivative) * Polynomial.C (q.eval t) =
            p.derivative * Polynomial.C (p.eval t) * V +
            p * Polynomial.C (p.eval t) * V.derivative at hd_raw
          rw [hA_comp]
          have hUV : U * (q * Polynomial.C (q.eval t)) = p * Polynomial.C (p.eval t) * V := by
            rw [← mul_assoc]; exact hpoly_t t ht
          dsimp only [A]
          change (U.derivative * V - U * V.derivative) * q ^ 2 * Polynomial.C (q.eval t) =
            (p.derivative * q - p * q.derivative) * V ^ 2 * Polynomial.C (p.eval t)
          linear_combination V * q * hd_raw - q.derivative * V * hUV - V.derivative * q * hUV
        dsimp only [v]
        have h1 := congr_arg (fun r => toFunc (univarToPlane r)) hrel
        simp only [map_mul, map_pow, univarToPlane_C, toFunc_mul, toFunc_pow, toFunc_C] at h1
        have hqct : toFunc (univarToPlane (q.comp (Polynomial.X + Polynomial.C t))) ≠ 0 :=
          fun h0 => comp_X_add_C_ne_zero hq t ((toFunc_univarToPlane_eq_zero_iff _).mp h0)
        have hqt_F : algebraMap k (PlaneFunc k) (q.eval t) ≠ 0 := by
          rw [← toFunc_C]; exact toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr (hSq t ht))
        rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 hqct) (pow_ne_zero 2 hQ_ne), map_div₀]
        field_simp [hqt_F]
        linear_combination h1
      have hL : toFunc (univarToPlane (A.comp (Polynomial.X + Polynomial.C t))) /
          toFunc (univarToPlane (q.comp (Polynomial.X + Polynomial.C t))) ^ 2 =
          toFunc (MvPolynomial.C c₂) := by
        rw [hA_eq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
            map_mul, map_pow univarToPlane, univarToPlane_C, toFunc_mul, toFunc_pow,
            mul_div_cancel_right₀ _
              (pow_ne_zero 2 (fun h0 => comp_X_add_C_ne_zero hq t ((toFunc_univarToPlane_eq_zero_iff _).mp h0)))]
      rw [hL, hc₂] at hsh
      exact hsh
    have hpt_eq : p = q := by
      have hdiff0 : p - q = 0 := by
        by_contra hne
        have hvan : ∀ t ∈ S, (p - q).eval t = 0 := fun t ht => by
          rw [Polynomial.eval_sub, sub_eq_zero]
          have h1 := hv_shift t ht
          have h2 : toFunc (MvPolynomial.C c₂) = toFunc (MvPolynomial.C (c₂ * (p.eval t / q.eval t))) := by
            have h1' : toFunc (MvPolynomial.C c₂) * algebraMap k (PlaneFunc k) (p.eval t / q.eval t) =
                toFunc (MvPolynomial.C c₂ * MvPolynomial.C (p.eval t / q.eval t)) := by
              rw [toFunc_mul, toFunc_C, toFunc_C]
            exact h1.trans (h1'.trans (by rw [MvPolynomial.C_mul]))
          have h3 := congr_arg (MvPolynomial.eval ![0, 0]) (toFunc_injective h2)
          simp only [MvPolynomial.eval_C] at h3
          have h4 : c₂ * (p.eval t / q.eval t) = c₂ * 1 := by linear_combination -h3
          exact (div_eq_one_iff_eq (hSq t ht)).mp (mul_left_cancel₀ hc₂_ne h4)
        exact hS ((finite_eval_zero hne).subset hvan)
      exact sub_eq_zero.mp hdiff0
    have hq_unit : IsUnit q := hcop.isUnit_of_dvd' (by rw [hpt_eq]) (dvd_refl q)
    have hqd0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqd0
    have hA0' : A = 0 := by
      dsimp only [A]; rw [hpt_eq, hqC, Polynomial.derivative_C, mul_zero, zero_mul, sub_self]
    exact hAne hA0'
  have hd0 : pderivFunc 1 w = 0 := by
    rw [hw_eq, pderivFunc_div 1 _ _ hQ_ne, pderivFunc_univarToPlane p, pderivFunc_univarToPlane q]
    have hnum : toFunc (univarToPlane p.derivative) * toFunc (univarToPlane q) -
        toFunc (univarToPlane p) * toFunc (univarToPlane q.derivative) = 0 := by
      rw [← toFunc_mul, ← toFunc_mul, ← toFunc_sub]
      have hcomm : univarToPlane p.derivative * univarToPlane q -
          univarToPlane p * univarToPlane q.derivative = univarToPlane A := by
        dsimp only [A]; rw [map_sub, map_mul, map_mul]
      rw [hcomm, hA0, map_zero, toFunc_zero]
    rw [hnum, zero_div]
  exact planeFunc_eq_C_of_pderiv_zero hw0 hd0

end DML.PlaneModelsCover.FiniteGroupAction
