import FiniteGroupActionPderivAdd

/-!
# Open-orbit rigidity on `G_a²`, `G_m²`, and `G_a × G_m` (§16.3)

Proves:
- `open_orbit_rigidity_ga2`: equivariant dominant map on `G_a²` is a group-translate endomorphism.
- `open_orbit_rigidity_gm2`: equivariant dominant map on `G_m²` is a group-translate endomorphism.
- `open_orbit_rigidity_gagm`: equivariant dominant map on `G_a × G_m` is a group-translate endomorphism.
- `open_orbit_rigidity`: unified dispatch over `ty : Group2Type`.
- `open_orbit_rigidity_of_birat`: birationally conjugated form.
-/

noncomputable section

namespace DML.PlaneModelsCover.FiniteGroupAction

/-! ### Helpers: `IsGroupTranslateEndo` constructors and Zariski-dense extension -/

lemma isGroupTranslateEndo_of_comp {k : Type*} [Field k] [CharZero k]
    (E : Group2Endo k) (τ : PlaneRatMap k) (hτ : IsGroupTranslate (k := k) E.ty τ)
    {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    (heq : h = ratComp τ E.toRatMap E.jacobian_ne_zero) :
    IsGroupTranslateEndo h := by
  refine ⟨E, τ, planeId k, planeId k, hτ, jacobian_planeId_ne_zero k, jacobian_planeId_ne_zero k, hh,
    isBirationalInv_planeId k, ?_⟩
  calc ratComp (planeId k) h hh
      = h := ratComp_planeId_right h hh
    _ = ratComp τ E.toRatMap E.jacobian_ne_zero := heq
    _ = ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) (planeId k) (jacobian_planeId_ne_zero k) :=
        (ratComp_planeId_left (ratComp τ E.toRatMap E.jacobian_ne_zero)).symm

lemma isGroupTranslateEndo_of_endo {k : Type*} [Field k] [CharZero k]
    (E : Group2Endo k) {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    (heq : h = E.toRatMap) : IsGroupTranslateEndo h := by
  refine isGroupTranslateEndo_of_comp E (planeId k) (isGroupTranslate_id E.ty) hh ?_
  rw [heq]
  exact (ratComp_planeId_right E.toRatMap E.jacobian_ne_zero).symm

private lemma ratPullback_C_eq {k : Type*} [Field k] [CharZero k]
    (f : PlaneRatMap k) (hf : jacobian f ≠ 0) (c : k) :
    ratPullback f hf (toFunc (MvPolynomial.C c)) = toFunc (MvPolynomial.C c) := by
  rw [ratPullback_toFunc, aevalRat_C, ← toFunc_C]

private lemma ratPullback_algebraMap {k : Type*} [Field k] [CharZero k]
    (f : PlaneRatMap k) (hf : jacobian f ≠ 0) (c : k) :
    ratPullback f hf (algebraMap k (PlaneFunc k) c) = toFunc (MvPolynomial.C c) := by
  rw [← toFunc_C, ratPullback_C_eq]

private lemma extend_planePoly_eq_zero_of_dense_param {k : Type*} [Field k] [CharZero k]
    {H : Set (Fin 2 → k)}
    (H_x : (Fin 2 → k) → Set (Fin 2 → k))
    (hHx : ∀ t ∈ H, ∀ F : PlanePoly k, F ≠ 0 → ∃ x ∈ H_x t, MvPolynomial.eval x F ≠ 0)
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (A : PlanePoly (PlanePoly k)) (B_x : ℕ)
    (hdeg : ∀ t : Fin 2 → k, (MvPolynomial.map (MvPolynomial.eval t) A).totalDegree ≤ B_x)
    (hvan : ∀ t ∈ H, ∀ x ∈ H_x t, MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval t) A) = 0) :
    ∀ t : Fin 2 → k, MvPolynomial.map (MvPolynomial.eval t) A = 0 := by
  have hcoeff0 : ∀ m ∈ monoFin2 B_x, A.coeff m = 0 := fun m hm =>
    poly_eq_zero_of_zariski_dense hH fun t ht => by
      rw [← MvPolynomial.coeff_map, poly_eq_zero_of_zariski_dense (hHx t ht) (hvan t ht),
          AddMonoidAlgebra.coeff_zero]; rfl
  intro t
  rw [map_mvPoly_eq_zero_iff (MvPolynomial.eval t) A (hdeg t)]
  intro m hm; rw [hcoeff0 m hm, map_zero]

private lemma eval_group2ShiftPoly_Ga2 {k : Type*} [Field k] (R : PlanePoly k) (t y : Fin 2 → k) :
    MvPolynomial.eval y (group2ShiftPoly .Ga2 t R) = MvPolynomial.eval (y + t) R := by
  have hmul : group2Mul .Ga2 y t = y + t := by ext i; fin_cases i <;> simp [group2Mul]
  rw [eval_group2ShiftPoly, hmul]

private lemma eval_group2ShiftPoly_Gm2 {k : Type*} [Field k] (R : PlanePoly k) (t y : Fin 2 → k) :
    MvPolynomial.eval y (group2ShiftPoly .Gm2 t R) = MvPolynomial.eval (group2Mul .Gm2 y t) R :=
  eval_group2ShiftPoly .Gm2 t y R

private lemma eval_group2ShiftPoly_GaGm {k : Type*} [Field k] (R : PlanePoly k) (t y : Fin 2 → k) :
    MvPolynomial.eval y (group2ShiftPoly .GaGm t R) = MvPolynomial.eval (group2Mul .GaGm y t) R :=
  eval_group2ShiftPoly .GaGm t y R

private lemma exists_eval_ne_zero_of_ne_zero {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {Q : PlanePoly k} (hQ : Q ≠ 0) : ∃ x : Fin 2 → k, MvPolynomial.eval x Q ≠ 0 := by
  by_contra hno; push Not at hno; exact hQ (planePoly_eq_zero_of_eval_univ Q hno)

private lemma unit_mul_eq_of_frac_eq {k : Type*} [Field k]
    {P Q P0 Q0 : PlanePoly k} (hQ : Q ≠ 0) (hQ0 : Q0 ≠ 0)
    (hPQ : IsRelPrime P Q) (hP0Q0 : IsRelPrime P0 Q0)
    (heq : toFunc P / toFunc Q = toFunc P0 / toFunc Q0) :
    ∃ u : (PlanePoly k)ˣ, P = P0 * (u : PlanePoly k) ∧ Q = Q0 * (u : PlanePoly k) := by
  have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
  have hQ0F : toFunc Q0 ≠ 0 := toFunc_ne_zero_iff.mpr hQ0
  have hcross : P * Q0 = P0 * Q := by
    have h1 := (div_eq_div_iff hQF hQ0F).mp heq
    apply toFunc_injective; rw [toFunc_mul, toFunc_mul]; exact h1
  by_cases hP0 : P0 = 0
  · have hP0_eq : P = 0 := by rw [hP0, zero_mul] at hcross; exact (mul_eq_zero.mp hcross).resolve_right hQ0
    have hQu : IsUnit Q := hPQ (by rw [hP0_eq]; exact dvd_zero Q) dvd_rfl
    have hQ0u : IsUnit Q0 := hP0Q0 (by rw [hP0]; exact dvd_zero Q0) dvd_rfl
    obtain ⟨q1, hq1⟩ := isUnit_iff_exists_inv.mp hQu
    obtain ⟨q01, hq01⟩ := isUnit_iff_exists_inv.mp hQ0u
    have hq1' : q1 * Q = 1 := by rw [mul_comm, hq1]
    have hq01' : q01 * Q0 = 1 := by rw [mul_comm, hq01]
    let u : (PlanePoly k)ˣ :=
      ⟨q01 * Q, q1 * Q0,
       by rw [mul_assoc, ← mul_assoc Q, hq1, one_mul, hq01'],
       by rw [mul_assoc, ← mul_assoc Q0, hq01, one_mul, hq1']⟩
    exact ⟨u, by rw [hP0_eq, hP0, zero_mul], by dsimp only [u]; rw [← mul_assoc, hq01, one_mul]⟩
  · have hP_dvd : P ∣ P0 := IsRelPrime.dvd_of_dvd_mul_right hPQ ⟨Q0, by linear_combination -hcross⟩
    have hP0_dvd : P0 ∣ P := IsRelPrime.dvd_of_dvd_mul_right hP0Q0 ⟨Q, by linear_combination hcross⟩
    obtain ⟨c, hc⟩ := hP_dvd
    obtain ⟨d, hd⟩ := hP0_dvd
    have hcd : c * d = 1 := by
      apply mul_left_cancel₀ hP0
      calc P0 * (c * d) = P0 * d * c := by ring
        _ = P * c := by rw [hd]
        _ = P0 := hc.symm
        _ = P0 * 1 := (mul_one P0).symm
    have hP : P ≠ 0 := fun h0 => hP0
      ((zero_eq_mul.mp (by rw [h0] at hd; exact hd)).resolve_right
        (fun hd0 => by rw [hd0, mul_zero] at hcd; exact zero_ne_one hcd))
    let u : (PlanePoly k)ˣ := ⟨d, c, by rw [mul_comm, hcd], hcd⟩
    refine ⟨u, hd, ?_⟩
    have h1 : P * Q = P * (Q0 * d) := by
      calc P * Q = P0 * d * Q := by rw [hd]
        _ = P0 * Q * d := by ring
        _ = P * Q0 * d := by rw [← hcross]
        _ = P * (Q0 * d) := by ring
    exact mul_left_cancel₀ hP h1

private lemma aevalRat_const_eval {k : Type*} [Field k] (x₀ x₁ : k) (R : PlanePoly k) :
    aevalRat (toFunc (MvPolynomial.C x₀), toFunc (MvPolynomial.C x₁)) R =
    toFunc (MvPolynomial.C (MvPolynomial.eval ![x₀, x₁] R)) := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [aevalRat_C, MvPolynomial.eval_C]; rfl
  | add a b ha hb =>
    calc aevalRat (toFunc (MvPolynomial.C x₀), toFunc (MvPolynomial.C x₁)) (a + b)
        = aevalRat (toFunc (MvPolynomial.C x₀), toFunc (MvPolynomial.C x₁)) a +
          aevalRat (toFunc (MvPolynomial.C x₀), toFunc (MvPolynomial.C x₁)) b := map_add _ a b
      _ = toFunc (MvPolynomial.C (MvPolynomial.eval ![x₀, x₁] a)) +
          toFunc (MvPolynomial.C (MvPolynomial.eval ![x₀, x₁] b)) := by rw [ha, hb]
      _ = toFunc (MvPolynomial.C (MvPolynomial.eval ![x₀, x₁] a) +
                  MvPolynomial.C (MvPolynomial.eval ![x₀, x₁] b)) := (toFunc_add _ _).symm
      _ = toFunc (MvPolynomial.C (MvPolynomial.eval ![x₀, x₁] (a + b))) := by rw [map_add, ← MvPolynomial.C_add]
  | mul_X a j ha =>
    rw [map_mul, map_mul, map_mul, ha]
    fin_cases j
    · dsimp only [Fin.zero_eta]; rw [aevalRat_X0, MvPolynomial.eval_X]; simp [← toFunc_mul]
    · dsimp only [Fin.mk_one]; rw [aevalRat_X1, MvPolynomial.eval_X]; simp [← toFunc_mul]

private lemma eval_frac_eq_of_frac_eq {k : Type*} [Field k] (x₀ x₁ : k)
    {A B A' B' : PlanePoly k}
    (heq : toFunc A / toFunc B = toFunc A' / toFunc B')
    (hB : MvPolynomial.eval ![x₀, x₁] B ≠ 0) (hB' : MvPolynomial.eval ![x₀, x₁] B' ≠ 0) :
    MvPolynomial.eval ![x₀, x₁] A / MvPolynomial.eval ![x₀, x₁] B =
    MvPolynomial.eval ![x₀, x₁] A' / MvPolynomial.eval ![x₀, x₁] B' := by
  have hBF : toFunc B ≠ 0 := toFunc_ne_zero_iff.mpr (fun h0 => hB (by rw [h0, map_zero]))
  have hB'F : toFunc B' ≠ 0 := toFunc_ne_zero_iff.mpr (fun h0 => hB' (by rw [h0, map_zero]))
  have hcross : A * B' = A' * B := by
    apply toFunc_injective; rw [toFunc_mul, toFunc_mul]
    exact (div_eq_div_iff hBF hB'F).mp heq
  have hev := congr_arg (MvPolynomial.eval ![x₀, x₁]) hcross
  simp only [map_mul] at hev
  exact (div_eq_div_iff hB hB').mpr hev

private lemma ratPullback_univarToPlane_GaGm {k : Type*} [Field k] [CharZero k] (t : Fin 2 → k) (ht1 : t 1 ≠ 0)
    (r : Polynomial k) :
    ratPullback (group2Trans .GaGm t)
      (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (t := t) ht1))
      (toFunc (univarToPlane r)) =
    toFunc (univarToPlane (r.comp (Polynomial.C (t 1) * Polynomial.X))) := by
  have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (t := t) ht1)
  induction r using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.add_comp, map_add, map_add, toFunc_add, toFunc_add, map_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.C_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, map_pow,
        univarToPlane_C, univarToPlane_X, toFunc_mul, toFunc_pow, map_mul, map_pow,
        ratPullback_toFunc, aevalRat_C, group2Trans_eval_poly .GaGm t hdom (MvPolynomial.X 1)]
    have h1 : toFunc (group2ShiftPoly .GaGm t (MvPolynomial.X 1)) =
        toFunc (univarToPlane (Polynomial.C (t 1) * Polynomial.X)) := by
      simp only [group2ShiftPoly, MvPolynomial.aeval_X, group2TransPoly,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, map_mul, univarToPlane_C, univarToPlane_X]
    rw [h1]
    have hCa : (algebraMap k (PlaneFunc k)) a = toFunc (MvPolynomial.C a) := by rw [← toFunc_C]
    rw [hCa]
    simp only [toFunc_mul, toFunc_pow, map_mul, univarToPlane_C, univarToPlane_X]

private lemma eval_comp_C_mul_X {k : Type*} [CommSemiring k] (r : Polynomial k) (c x : k) :
    (r.comp (Polynomial.C c * Polynomial.X)).eval x = r.eval (c * x) := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.add_comp, Polynomial.eval_add, Polynomial.eval_add, ha, hb]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]

private lemma univar_isCoprime_C_mul {k : Type*} [Field k] {c : k} (hc : c ≠ 0)
    {p q : Polynomial k} (hcop : IsCoprime p q) : IsCoprime (Polynomial.C c * p) q := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨Polynomial.C c⁻¹ * a, b, ?_⟩
  calc Polynomial.C c⁻¹ * a * (Polynomial.C c * p) + b * q
      = (Polynomial.C c⁻¹ * Polynomial.C c) * (a * p) + b * q := by ring
    _ = a * p + b * q := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    _ = 1 := hab

private def liftC2 {k : Type*} [CommSemiring k] : k →+* PlanePoly (PlanePoly k) :=
  (MvPolynomial.C : PlanePoly k →+* PlanePoly (PlanePoly k)).comp (MvPolynomial.C : k →+* PlanePoly k)

private def liftPolyX {k : Type*} [CommSemiring k] : Polynomial k →+* PlanePoly (PlanePoly k) :=
  Polynomial.eval₂RingHom liftC2 (MvPolynomial.X (1 : Fin 2))

private def liftPolyT {k : Type*} [CommSemiring k] : Polynomial k →+* PlanePoly (PlanePoly k) :=
  Polynomial.eval₂RingHom liftC2 (MvPolynomial.C (MvPolynomial.X (1 : Fin 2)))

private def liftPolyXT {k : Type*} [CommSemiring k] : Polynomial k →+* PlanePoly (PlanePoly k) :=
  Polynomial.eval₂RingHom liftC2 (MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (1 : Fin 2))

private lemma map_eval_liftPolyX {k : Type*} [CommSemiring k] (t : Fin 2 → k) (r : Polynomial k) :
    MvPolynomial.map (MvPolynomial.eval t) (liftPolyX r) = univarToPlane r := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hC : liftPolyX (Polynomial.C a : Polynomial k) = MvPolynomial.C (σ := Fin 2) (MvPolynomial.C a) := by
      unfold liftPolyX liftC2; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
    have hX : liftPolyX (Polynomial.X : Polynomial k) = MvPolynomial.X (1 : Fin 2) := by
      unfold liftPolyX; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hC, hX, MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.map_X]
    rw [map_mul, map_pow, univarToPlane_C, univarToPlane_X]

private lemma map_eval_liftPolyT {k : Type*} [CommSemiring k] (t : Fin 2 → k) (r : Polynomial k) :
    MvPolynomial.map (MvPolynomial.eval t) (liftPolyT r) =
    MvPolynomial.C (σ := Fin 2) (r.eval (t 1)) := by
  have hmapC : ∀ p : PlanePoly k,
      MvPolynomial.map (MvPolynomial.eval t) (MvPolynomial.C (σ := Fin 2) p) =
      MvPolynomial.C (σ := Fin 2) (MvPolynomial.eval t p) :=
    fun p => MvPolynomial.map_C (MvPolynomial.eval t) p
  induction r using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, Polynomial.eval_add, map_add, ha, hb, ← MvPolynomial.C_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hC : liftPolyT (Polynomial.C a : Polynomial k) = MvPolynomial.C (σ := Fin 2) (MvPolynomial.C a) := by
      unfold liftPolyT liftC2; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
    have hX : liftPolyT (Polynomial.X : Polynomial k) = MvPolynomial.C (σ := Fin 2) (MvPolynomial.X (1 : Fin 2)) := by
      unfold liftPolyT; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hC, hX, hmapC, hmapC, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← map_pow, ← map_mul]

private lemma map_eval_liftPolyXT {k : Type*} [CommSemiring k] (t : Fin 2 → k) (r : Polynomial k) :
    MvPolynomial.map (MvPolynomial.eval t) (liftPolyXT r) =
    univarToPlane (r.comp (Polynomial.C (t 1) * Polynomial.X)) := by
  have hmapC : ∀ p : PlanePoly k,
      MvPolynomial.map (MvPolynomial.eval t) (MvPolynomial.C (σ := Fin 2) p) =
      MvPolynomial.C (σ := Fin 2) (MvPolynomial.eval t p) :=
    fun p => MvPolynomial.map_C (MvPolynomial.eval t) p
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.add_comp, map_add, map_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.C_comp, Polynomial.X_comp, map_mul, map_pow, map_mul, map_pow]
    have hC : liftPolyXT (Polynomial.C a : Polynomial k) = MvPolynomial.C (σ := Fin 2) (MvPolynomial.C a) := by
      unfold liftPolyXT liftC2; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
    have hX : liftPolyXT (Polynomial.X : Polynomial k) =
        MvPolynomial.C (σ := Fin 2) (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (1 : Fin 2) := by
      unfold liftPolyXT; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hC, hX, hmapC, map_mul, hmapC, MvPolynomial.eval_C, MvPolynomial.map_X]
    rw [map_mul, map_pow, univarToPlane_C, map_mul, univarToPlane_C, univarToPlane_X, MvPolynomial.eval_X]

private lemma eval_univarToPlane_eq {k : Type*} [CommSemiring k] (r : Polynomial k) (x : Fin 2 → k) :
    MvPolynomial.eval x (univarToPlane r) = r.eval (x 1) := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X,
        map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma univarToPlane_eq_zero_iff {k : Type*} [Field k] [Infinite k] (r : Polynomial k) :
    univarToPlane r = 0 ↔ r = 0 := by
  constructor
  · intro h
    apply Polynomial.funext
    intro y
    have h1 := congr_arg (MvPolynomial.eval ![0, y]) h
    rw [eval_univarToPlane_eq, map_zero] at h1
    simpa using h1
  · intro h; rw [h, map_zero]

private lemma totalDegree_univarToPlane_le {k : Type*} [Field k] (r : Polynomial k) :
    (univarToPlane r).totalDegree ≤ r.natDegree := by
  rw [show univarToPlane r = Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) r from rfl,
      r.as_sum_support_C_mul_X_pow, Polynomial.eval₂_finsetSum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hX : ∀ n : ℕ, (MvPolynomial.X (R := k) (1 : Fin 2) ^ n).totalDegree ≤ n := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      calc (MvPolynomial.X (R := k) (1 : Fin 2) ^ (m + 1)).totalDegree
          = (MvPolynomial.X (R := k) (1 : Fin 2) ^ m * MvPolynomial.X (R := k) (1 : Fin 2)).totalDegree := by
              rw [pow_succ]
        _ ≤ (MvPolynomial.X (R := k) (1 : Fin 2) ^ m).totalDegree +
              (MvPolynomial.X (R := k) (1 : Fin 2)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = (MvPolynomial.X (R := k) (1 : Fin 2) ^ m).totalDegree + 1 := by rw [MvPolynomial.totalDegree_X]
        _ ≤ m + 1 := Nat.add_le_add_right ih 1
  exact (hX i).trans (Polynomial.le_natDegree_of_mem_supp i (by rwa [← r.as_sum_support_C_mul_X_pow]))

/-! ### Case 1: `G_a²` open-orbit rigidity -/

private lemma aevalRat_ga2_X0 {k : Type*} [Field k] (s : Fin 2 → k) :
    aevalRat (group2Trans .Ga2 s) (MvPolynomial.X (0 : Fin 2)) =
    toFunc (MvPolynomial.X 0 + MvPolynomial.C (s 0)) := by
  change aevalRat (toFunc (MvPolynomial.X 0 + MvPolynomial.C (s 0)),
    toFunc (MvPolynomial.X 1 + MvPolynomial.C (s 1))) (MvPolynomial.X 0) = _
  rw [aevalRat_X0]

private lemma aevalRat_ga2_X1 {k : Type*} [Field k] (s : Fin 2 → k) :
    aevalRat (group2Trans .Ga2 s) (MvPolynomial.X (1 : Fin 2)) =
    toFunc (MvPolynomial.X 1 + MvPolynomial.C (s 1)) := by
  change aevalRat (toFunc (MvPolynomial.X 0 + MvPolynomial.C (s 0)),
    toFunc (MvPolynomial.X 1 + MvPolynomial.C (s 1))) (MvPolynomial.X 1) = _
  rw [aevalRat_X1]

private lemma aevalRat_gm2_X0 {k : Type*} [Field k] (s : Fin 2 → k) :
    aevalRat (group2Trans .Gm2 s) (MvPolynomial.X (0 : Fin 2)) =
    toFunc (MvPolynomial.C (s 0) * MvPolynomial.X 0) := by
  change aevalRat (toFunc (MvPolynomial.C (s 0) * MvPolynomial.X 0),
    toFunc (MvPolynomial.C (s 1) * MvPolynomial.X 1)) (MvPolynomial.X 0) = _
  rw [aevalRat_X0]

private lemma aevalRat_gm2_X1 {k : Type*} [Field k] (s : Fin 2 → k) :
    aevalRat (group2Trans .Gm2 s) (MvPolynomial.X (1 : Fin 2)) =
    toFunc (MvPolynomial.C (s 1) * MvPolynomial.X 1) := by
  change aevalRat (toFunc (MvPolynomial.C (s 0) * MvPolynomial.X 0),
    toFunc (MvPolynomial.C (s 1) * MvPolynomial.X 1)) (MvPolynomial.X 1) = _
  rw [aevalRat_X1]

private lemma aevalRat_gagm_X0 {k : Type*} [Field k] (s : Fin 2 → k) :
    aevalRat (group2Trans .GaGm s) (MvPolynomial.X (0 : Fin 2)) =
    toFunc (MvPolynomial.X 0 + MvPolynomial.C (s 0)) := by
  change aevalRat (toFunc (MvPolynomial.X 0 + MvPolynomial.C (s 0)),
    toFunc (MvPolynomial.C (s 1) * MvPolynomial.X 1)) (MvPolynomial.X 0) = _
  rw [aevalRat_X0]

private lemma aevalRat_gagm_X1 {k : Type*} [Field k] (s : Fin 2 → k) :
    aevalRat (group2Trans .GaGm s) (MvPolynomial.X (1 : Fin 2)) =
    toFunc (MvPolynomial.C (s 1) * MvPolynomial.X 1) := by
  change aevalRat (toFunc (MvPolynomial.X 0 + MvPolynomial.C (s 0)),
    toFunc (MvPolynomial.C (s 1) * MvPolynomial.X 1)) (MvPolynomial.X 1) = _
  rw [aevalRat_X1]

private lemma univar_add_no_nonzero_root {k : Type*} [Field k] [Infinite k]
    (pw q₀ : Polynomial k) (hq₀ : q₀ ≠ 0) (hcop : IsCoprime pw q₀)
    (hadd : ∀ x t : k, pw.eval (x * t) * q₀.eval x * q₀.eval t =
      (pw.eval x * q₀.eval t + pw.eval t * q₀.eval x) * q₀.eval (x * t)) :
    ∀ r : k, r ≠ 0 → q₀.eval r ≠ 0 := by
  classical
  intro r hr hqr0
  have hpwr : pw.eval r ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congr_arg (Polynomial.eval r) huv
    simp [h0, hqr0] at h1
  have hfin_sc : Set.Finite {x : k | q₀.eval (r * x⁻¹) = 0} :=
    ((Set.finite_singleton (0 : k)).union (q₀.roots.toFinset.finite_toSet.image (fun y => r * y⁻¹))).subset fun x hx => by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨r * x⁻¹, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq₀).mpr hx), by field_simp [hr, hx0]⟩
  obtain ⟨y₀, hy₀, hq₀y₀, hq₀ry⟩ := (show Set.Infinite
    {x : k | x ≠ 0 ∧ q₀.eval x ≠ 0 ∧ q₀.eval (r * x⁻¹) ≠ 0} by
    have hEq : {x : k | x ≠ 0 ∧ q₀.eval x ≠ 0 ∧ q₀.eval (r * x⁻¹) ≠ 0} =
        Set.univ \ ({0} ∪ {x | q₀.eval x = 0} ∪ {x | q₀.eval (r * x⁻¹) = 0}) := by
      ext x; simp [not_or, and_assoc]
    rw [hEq]; exact Set.infinite_univ.sdiff (((Set.finite_singleton 0).union (finite_eval_zero hq₀)).union hfin_sc)).nonempty
  have h1 := hadd y₀ (r * y₀⁻¹)
  rw [show y₀ * (r * y₀⁻¹) = r by rw [mul_left_comm, mul_inv_cancel₀ hy₀, mul_one], hqr0, mul_zero] at h1
  exact mul_ne_zero (mul_ne_zero hpwr hq₀y₀) hq₀ry h1

private lemma univar_mul_no_nonzero_root {k : Type*} [Field k] [Infinite k]
    (pt q₁ : Polynomial k) (hpt : pt ≠ 0) (hq₁ : q₁ ≠ 0) (hcop : IsCoprime pt q₁)
    (hmul : ∀ x t : k, pt.eval (x * t) * q₁.eval x * q₁.eval t =
      pt.eval x * pt.eval t * q₁.eval (x * t)) :
    ∀ r : k, r ≠ 0 → q₁.eval r ≠ 0 := by
  classical
  intro r hr hqr0
  have hptr : pt.eval r ≠ 0 := fun h0 => by
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congr_arg (Polynomial.eval r) huv
    simp [h0, hqr0] at h1
  have hfin_sc : Set.Finite {x : k | q₁.eval (r * x⁻¹) = 0} :=
    ((Set.finite_singleton (0 : k)).union (q₁.roots.toFinset.finite_toSet.image (fun y => r * y⁻¹))).subset fun x hx => by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨r * x⁻¹, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq₁).mpr hx), by field_simp [hr, hx0]⟩
  obtain ⟨y₀, hy₀, hpty₀, hq₁y₀, hq₁ry⟩ := (show Set.Infinite
    {x : k | x ≠ 0 ∧ pt.eval x ≠ 0 ∧ q₁.eval x ≠ 0 ∧ q₁.eval (r * x⁻¹) ≠ 0} by
    have hEq : {x : k | x ≠ 0 ∧ pt.eval x ≠ 0 ∧ q₁.eval x ≠ 0 ∧ q₁.eval (r * x⁻¹) ≠ 0} =
        Set.univ \ ({0} ∪ {x | pt.eval x = 0} ∪ {x | q₁.eval x = 0} ∪ {x | q₁.eval (r * x⁻¹) = 0}) := by
      ext x; simp [not_or, and_assoc]
    rw [hEq]; exact Set.infinite_univ.sdiff ((((Set.finite_singleton 0).union (finite_eval_zero hpt)).union (finite_eval_zero hq₁)).union hfin_sc)).nonempty
  have h1 := hmul y₀ (r * y₀⁻¹)
  rw [show y₀ * (r * y₀⁻¹) = r by rw [mul_left_comm, mul_inv_cancel₀ hy₀, mul_one], hqr0, mul_zero] at h1
  exact mul_ne_zero (mul_ne_zero hptr hq₁y₀) hq₁ry h1

set_option maxHeartbeats 800000 in
theorem open_orbit_rigidity_ga2 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    (H : Set (Fin 2 → k))
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (χ : (Fin 2 → k) → (Fin 2 → k))
    (hequiv : ∀ t ∈ H,
      ratComp h (group2Trans .Ga2 t) (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)) =
      ratComp (group2Trans .Ga2 (χ t)) h hh) :
    IsGroupTranslateEndo h := by
  classical
  have hpb : ∀ j : Fin 2, ∀ t ∈ H,
      ratPullback (group2Trans .Ga2 t) (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)) (ratTuple h j) =
      ratTuple h j + toFunc (MvPolynomial.C (χ t j)) := fun j t ht => by
    have h1 := equiv_pullback_left hh trivial trivial (hequiv t ht) (toFunc (MvPolynomial.X j))
    rw [ratPullback_toFunc, ratPullback_toFunc] at h1
    fin_cases j
    · change ratPullback (group2Trans .Ga2 t) _ h.1 = h.1 + toFunc (MvPolynomial.C (χ t 0))
      change ratPullback (group2Trans .Ga2 t) _ ((aevalRat h) (MvPolynomial.X 0)) =
        ratPullback h hh (aevalRat (group2Trans .Ga2 (χ t)) (MvPolynomial.X 0)) at h1
      rw [aevalRat_ga2_X0, ratPullback_toFunc, map_add, aevalRat_X0, aevalRat_C, ← toFunc_C] at h1
      exact h1
    · change ratPullback (group2Trans .Ga2 t) _ h.2 = h.2 + toFunc (MvPolynomial.C (χ t 1))
      change ratPullback (group2Trans .Ga2 t) _ ((aevalRat h) (MvPolynomial.X 1)) =
        ratPullback h hh (aevalRat (group2Trans .Ga2 (χ t)) (MvPolynomial.X 1)) at h1
      rw [aevalRat_ga2_X1, ratPullback_toFunc, map_add, aevalRat_X1, aevalRat_C, ← toFunc_C] at h1
      exact h1
  have hlin : ∀ j : Fin 2, ∃ a b d : k, ratTuple h j =
      toFunc (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C d) := fun j => by
    obtain ⟨P, Q, hQ, hPQ_eq, hPQ_rp⟩ := exists_relPrime_frac (ratTuple h j)
    obtain ⟨x₀, hx₀, hx₀Q⟩ := hH Q hQ
    let c0 : k := MvPolynomial.eval x₀ P / MvPolynomial.eval x₀ Q
    obtain ⟨P0, Q0, hQ0, hP0Q_eq, hP0Q0_rp⟩ := exists_relPrime_frac (ratTuple h j - toFunc (MvPolynomial.C c0))
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    have hQ0F : toFunc Q0 ≠ 0 := toFunc_ne_zero_iff.mpr hQ0
    have hPQ0_cross : P0 * Q = (P - MvPolynomial.C c0 * Q) * Q0 := by
      have h1 : toFunc P0 / toFunc Q0 = toFunc (P - MvPolynomial.C c0 * Q) / toFunc Q := by
        rw [← hP0Q_eq, hPQ_eq, toFunc_sub, toFunc_mul, sub_div, mul_div_cancel_right₀ _ hQF]
      have h2 := (div_eq_div_iff hQ0F hQF).mp h1
      apply toFunc_injective; rw [toFunc_mul, toFunc_mul]; exact h2
    have hQ_dvd_Q0 : Q ∣ Q0 := IsRelPrime.dvd_of_dvd_mul_left (isRelPrime_symm_plane2 hPQ_rp)
      ⟨P0 + MvPolynomial.C c0 * Q0, by linear_combination -hPQ0_cross⟩
    obtain ⟨D, hD_eq⟩ := hQ_dvd_Q0
    have hx₀Q0 : MvPolynomial.eval x₀ Q0 ≠ 0 := by
      have hP0_eq : P0 = (P - MvPolynomial.C c0 * Q) * D :=
        mul_right_cancel₀ hQ (by linear_combination hPQ0_cross + (P - MvPolynomial.C c0 * Q) * hD_eq)
      have hDu : IsUnit D := hP0Q0_rp D
        ⟨P - MvPolynomial.C c0 * Q, by rw [hP0_eq]; ring⟩ ⟨Q, by rw [hD_eq, mul_comm]⟩
      obtain ⟨d₁, hd₁⟩ := isUnit_iff_exists_inv.mp hDu
      have hx₀D : MvPolynomial.eval x₀ D ≠ 0 := fun h0 => by
        have h1 := congr_arg (MvPolynomial.eval x₀) hd₁
        rw [map_mul, map_one, h0, zero_mul] at h1; exact zero_ne_one h1
      rw [hD_eq, map_mul]; exact mul_ne_zero hx₀Q hx₀D
    have hP0_x₀ : MvPolynomial.eval x₀ P0 = 0 := by
      have hev0 := congr_arg (MvPolynomial.eval x₀) hPQ0_cross
      simp only [map_mul, map_sub, MvPolynomial.eval_C, c0, div_mul_cancel₀ _ hx₀Q, sub_self] at hev0
      rw [zero_mul] at hev0
      exact (mul_eq_zero.mp hev0).resolve_right hx₀Q
    have hdom_x₀ := isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := x₀) trivial)
    let hx₀_map : PlaneRatMap k := ratComp h (group2Trans .Ga2 x₀) hdom_x₀
    let g : PlaneFunc k := ratTuple hx₀_map j - toFunc (MvPolynomial.C c0)
    let Pg : PlanePoly k := group2ShiftPoly .Ga2 x₀ P0
    let Qg : PlanePoly k := group2ShiftPoly .Ga2 x₀ Q0
    have hQg : Qg ≠ 0 := group2ShiftPoly_ne_zero .Ga2 (t := x₀) trivial hQ0
    have hQgF : toFunc Qg ≠ 0 := toFunc_ne_zero_iff.mpr hQg
    have hshift_inv : ∀ F : PlanePoly k,
        group2ShiftPoly .Ga2 (-x₀) (group2ShiftPoly .Ga2 x₀ F) = F ∧
        group2ShiftPoly .Ga2 x₀ (group2ShiftPoly .Ga2 (-x₀) F) = F := fun F => by
      constructor
      · rw [group2ShiftPoly_comp]
        have : group2Mul .Ga2 (-x₀) x₀ = 0 := by ext i; fin_cases i <;> simp [group2Mul]
        rw [this]; apply MvPolynomial.funext; intro y; rw [eval_group2ShiftPoly_Ga2, add_zero]
      · rw [group2ShiftPoly_comp]
        have : group2Mul .Ga2 x₀ (-x₀) = 0 := by ext i; fin_cases i <;> simp [group2Mul]
        rw [this]; apply MvPolynomial.funext; intro y; rw [eval_group2ShiftPoly_Ga2, add_zero]
    have hPgQg_rp : IsRelPrime Pg Qg := fun d0 hdP hdQ => by
      have hd_shift : ∀ R₁ R₂ : PlanePoly k, R₁ ∣ R₂ →
          group2ShiftPoly .Ga2 (-x₀) R₁ ∣ group2ShiftPoly .Ga2 (-x₀) R₂ := fun R₁ R₂ ⟨c, hc⟩ =>
        ⟨group2ShiftPoly .Ga2 (-x₀) c, by rw [hc, show group2ShiftPoly .Ga2 (-x₀) (R₁ * c) = group2ShiftPoly .Ga2 (-x₀) R₁ * group2ShiftPoly .Ga2 (-x₀) c from map_mul _ R₁ c]⟩
      have h0 : group2ShiftPoly .Ga2 (-x₀) d0 ∣ P0 := (hshift_inv P0).1 ▸ hd_shift d0 Pg hdP
      have h1 : group2ShiftPoly .Ga2 (-x₀) d0 ∣ Q0 := (hshift_inv Q0).1 ▸ hd_shift d0 Qg hdQ
      have hunit : IsUnit (group2ShiftPoly .Ga2 (-x₀) d0) := hP0Q0_rp _ h0 h1
      rw [← (hshift_inv d0).2]
      exact hunit.map (MvPolynomial.aeval (group2TransPoly .Ga2 x₀)).toRingHom
    have hx₀j : ratTuple hx₀_map j = ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (ratTuple h j) := by
      fin_cases j <;> rfl
    have hg_div : g = toFunc Pg / toFunc Qg := by
      have h1 : ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (ratTuple h j - toFunc (MvPolynomial.C c0)) = g := by
        rw [map_sub, ratPullback_C_eq]; exact congr_arg (· - _) hx₀j.symm
      rw [← h1, hP0Q_eq, map_div₀, group2Trans_eval_poly .Ga2 x₀ hdom_x₀ P0,
          group2Trans_eval_poly .Ga2 x₀ hdom_x₀ Q0]
    have hQg0 : MvPolynomial.eval (0 : Fin 2 → k) Qg ≠ 0 := by
      rw [show Qg = group2ShiftPoly .Ga2 x₀ Q0 from rfl, eval_group2ShiftPoly_Ga2, zero_add]; exact hx₀Q0
    have hPg0 : MvPolynomial.eval (0 : Fin 2 → k) Pg = 0 := by
      rw [show Pg = group2ShiftPoly .Ga2 x₀ P0 from rfl, eval_group2ShiftPoly_Ga2, zero_add]; exact hP0_x₀
    have hg_pb : ∀ t ∈ H,
        ratPullback (group2Trans .Ga2 t) (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)) g =
        g + toFunc (MvPolynomial.C (χ t j)) := fun t ht => by
      have hdom_t := isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)
      have htrans_comp : ∀ u v : Fin 2 → k,
          ratComp (group2Trans .Ga2 u) (group2Trans .Ga2 v)
            (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := v) trivial)) =
          group2Trans .Ga2 (u + v) := fun u v => by
        apply Prod.ext
        · change ratPullback (group2Trans .Ga2 v) _ (toFunc (MvPolynomial.X 0 + MvPolynomial.C (u 0))) =
            toFunc (MvPolynomial.X 0 + MvPolynomial.C (u 0 + v 0))
          rw [ratPullback_toFunc]; dsimp only [group2Trans, group2TransPoly]
          have h0 : aevalRat (toFunc (MvPolynomial.X 0 + MvPolynomial.C (v 0)),
              toFunc (MvPolynomial.X 1 + MvPolynomial.C (v 1))) (MvPolynomial.X 0 + MvPolynomial.C (u 0)) =
              toFunc (MvPolynomial.X 0 + MvPolynomial.C (u 0 + v 0)) := by
            rw [map_add, aevalRat_X0, aevalRat_C]
            simp only [toFunc_add, map_add, ← toFunc_C]; ring
          exact h0
        · change ratPullback (group2Trans .Ga2 v) _ (toFunc (MvPolynomial.X 1 + MvPolynomial.C (u 1))) =
            toFunc (MvPolynomial.X 1 + MvPolynomial.C (u 1 + v 1))
          rw [ratPullback_toFunc]; dsimp only [group2Trans, group2TransPoly]
          have h1 : aevalRat (toFunc (MvPolynomial.X 0 + MvPolynomial.C (v 0)),
              toFunc (MvPolynomial.X 1 + MvPolynomial.C (v 1))) (MvPolynomial.X 1 + MvPolynomial.C (u 1)) =
              toFunc (MvPolynomial.X 1 + MvPolynomial.C (u 1 + v 1)) := by
            rw [map_add, aevalRat_X1, aevalRat_C]
            simp only [toFunc_add, map_add, ← toFunc_C]; ring
          exact h1
      have h1 : ratPullback (group2Trans .Ga2 t) hdom_t (ratTuple hx₀_map j) =
          ratPullback (group2Trans .Ga2 x₀) hdom_x₀
            (ratPullback (group2Trans .Ga2 t) hdom_t (ratTuple h j)) := by
        have hpb_x₀ : ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (ratTuple h j) =
            ratTuple h j + toFunc (MvPolynomial.C (χ x₀ j)) := by
          have heq_x₀ := congr_arg (fun F => ratTuple F j) (hequiv x₀ hx₀)
          dsimp only [ratTuple, ratComp, hx₀_map] at heq_x₀
          fin_cases j
          · dsimp only at heq_x₀
            have hR : (group2Trans .Ga2 (χ x₀)).1 = toFunc (MvPolynomial.X 0 + MvPolynomial.C (χ x₀ 0)) := rfl
            rw [hR, ratPullback_toFunc, map_add, aevalRat_X0, aevalRat_C, ← toFunc_C] at heq_x₀
            exact heq_x₀
          · dsimp only at heq_x₀
            have hR : (group2Trans .Ga2 (χ x₀)).2 = toFunc (MvPolynomial.X 1 + MvPolynomial.C (χ x₀ 1)) := rfl
            rw [hR, ratPullback_toFunc, map_add, aevalRat_X1, aevalRat_C, ← toFunc_C] at heq_x₀
            exact heq_x₀
        simp only [hx₀j, hpb_x₀, hpb j t ht, map_add, ratPullback_C_eq]
        ring
      have h1' : ratPullback (group2Trans .Ga2 t) hdom_t (ratTuple hx₀_map j) =
          ratTuple hx₀_map j + toFunc (MvPolynomial.C (χ t j)) := by
        calc ratPullback (group2Trans .Ga2 t) hdom_t (ratTuple hx₀_map j)
            = ratPullback (group2Trans .Ga2 t) hdom_t
                (ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (ratTuple h j)) := by rw [hx₀j]
          _ = ratPullback (group2Trans .Ga2 x₀) hdom_x₀
                (ratPullback (group2Trans .Ga2 t) hdom_t (ratTuple h j)) := by rw [hx₀j] at h1; exact h1
          _ = ratPullback (group2Trans .Ga2 x₀) hdom_x₀
                (ratTuple h j + toFunc (MvPolynomial.C (χ t j))) := by rw [hpb j t ht]
          _ = ratTuple hx₀_map j + toFunc (MvPolynomial.C (χ t j)) := by
                rw [map_add, ratPullback_C_eq, hx₀j]
      dsimp only [g]
      rw [map_sub, h1', ratPullback_C_eq]; ring
    have hcross_g : ∀ t ∈ H,
        group2ShiftPoly .Ga2 t Pg * Qg = (Pg + MvPolynomial.C (χ t j) * Qg) * group2ShiftPoly .Ga2 t Qg := fun t ht => by
      have hdom_t := isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)
      have h1 := hg_pb t ht
      rw [hg_div, map_div₀, group2Trans_eval_poly .Ga2 t hdom_t Pg, group2Trans_eval_poly .Ga2 t hdom_t Qg] at h1
      have h1' : toFunc (group2ShiftPoly .Ga2 t Pg) / toFunc (group2ShiftPoly .Ga2 t Qg) =
          toFunc (Pg + MvPolynomial.C (χ t j) * Qg) / toFunc Qg := by
        rw [h1, toFunc_add, toFunc_mul, add_div, mul_div_cancel_right₀ _ hQgF]
      have h2 := (div_eq_div_iff (toFunc_ne_zero_iff.mpr (group2ShiftPoly_ne_zero .Ga2 (t := t) trivial hQg)) hQgF).mp h1'
      apply toFunc_injective; simp only [toFunc_mul]; exact h2
    let H_q : Set (Fin 2 → k) := {t ∈ H | MvPolynomial.eval t Qg ≠ 0}
    have hH_q : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H_q, MvPolynomial.eval t F ≠ 0 := fun F hF => by
      obtain ⟨t, ht, hQt, hFt⟩ := zariski_dense_filter_nonzero hH hQg F hF
      exact ⟨t, ⟨ht, hQt⟩, hFt⟩
    have hpb0 : ∀ t ∈ H_q, ∀ x : Fin 2 → k,
        MvPolynomial.eval x Qg ≠ 0 → MvPolynomial.eval (x + t) Qg ≠ 0 →
        MvPolynomial.eval (x + t) Pg / MvPolynomial.eval (x + t) Qg =
        MvPolynomial.eval x Pg / MvPolynomial.eval x Qg + MvPolynomial.eval t Pg / MvPolynomial.eval t Qg := by
      intro t ht x hxQ hxtQ
      have htQ : MvPolynomial.eval t Qg ≠ 0 := ht.2
      have hχ_eq : χ t j = MvPolynomial.eval t Pg / MvPolynomial.eval t Qg := by
        have hev0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → k)) (hcross_g t ht.1)
        simp only [map_mul, map_add, MvPolynomial.eval_C, eval_group2ShiftPoly_Ga2, zero_add, hPg0] at hev0
        rw [eq_div_iff htQ]
        apply mul_right_cancel₀ hQg0
        linear_combination -hev0
      have hev := congr_arg (MvPolynomial.eval x) (hcross_g t ht.1)
      simp only [map_mul, map_add, MvPolynomial.eval_C, eval_group2ShiftPoly_Ga2] at hev
      rw [← hχ_eq]; field_simp [hxQ, hxtQ, htQ]; linear_combination hev
    let liftXT : PlanePoly k →ₐ[k] PlanePoly (PlanePoly k) :=
      MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i)
    let liftT : PlanePoly k →ₐ[k] PlanePoly (PlanePoly k) :=
      MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (MvPolynomial.X i))
    let liftX : PlanePoly k →ₐ[k] PlanePoly (PlanePoly k) :=
      MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i)
    have hmap_XT : ∀ (t : Fin 2 → k) (R : PlanePoly k),
        MvPolynomial.map (MvPolynomial.eval t) (liftXT R) = group2ShiftPoly .Ga2 t R := fun t R => by
      induction R using MvPolynomial.induction_on with
      | C c =>
        dsimp only [liftXT]; rw [group2ShiftPoly, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply k (PlanePoly k) (PlanePoly (PlanePoly k))]
        simp only [MvPolynomial.algebraMap_eq]
        rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      | add u v hu hv => rw [group2ShiftPoly, map_add, map_add, map_add, hu, hv]; rfl
      | mul_X u i hu =>
        rw [group2ShiftPoly, map_mul, map_mul, map_mul, hu]; congr 1
        fin_cases i <;> simp [liftXT, group2TransPoly, add_comm]
    have hmap_T : ∀ (t : Fin 2 → k) (R : PlanePoly k),
        MvPolynomial.map (MvPolynomial.eval t) (liftT R) = MvPolynomial.C (MvPolynomial.eval t R) := fun t R => by
      induction R using MvPolynomial.induction_on with
      | C c =>
        dsimp only [liftT]; rw [MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply k (PlanePoly k) (PlanePoly (PlanePoly k))]
        simp only [MvPolynomial.algebraMap_eq]
        rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      | add u v hu hv => simp only [map_add, hu, hv]
      | mul_X u i hu =>
        simp only [map_mul, hu]; congr 1; fin_cases i <;> simp [liftT]
    have hmap_X : ∀ (t : Fin 2 → k) (R : PlanePoly k),
        MvPolynomial.map (MvPolynomial.eval t) (liftX R) = R := fun t R => by
      induction R using MvPolynomial.induction_on with
      | C c =>
        dsimp only [liftX]; rw [MvPolynomial.aeval_C]
        change MvPolynomial.map (MvPolynomial.eval t) (MvPolynomial.C (MvPolynomial.C c)) = MvPolynomial.C c
        rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      | add u v hu hv => simp only [map_add, hu, hv]
      | mul_X u i hu =>
        simp only [map_mul, hu]; congr 1; fin_cases i <;> simp [liftX]
    let A : PlanePoly (PlanePoly k) :=
      liftXT Pg * liftX Qg * liftT Qg -
      liftX Pg * liftT Qg * liftXT Qg -
      liftT Pg * liftX Qg * liftXT Qg
    have hA_deg : ∀ t : Fin 2 → k,
        (MvPolynomial.map (MvPolynomial.eval t) A).totalDegree ≤ Pg.totalDegree + Qg.totalDegree + Qg.totalDegree := fun t => by
      dsimp only [A]
      simp only [map_sub, map_mul, hmap_XT, hmap_T, hmap_X]
      have hPt := totalDegree_group2ShiftPoly_le .Ga2 t Pg
      have hQt := totalDegree_group2ShiftPoly_le .Ga2 t Qg
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hPt le_rfl)) (by simp)))
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl (by simp))) hQt))
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (by simp) le_rfl)) hQt))
    let H_x : (Fin 2 → k) → Set (Fin 2 → k) := fun t => {x | MvPolynomial.eval x Qg ≠ 0 ∧ MvPolynomial.eval (x + t) Qg ≠ 0}
    have hHx : ∀ t ∈ H_q, ∀ F : PlanePoly k, F ≠ 0 → ∃ x ∈ H_x t, MvPolynomial.eval x F ≠ 0 := fun t _ F hF => by
      have hG : Qg * group2ShiftPoly .Ga2 t Qg * F ≠ 0 :=
        mul_ne_zero (mul_ne_zero hQg (group2ShiftPoly_ne_zero .Ga2 (t := t) trivial hQg)) hF
      obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hG
      simp only [map_mul, eval_group2ShiftPoly_Ga2] at hx
      exact ⟨x, ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).1,
                 (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2⟩, (mul_ne_zero_iff.mp hx).2⟩
    have hA_zero : ∀ t : Fin 2 → k, MvPolynomial.map (MvPolynomial.eval t) A = 0 :=
      extend_planePoly_eq_zero_of_dense_param H_x hHx hH_q A _ hA_deg fun t ht x hx => by
        dsimp only [A]
        simp only [map_sub, map_mul, hmap_XT, hmap_T, hmap_X,
          MvPolynomial.eval_C, eval_group2ShiftPoly_Ga2]
        have hdiv := hpb0 t ht x hx.1 hx.2
        rw [div_add_div _ _ hx.1 ht.2, div_eq_div_iff hx.2 (mul_ne_zero hx.1 ht.2)] at hdiv
        linear_combination hdiv
    have hadd_all : ∀ s t : Fin 2 → k,
        MvPolynomial.eval s Qg ≠ 0 → MvPolynomial.eval t Qg ≠ 0 → MvPolynomial.eval (s + t) Qg ≠ 0 →
        MvPolynomial.eval (s + t) Pg / MvPolynomial.eval (s + t) Qg =
        MvPolynomial.eval s Pg / MvPolynomial.eval s Qg + MvPolynomial.eval t Pg / MvPolynomial.eval t Qg := by
      intro s t hs ht hst
      have h0 := congr_arg (MvPolynomial.eval s) (hA_zero t)
      dsimp only [A] at h0
      simp only [map_sub, map_mul, hmap_XT, hmap_T, hmap_X,
        MvPolynomial.eval_C, eval_group2ShiftPoly_Ga2, map_zero] at h0
      have h0' : MvPolynomial.eval (s + t) Pg * (MvPolynomial.eval s Qg * MvPolynomial.eval t Qg) =
          (MvPolynomial.eval s Pg * MvPolynomial.eval t Qg + MvPolynomial.eval t Pg * MvPolynomial.eval s Qg) *
            MvPolynomial.eval (s + t) Qg := by linear_combination h0
      field_simp [ht, hs, hst]
      linear_combination h0'
    obtain ⟨a, b, d, habd⟩ := rat_add_hom_eq_lin g fun P' Q' hQ' hfr w hwQ hw2Q hw12Q => by
      obtain ⟨P0, Q0, hQ0, hP0Q0_eq, hP0Q0_rp⟩ := exists_relPrime_frac g
      obtain ⟨u, huP, huQ⟩ := unit_mul_eq_of_frac_eq hQ0 hQg hP0Q0_rp hPgQg_rp (hP0Q0_eq.symm.trans hg_div)
      have hcr : P' * Q0 = P0 * Q' := by
        have h1 := (div_eq_div_iff (toFunc_ne_zero_iff.mpr hQ') (toFunc_ne_zero_iff.mpr hQ0)).mp (hfr.symm.trans hP0Q0_eq)
        exact toFunc_injective (by rw [toFunc_mul, toFunc_mul]; exact h1)
      have hQ0_dvd : Q0 ∣ Q' := IsRelPrime.dvd_of_dvd_mul_right (fun d hdQ hdP => hP0Q0_rp d hdP hdQ) ⟨P', by linear_combination -hcr⟩
      rcases hQ0_dvd with ⟨c, hcQ'⟩
      have hc_ne : c ≠ 0 := fun h0 => hQ' (by rw [hcQ', h0, mul_zero])
      have hQ'_eq : Q' = Qg * (u : PlanePoly k) * c := by rw [hcQ', huQ, mul_assoc]
      have hP'_eq : P' = Pg * (u : PlanePoly k) * c := by
        by_cases hP0_zero : P0 = 0
        · have hPg0 : Pg = 0 := by
            have h1 := congr_arg (fun x => x * ((u⁻¹ : (PlanePoly k)ˣ) : PlanePoly k)) huP
            simp only [mul_assoc, Units.mul_inv, mul_one, hP0_zero, zero_mul] at h1; exact h1.symm
          have hP'0 : P' = 0 := by
            rw [hP0_zero, zero_mul] at hcr
            exact (mul_eq_zero.mp hcr).resolve_right hQ0
          rw [hP'0, hPg0, zero_mul, zero_mul]
        · have h1 : P' * Q0 = P0 * c * Q0 := by rw [hcr, hcQ']; ring
          rw [mul_right_cancel₀ hQ0 h1, huP, mul_assoc]
      have hfrac_u : ∀ v : Fin 2 → k, MvPolynomial.eval v Q' ≠ 0 →
          MvPolynomial.eval v P' / MvPolynomial.eval v Q' = MvPolynomial.eval v Pg / MvPolynomial.eval v Qg := fun v hv => by
        have hQgv : MvPolynomial.eval v Qg ≠ 0 := fun h0 => hv (by
          rw [hQ'_eq, map_mul, map_mul, h0, zero_mul, zero_mul])
        have hucv : MvPolynomial.eval v ((u : PlanePoly k) * c) ≠ 0 := fun h0 => hv (by
          rw [hQ'_eq, mul_assoc, map_mul, h0, mul_zero])
        rw [hP'_eq, hQ'_eq, mul_assoc Pg, mul_assoc Qg,
          map_mul (MvPolynomial.eval v) Pg, map_mul (MvPolynomial.eval v) Qg,
          mul_div_mul_right _ _ hucv]
      have hQ'_nz : ∀ v : Fin 2 → k, MvPolynomial.eval v Q' ≠ 0 → MvPolynomial.eval v Qg ≠ 0 := fun v hv h0 => hv (by
        rw [hQ'_eq]; simp only [mul_assoc, map_mul, h0, zero_mul])
      have hw12Q' : MvPolynomial.eval (![w 0, w 1] + ![w 2, w 3]) Q' ≠ 0 := by
        simpa [show (![w 0, w 1] + ![w 2, w 3] : Fin 2 → k) = ![w 0 + w 2, w 1 + w 3] by
          ext i; fin_cases i <;> rfl] using hw12Q
      rw [hfrac_u _ hw12Q, hfrac_u _ hwQ, hfrac_u _ hw2Q]
      have hvec : (![w 0, w 1] + ![w 2, w 3] : Fin 2 → k) = ![w 0 + w 2, w 1 + w 3] := by
        ext i; fin_cases i <;> rfl
      simpa [hvec] using hadd_all ![w 0, w 1] ![w 2, w 3]
        (hQ'_nz _ hwQ) (hQ'_nz _ hw2Q) (hQ'_nz _ hw12Q')
    -- Shift back: `ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (ratTuple h j) = g + toFunc (C c0)`
    -- and `ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (toFunc (C a * X 0 + C b * X 1 + C (c0 + d - a * x₀ 0 - b * x₀ 1))) = g + toFunc (C c0)`
    let L_poly : PlanePoly k :=
      MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
      MvPolynomial.C (c0 + d - a * x₀ 0 - b * x₀ 1)
    have hshift_eq : ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (ratTuple h j) =
        ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (toFunc L_poly) := by
      have hL : ratPullback (group2Trans .Ga2 x₀) hdom_x₀ (ratTuple h j) = g + toFunc (MvPolynomial.C c0) := by
        rw [← hx₀j]; dsimp only [g]; ring
      rw [hL, habd, group2Trans_eval_poly .Ga2 x₀ hdom_x₀ L_poly]
      have hsimp : group2ShiftPoly .Ga2 x₀ L_poly =
          MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C (d + c0) := by
        dsimp only [L_poly, group2ShiftPoly]
        simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
          group2TransPoly, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, map_sub]
        rw [mul_add, mul_add]; ring
      rw [hsimp, ← toFunc_add, add_assoc, ← MvPolynomial.C_add]
    have hcomp_id : ratComp (group2Trans .Ga2 x₀) (group2Trans .Ga2 (-x₀))
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := -x₀) trivial)) = planeId k := by
      have hneg : ∀ R : PlanePoly k, toFunc (-R) = -toFunc R := fun R =>
        eq_neg_of_add_eq_zero_left (by rw [← toFunc_add, neg_add_cancel, toFunc_zero])
      apply Prod.ext
      · simp [ratComp, ratPullback_toFunc, group2Trans, planeId, toFunc_add, ← toFunc_C]
        rw [hneg, neg_add_cancel_right]
      · simp [ratComp, ratPullback_toFunc, group2Trans, planeId, toFunc_add, ← toFunc_C]
        rw [hneg, neg_add_cancel_right]
    have hpull_id : ∀ u : PlaneFunc k,
        ratPullback (group2Trans .Ga2 (-x₀))
          (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := -x₀) trivial))
          (ratPullback (group2Trans .Ga2 x₀) hdom_x₀ u) = u := fun u => by
      have hcomp := ratPullback_ratComp hdom_x₀
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := -x₀) trivial)) u
      rw [hcomp]
      have h1 : ratPullback
          (ratComp (group2Trans .Ga2 x₀) (group2Trans .Ga2 (-x₀))
            (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := -x₀) trivial)))
          (jacobian_ratComp_ne_zero
            (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := -x₀) trivial)) hdom_x₀) u =
          ratPullback (planeId k) (jacobian_planeId_ne_zero k) u :=
        ratPullback_congr _ _ hcomp_id u
      rw [h1]
      obtain ⟨P', Q', hQ', href, _⟩ := exists_relPrime_frac u
      rw [href]; change ratPullback (planeId k) (jacobian_planeId_ne_zero k) (ofFrac P' Q') = ofFrac P' Q'
      rw [ratPullback_ofFrac _ _ P' Q' hQ', aevalRat_planeId, aevalRat_planeId, ← ofFrac]
    exact ⟨a, b, c0 + d - a * x₀ 0 - b * x₀ 1, by
      have h1 := congr_arg (ratPullback (group2Trans .Ga2 (-x₀))
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := -x₀) trivial))) hshift_eq
      rw [hpull_id, hpull_id] at h1
      exact h1⟩
  obtain ⟨a₀, b₀, d₀, h0_eq⟩ := hlin 0
  obtain ⟨a₁, b₁, d₁, h1_eq⟩ := hlin 1
  simp only [ratTuple] at h0_eq h1_eq
  have hdet : a₀ * b₁ - b₀ * a₁ ≠ 0 := by
    intro h0det
    apply hh
    unfold jacobian
    change pderivFunc 0 h.1 * pderivFunc 1 h.2 - pderivFunc 1 h.1 * pderivFunc 0 h.2 = 0
    rw [h0_eq, h1_eq]
    simp only [pderivFunc_toFunc]
    simp only [map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, toFunc_add, toFunc_mul, toFunc_C,
      toFunc_one, toFunc_zero]
    have hdiff : toFunc (MvPolynomial.C a₀) * toFunc (MvPolynomial.C b₁) -
        toFunc (MvPolynomial.C b₀) * toFunc (MvPolynomial.C a₁) = 0 := by
      rw [← toFunc_mul, ← toFunc_mul, ← toFunc_sub, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul,
          ← MvPolynomial.C_sub, h0det, map_zero, toFunc_zero]
    simp only [← toFunc_C a₀, ← toFunc_C b₁, ← toFunc_C b₀, ← toFunc_C a₁]
    linear_combination hdiff
  have h_eq : h = ratComp (group2Trans .Ga2 ![d₀, d₁])
      (Group2Endo.ga2 a₀ b₀ a₁ b₁ hdet).toRatMap
      (Group2Endo.ga2 a₀ b₀ a₁ b₁ hdet).jacobian_ne_zero := by
    apply Prod.ext
    · change h.1 = ratPullback (Group2Endo.ga2 a₀ b₀ a₁ b₁ hdet).toRatMap
        (Group2Endo.ga2 a₀ b₀ a₁ b₁ hdet).jacobian_ne_zero (group2Trans .Ga2 ![d₀, d₁]).1
      rw [show (group2Trans .Ga2 ![d₀, d₁]).1 = toFunc (MvPolynomial.X 0 + MvPolynomial.C d₀) from rfl,
          ratPullback_toFunc, h0_eq]
      simp only [Group2Endo.toRatMap, map_add, aevalRat_C, aevalRat_X0, ← toFunc_C, toFunc_add, toFunc_mul]
    · change h.2 = ratPullback (Group2Endo.ga2 a₀ b₀ a₁ b₁ hdet).toRatMap
        (Group2Endo.ga2 a₀ b₀ a₁ b₁ hdet).jacobian_ne_zero (group2Trans .Ga2 ![d₀, d₁]).2
      rw [show (group2Trans .Ga2 ![d₀, d₁]).2 = toFunc (MvPolynomial.X 1 + MvPolynomial.C d₁) from rfl,
          ratPullback_toFunc, h1_eq]
      simp only [Group2Endo.toRatMap, map_add, aevalRat_C, aevalRat_X1, ← toFunc_C, toFunc_add, toFunc_mul]
  exact isGroupTranslateEndo_of_comp (Group2Endo.ga2 a₀ b₀ a₁ b₁ hdet)
    (group2Trans .Ga2 ![d₀, d₁]) (group2Trans_isGroupTranslate .Ga2 trivial) hh h_eq

/-! ### Case 2: `G_m²` open-orbit rigidity -/

private def liftX2Alg {k : Type*} [Field k] : PlanePoly k →ₐ[k] PlanePoly (PlanePoly k) :=
  MvPolynomial.aeval fun i => MvPolynomial.X i

private lemma map_liftX2Alg {k : Type*} [Field k] (t : Fin 2 → k) (R : PlanePoly k) :
    MvPolynomial.map (MvPolynomial.eval t) (liftX2Alg R) = R := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    dsimp only [liftX2Alg]; rw [MvPolynomial.aeval_C]
    rw [IsScalarTower.algebraMap_apply k (PlanePoly k) (PlanePoly (PlanePoly k))]
    simp only [MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.map_C, MvPolynomial.eval_C]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i hu => simp only [map_mul, hu]; congr 1; fin_cases i <;> simp [liftX2Alg]

private lemma toFunc_C_div {k : Type*} [Field k] {a b : k} (hb : b ≠ 0) :
    toFunc (MvPolynomial.C (a / b)) = toFunc (MvPolynomial.C a) / toFunc (MvPolynomial.C b) := by
  have hne : toFunc (MvPolynomial.C b) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hb)
  rw [eq_div_iff hne, ← toFunc_mul]
  congr 1
  have hmul : (MvPolynomial.C (a / b) : PlanePoly k) * MvPolynomial.C b = MvPolynomial.C a := by
    rw [← map_mul, div_mul_cancel₀ a hb]
  exact hmul

private lemma aevalRat_group2Trans_toFunc {k : Type*} [Field k] (ty : Group2Type) (t : Fin 2 → k) (R : PlanePoly k) :
    aevalRat (group2Trans ty t) R = toFunc (MvPolynomial.aeval (group2TransPoly ty t) R) := by
  have hX0 : aevalRat (group2Trans ty t) (MvPolynomial.X 0) =
      toFunc (MvPolynomial.aeval (group2TransPoly ty t) (MvPolynomial.X 0 : PlanePoly k)) := by
    rw [aevalRat_X0]; cases ty <;> exact congr_arg toFunc (by simp [group2TransPoly])
  have hX1 : aevalRat (group2Trans ty t) (MvPolynomial.X 1) =
      toFunc (MvPolynomial.aeval (group2TransPoly ty t) (MvPolynomial.X 1 : PlanePoly k)) := by
    rw [aevalRat_X1]; cases ty <;> exact congr_arg toFunc (by simp [group2TransPoly, mul_comm])
  induction R using MvPolynomial.induction_on with
  | C c =>
    rw [aevalRat_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, toFunc_C]
  | add a b ha hb => simp only [map_add, toFunc_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, toFunc_mul, ha]; congr 1
    fin_cases i
    · exact hX0
    · exact hX1

private lemma hpoly_pderiv0_zero' {k : Type*} [Field k] [CharZero k]
    (R : PlanePoly k) (hR : R ≠ 0) (hdvd : R ∣ MvPolynomial.pderiv 0 R) :
    MvPolynomial.pderiv 0 R = 0 := by
  by_contra hd0
  let e0 : PlanePoly k →ₐ[k] Polynomial (PlanePoly k) :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.C (MvPolynomial.X 1)]
  have he0_d_X : ∀ i : Fin 2, e0 (MvPolynomial.pderiv 0 (MvPolynomial.X i)) = (e0 (MvPolynomial.X i)).derivative := fun i => by
    fin_cases i
    · simp [e0, MvPolynomial.pderiv_X]
    · simp [e0, MvPolynomial.pderiv_X]
  have he0_d : ∀ P : PlanePoly k, e0 (MvPolynomial.pderiv 0 P) = (e0 P).derivative := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [e0]
    | add a b ha hb => rw [map_add, map_add, map_add, Polynomial.derivative_add, ha, hb]
    | mul_X a i ha =>
      have hlb : MvPolynomial.pderiv 0 (a * MvPolynomial.X i) =
          a • MvPolynomial.pderiv 0 (MvPolynomial.X i) + MvPolynomial.X i • MvPolynomial.pderiv 0 a :=
        Derivation.leibniz (MvPolynomial.pderiv 0) a (MvPolynomial.X i)
      have hsmul : ∀ (a b : PlanePoly k), e0 (a • b) = e0 a * e0 b := fun a b => by
        rw [smul_eq_mul, map_mul]
      rw [hlb, map_add, map_mul, Polynomial.derivative_mul, hsmul, hsmul, ha, he0_d_X i, add_comm (e0 a * _), mul_comm (Polynomial.derivative (e0 a))]
  have hev : ∀ P : PlanePoly k, (e0 P).eval (MvPolynomial.X 0) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [e0]
    | add a b ha hb => simp [map_add, Polynomial.eval_add, ha, hb]
    | mul_X a i ha => simp only [map_mul, Polynomial.eval_mul, ha]; congr 1; fin_cases i <;> simp [e0]
  have he0_inj : Function.Injective e0 := fun P Q hPQ => by
    have h := congr_arg (Polynomial.eval (MvPolynomial.X 0)) hPQ
    rwa [hev P, hev Q] at h
  have he0_R : e0 R ≠ 0 := fun h0 => hR (he0_inj (h0.trans (map_zero e0).symm))
  have he0_dvd : e0 R ∣ (e0 R).derivative := by
    rw [← he0_d R]; exact map_dvd e0 hdvd
  obtain ⟨q, hq⟩ := he0_dvd
  have hq0 : q ≠ 0 := fun h => by
    have hd' : (e0 R).derivative = 0 := by rw [hq, h, mul_zero]
    rw [← he0_d R] at hd'
    exact hd0 (he0_inj (hd'.trans (map_zero e0).symm))
  have hdeg := congr_arg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul he0_R hq0] at hdeg
  have hpos : (e0 R).natDegree ≠ 0 := by
    intro h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.derivative_C] at hq
    have hlc : (e0 R).coeff 0 ≠ 0 := by
      have h1 := Polynomial.leadingCoeff_ne_zero.mpr he0_R
      rwa [Polynomial.leadingCoeff, h0] at h1
    exact he0_R (by rw [hC]; exact (mul_eq_zero.mp hq.symm).resolve_right hq0)
  have hlt : (e0 R).derivative.natDegree < (e0 R).natDegree := by
    have hle : (e0 R).derivative.natDegree ≤ (e0 R).natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    by_contra hge
    have heq : (e0 R).derivative.natDegree = (e0 R).natDegree := by omega
    have hd_ne : (e0 R).derivative ≠ 0 := by
      intro h; rw [← he0_d R] at h; exact hd0 (he0_inj (h.trans (map_zero e0).symm))
    have hlc : (e0 R).derivative.coeff (e0 R).natDegree ≠ 0 := by
      have h1 := Polynomial.leadingCoeff_ne_zero.mpr hd_ne
      rwa [Polynomial.leadingCoeff, heq] at h1
    rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul] at hlc
    exact hlc rfl
  omega

set_option maxHeartbeats 800000 in
theorem open_orbit_rigidity_gm2 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    (H : Set (Fin 2 → k))
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (hH_ne : ∀ t ∈ H, t 0 ≠ 0 ∧ t 1 ≠ 0)
    (χ : (Fin 2 → k) → (Fin 2 → k))
    (hχ_ne : ∀ t ∈ H, χ t 0 ≠ 0 ∧ χ t 1 ≠ 0)
    (hequiv : ∀ (t : Fin 2 → k) (ht : t ∈ H),
      ratComp h (group2Trans .Gm2 t) (by exact isGroupTranslate_dom (group2Trans_isGroupTranslate .Gm2 (hH_ne t ht))) =
      ratComp (group2Trans .Gm2 (χ t)) h hh) :
    IsGroupTranslateEndo h := by
  classical
  let one : Fin 2 → k := ![1, 1]
  have hpb : ∀ j : Fin 2, ∀ (t : Fin 2 → k) (ht : t ∈ H),
      ratPullback (group2Trans .Gm2 t) (isGroupTranslate_dom (group2Trans_isGroupTranslate .Gm2 (hH_ne t ht))) (ratTuple h j) =
      toFunc (MvPolynomial.C (χ t j)) * ratTuple h j := fun j t ht => by
    have h1 := equiv_pullback_left hh (hH_ne t ht) (hχ_ne t ht) (hequiv t ht) (toFunc (MvPolynomial.X j))
    rw [ratPullback_toFunc, ratPullback_toFunc] at h1
    fin_cases j
    · change ratPullback (group2Trans .Gm2 t) _ h.1 = toFunc (MvPolynomial.C (χ t 0)) * h.1
      change ratPullback (group2Trans .Gm2 t) _ ((aevalRat h) (MvPolynomial.X 0)) =
        ratPullback h hh (aevalRat (group2Trans .Gm2 (χ t)) (MvPolynomial.X 0)) at h1
      rw [aevalRat_gm2_X0, ratPullback_toFunc, map_mul, aevalRat_C, aevalRat_X0, ← toFunc_C] at h1
      exact h1
    · change ratPullback (group2Trans .Gm2 t) _ h.2 = toFunc (MvPolynomial.C (χ t 1)) * h.2
      change ratPullback (group2Trans .Gm2 t) _ ((aevalRat h) (MvPolynomial.X 1)) =
        ratPullback h hh (aevalRat (group2Trans .Gm2 (χ t)) (MvPolynomial.X 1)) at h1
      rw [aevalRat_gm2_X1, ratPullback_toFunc, map_mul, aevalRat_C, aevalRat_X1, ← toFunc_C] at h1
      exact h1
  have hmon : ∀ j : Fin 2, ∃ (c : k) (m n : ℤ), c ≠ 0 ∧
      ratTuple h j = toFunc (MvPolynomial.C c) * intPowFunc (MvPolynomial.X 0) m * intPowFunc (MvPolynomial.X 1) n := fun j => by
    have hhj : ratTuple h j ≠ 0 := by
      intro h0; apply hh; unfold jacobian
      change pderivFunc 0 h.1 * pderivFunc 1 h.2 - pderivFunc 1 h.1 * pderivFunc 0 h.2 = 0
      fin_cases j
      · rw [show h.1 = 0 from h0, pderivFunc_zero, pderivFunc_zero]; ring
      · rw [show h.2 = 0 from h0, pderivFunc_zero, pderivFunc_zero]; ring
    obtain ⟨P, Q, hQ, hPQ_eq, hPQ_rp⟩ := exists_relPrime_frac (ratTuple h j)
    have hP : P ≠ 0 := fun h0 => hhj (by rw [hPQ_eq, h0, toFunc_zero, zero_div])
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    have hshift1 : ∀ R : PlanePoly k, group2ShiftPoly .Gm2 one R = R := fun R => by
      unfold group2ShiftPoly
      have hf : group2TransPoly .Gm2 one = fun i : Fin 2 => MvPolynomial.X i := by
        ext i; fin_cases i <;> simp [group2TransPoly, one]
      rw [hf]
      have hid : (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i) : PlanePoly k →ₐ[k] PlanePoly k) =
          AlgHom.id k _ := by ext i; simp
      rw [hid, AlgHom.id_apply]
    have hcross : ∀ t ∈ H,
        group2ShiftPoly .Gm2 t P * Q = MvPolynomial.C (χ t j) * P * group2ShiftPoly .Gm2 t Q := fun t ht => by
      have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .Gm2 (hH_ne t ht))
      have h1 := hpb j t ht
      have h1' : toFunc (group2ShiftPoly .Gm2 t P) / toFunc (group2ShiftPoly .Gm2 t Q) =
          toFunc (MvPolynomial.C (χ t j) * P) / toFunc Q := by
        rw [hPQ_eq, map_div₀, group2Trans_eval_poly .Gm2 t hdom P, group2Trans_eval_poly .Gm2 t hdom Q] at h1
        rw [h1, toFunc_mul, mul_div_assoc]
      have h2 := (div_eq_div_iff (toFunc_ne_zero_iff.mpr (group2ShiftPoly_ne_zero .Gm2 (t := t) (hH_ne t ht) hQ)) hQF).mp h1'
      simp only [toFunc_mul] at h2
      rw [← toFunc_mul, ← toFunc_mul, ← toFunc_mul] at h2
      exact toFunc_injective h2
    obtain ⟨a, haH, haQ, haP⟩ := zariski_dense_filter_nonzero hH hQ P hP
    let cP : k := (MvPolynomial.eval a P)⁻¹
    let cQ : k := (MvPolynomial.eval a Q)⁻¹
    let c0 : k := MvPolynomial.eval a P / MvPolynomial.eval a Q
    have hcP_ne : cP ≠ 0 := inv_ne_zero haP
    have hcQ_ne : cQ ≠ 0 := inv_ne_zero haQ
    have hc0_ne : c0 ≠ 0 := div_ne_zero haP haQ
    have hχa_ne : χ a j ≠ 0 := by fin_cases j; exact (hχ_ne a haH).1; exact (hχ_ne a haH).2
    let P₁ : PlanePoly k := MvPolynomial.C cP * group2ShiftPoly .Gm2 a P
    let Q₁ : PlanePoly k := MvPolynomial.C cQ * group2ShiftPoly .Gm2 a Q
    have hQ₁ : Q₁ ≠ 0 := mul_ne_zero (MvPolynomial.C_ne_zero.mpr hcQ_ne)
      (group2ShiftPoly_ne_zero .Gm2 (t := a) (hH_ne a haH) hQ)
    have hsh_a_add : ∀ R S, group2ShiftPoly .Gm2 a (R + S) = group2ShiftPoly .Gm2 a R + group2ShiftPoly .Gm2 a S :=
      fun R S => map_add (MvPolynomial.aeval (group2TransPoly .Gm2 a)) R S
    have hsh_a_mul : ∀ R S, group2ShiftPoly .Gm2 a (R * S) = group2ShiftPoly .Gm2 a R * group2ShiftPoly .Gm2 a S :=
      fun R S => map_mul (MvPolynomial.aeval (group2TransPoly .Gm2 a)) R S
    have hsh_a : ∀ R : PlanePoly k,
        MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) (group2ShiftPoly .Gm2 a R) = R := fun R => by
      induction R using MvPolynomial.induction_on with
      | C c => simp [group2ShiftPoly, MvPolynomial.algebraMap_eq]
      | add u v hu hv =>
        rw [hsh_a_add, map_add, hu, hv]
      | mul_X u i hu =>
        rw [hsh_a_mul, map_mul, hu]
        congr 1
        dsimp only [group2ShiftPoly]
        rw [MvPolynomial.aeval_X]
        fin_cases i
        · simp [group2TransPoly, ← mul_assoc]
          rw [← MvPolynomial.C_mul, mul_inv_cancel₀ (hH_ne a haH).1, map_one]
        · simp [group2TransPoly, ← mul_assoc]
          rw [← MvPolynomial.C_mul, mul_inv_cancel₀ (hH_ne a haH).2, map_one]
    have hP₁Q₁_rp : IsRelPrime P₁ Q₁ := fun d hdP hdQ => by
      have hinv_d : ∀ R : PlanePoly k, d ∣ group2ShiftPoly .Gm2 a R →
          MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) d ∣ R := fun R ⟨q, hq⟩ =>
        ⟨MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) q, by
          rw [← map_mul, ← hq, hsh_a R]⟩
      have hdP' : MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) d ∣ P := by
        rcases hdP with ⟨q, hq⟩
        refine hinv_d P ⟨MvPolynomial.C cP⁻¹ * q, ?_⟩
        have h1 := congr_arg (MvPolynomial.C cP⁻¹ * ·) hq
        dsimp only [P₁] at h1
        simp only [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hcP_ne, map_one, one_mul] at h1
        rw [h1]; ring
      have hdQ' : MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) d ∣ Q := by
        rcases hdQ with ⟨q, hq⟩
        refine hinv_d Q ⟨MvPolynomial.C cQ⁻¹ * q, ?_⟩
        have h1 := congr_arg (MvPolynomial.C cQ⁻¹ * ·) hq
        dsimp only [Q₁] at h1
        simp only [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hcQ_ne, map_one, one_mul] at h1
        rw [h1]; ring
      have hu : IsUnit (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) d) :=
        hPQ_rp _ hdP' hdQ'
      have hinv_a : ∀ R : PlanePoly k,
          MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i) * MvPolynomial.X i)
            (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) R) = R := fun R => by
        rw [← AlgHom.comp_apply]
        have h : (MvPolynomial.aeval (R := k) (fun i : Fin 2 => MvPolynomial.C (a i) * MvPolynomial.X i)).comp
            (MvPolynomial.aeval (R := k) (fun i : Fin 2 => MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i)) = AlgHom.id k _ := by
          apply MvPolynomial.algHom_ext; intro i
          have hai : a i ≠ 0 := by fin_cases i; exact (hH_ne a haH).1; exact (hH_ne a haH).2
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
            ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hai, map_one, one_mul]
        rw [h]; rfl
      rw [← hinv_a d]; exact hu.map (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i) * MvPolynomial.X i)).toRingHom
    have hf₁_eq : toFunc P₁ / toFunc Q₁ = toFunc (MvPolynomial.C (χ a j / c0)) * ratTuple h j := by
      have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .Gm2 (hH_ne a haH))
      have h1 := hpb j a haH
      rw [hPQ_eq, map_div₀, group2Trans_eval_poly .Gm2 a hdom P, group2Trans_eval_poly .Gm2 a hdom Q] at h1
      have hcPF : toFunc (MvPolynomial.C cP) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hcP_ne)
      have hcQF : toFunc (MvPolynomial.C cQ) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hcQ_ne)
      have hfrac : toFunc P₁ / toFunc Q₁ =
          (toFunc (MvPolynomial.C cP) / toFunc (MvPolynomial.C cQ)) *
            (toFunc (group2ShiftPoly .Gm2 a P) / toFunc (group2ShiftPoly .Gm2 a Q)) := by
        dsimp only [P₁, Q₁]; rw [toFunc_mul, toFunc_mul, div_mul_div_comm]
      rw [hfrac, h1]
      have hc_eq : (toFunc (MvPolynomial.C cP) / toFunc (MvPolynomial.C cQ)) * toFunc (MvPolynomial.C (χ a j)) =
          toFunc (MvPolynomial.C (χ a j / c0)) := by
        rw [div_mul_eq_mul_div, ← toFunc_mul, ← MvPolynomial.C_mul]
        apply mul_right_cancel₀ hcQF
        rw [div_mul_cancel₀ _ hcQF, ← toFunc_mul, ← MvPolynomial.C_mul]
        congr 1; dsimp only [cP, cQ, c0]; field_simp [haP, haQ]
      rw [← mul_assoc, hc_eq, hPQ_eq]
    have hf₁_ne : toFunc P₁ / toFunc Q₁ ≠ 0 := by
      rw [hf₁_eq]
      exact mul_ne_zero (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr (div_ne_zero hχa_ne hc0_ne))) hhj
    have hshift_comm : ∀ (t u : Fin 2 → k) (R : PlanePoly k),
        group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 u R) = group2ShiftPoly .Gm2 u (group2ShiftPoly .Gm2 t R) := fun t u R => by
      induction R using MvPolynomial.induction_on with
      | C c => simp [group2ShiftPoly, MvPolynomial.algebraMap_eq]
      | add p q hp hq =>
        have ht1 : group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 u (p + q)) =
            group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 u p) + group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 u q) := by
          simp only [group2ShiftPoly, map_add]
        have hu1 : group2ShiftPoly .Gm2 u (group2ShiftPoly .Gm2 t (p + q)) =
            group2ShiftPoly .Gm2 u (group2ShiftPoly .Gm2 t p) + group2ShiftPoly .Gm2 u (group2ShiftPoly .Gm2 t q) := by
          simp only [group2ShiftPoly, map_add]
        rw [ht1, hu1, hp, hq]
      | mul_X p i hp =>
        have hu_m : group2ShiftPoly .Gm2 u (p * MvPolynomial.X i) =
            group2ShiftPoly .Gm2 u p * group2TransPoly .Gm2 u i := by
          dsimp only [group2ShiftPoly]; rw [map_mul, MvPolynomial.aeval_X]
        have ht_m : group2ShiftPoly .Gm2 t (p * MvPolynomial.X i) =
            group2ShiftPoly .Gm2 t p * group2TransPoly .Gm2 t i := by
          dsimp only [group2ShiftPoly]; rw [map_mul, MvPolynomial.aeval_X]
        have htu_m : group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 u p * group2TransPoly .Gm2 u i) =
            group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 u p) * group2ShiftPoly .Gm2 t (group2TransPoly .Gm2 u i) :=
          map_mul (MvPolynomial.aeval (group2TransPoly .Gm2 t)) _ _
        have hut_m : group2ShiftPoly .Gm2 u (group2ShiftPoly .Gm2 t p * group2TransPoly .Gm2 t i) =
            group2ShiftPoly .Gm2 u (group2ShiftPoly .Gm2 t p) * group2ShiftPoly .Gm2 u (group2TransPoly .Gm2 t i) :=
          map_mul (MvPolynomial.aeval (group2TransPoly .Gm2 u)) _ _
        rw [hu_m, htu_m, ht_m, hut_m, hp]; congr 1
        have hX : ∀ (v w : Fin 2 → k) (idx : Fin 2),
            group2ShiftPoly .Gm2 v (group2TransPoly .Gm2 w idx) =
              group2ShiftPoly .Gm2 w (group2TransPoly .Gm2 v idx) := fun v w idx => by
          dsimp only [group2ShiftPoly]
          fin_cases idx <;> simp [group2TransPoly, mul_left_comm, mul_comm]
        exact hX t u i
    have hcross₁ : ∀ t ∈ H,
        group2ShiftPoly .Gm2 t P₁ * Q₁ = MvPolynomial.C (χ t j) * P₁ * group2ShiftPoly .Gm2 t Q₁ := fun t ht => by
      have h1' : group2ShiftPoly .Gm2 a (group2ShiftPoly .Gm2 t P) * group2ShiftPoly .Gm2 a Q =
          MvPolynomial.C (χ t j) * group2ShiftPoly .Gm2 a P * group2ShiftPoly .Gm2 a (group2ShiftPoly .Gm2 t Q) := by
        have h0 := congr_arg (MvPolynomial.aeval (group2TransPoly .Gm2 a)) (hcross t ht)
        simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h0
        exact h0
      have h1P := hshift_comm t a P
      have h1Q := hshift_comm t a Q
      have hP1_sh : group2ShiftPoly .Gm2 t P₁ =
          MvPolynomial.C cP * group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 a P) := by
        dsimp only [P₁, group2ShiftPoly]; rw [map_mul]; simp [MvPolynomial.algebraMap_eq]
      have hQ1_sh : group2ShiftPoly .Gm2 t Q₁ =
          MvPolynomial.C cQ * group2ShiftPoly .Gm2 t (group2ShiftPoly .Gm2 a Q) := by
        dsimp only [Q₁, group2ShiftPoly]; rw [map_mul]; simp [MvPolynomial.algebraMap_eq]
      have hring : ∀ (C_P C_Q C_χ U1 U2 V1 V2 : PlanePoly k),
          U1 * V1 = C_χ * U2 * V2 →
          C_P * U1 * (C_Q * V1) = C_χ * (C_P * U2) * (C_Q * V2) := fun C_P C_Q C_χ U1 U2 V1 V2 h => by
        calc C_P * U1 * (C_Q * V1)
            = C_P * C_Q * (U1 * V1) := by ring
          _ = C_P * C_Q * (C_χ * U2 * V2) := by rw [h]
          _ = C_χ * (C_P * U2) * (C_Q * V2) := by ring
      rw [hP1_sh, hQ1_sh]
      dsimp only [P₁, Q₁]
      rw [h1P, h1Q]
      exact hring (MvPolynomial.C cP) (MvPolynomial.C cQ) (MvPolynomial.C (χ t j)) _ _ _ _ h1'
    have hQ₁_one : MvPolynomial.eval one Q₁ = 1 := by
      dsimp only [Q₁]
      rw [map_mul, MvPolynomial.eval_C, eval_group2ShiftPoly_Gm2]
      have h1a : group2Mul .Gm2 one a = a := by ext i; fin_cases i <;> simp [group2Mul, one]
      rw [h1a]; exact inv_mul_cancel₀ haQ
    have hP₁_one : MvPolynomial.eval one P₁ = 1 := by
      dsimp only [P₁]
      rw [map_mul, MvPolynomial.eval_C, eval_group2ShiftPoly_Gm2]
      have h1a : group2Mul .Gm2 one a = a := by ext i; fin_cases i <;> simp [group2Mul, one]
      rw [h1a]; exact inv_mul_cancel₀ haP
    have hχ_eq₁ : ∀ t ∈ H, MvPolynomial.eval t Q₁ ≠ 0 →
        MvPolynomial.eval t P₁ / MvPolynomial.eval t Q₁ = χ t j := fun t ht htQ₁ => by
      have h1 := congr_arg (MvPolynomial.eval one) (hcross₁ t ht)
      have h1t : group2Mul .Gm2 one t = t := by ext i; fin_cases i <;> simp [group2Mul, one]
      simp only [map_mul, MvPolynomial.eval_C, eval_group2ShiftPoly_Gm2, h1t, hP₁_one, hQ₁_one,
        mul_one] at h1
      rw [div_eq_iff htQ₁]
      exact h1
    let Pt : PlanePoly k := P₁
    have hQ₁F : toFunc Q₁ ≠ 0 := toFunc_ne_zero_iff.mpr hQ₁
    let H' : Set (Fin 2 → k) := {t ∈ H | MvPolynomial.eval t Q₁ ≠ 0}
    have hH' : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H', MvPolynomial.eval t F ≠ 0 := fun F hF => by
      obtain ⟨t, ht, hQt, hFt⟩ := zariski_dense_filter_nonzero hH hQ₁ F hF
      exact ⟨t, ⟨ht, hQt⟩, hFt⟩
    let H_x : (Fin 2 → k) → Set (Fin 2 → k) := fun t =>
      {x | MvPolynomial.eval x Q₁ ≠ 0 ∧ MvPolynomial.eval (group2Mul .Gm2 x t) Q₁ ≠ 0}
    have hHx : ∀ t ∈ H', ∀ F : PlanePoly k, F ≠ 0 → ∃ x ∈ H_x t, MvPolynomial.eval x F ≠ 0 := fun t ht F hF => by
      have hG : Q₁ * group2ShiftPoly .Gm2 t Q₁ * F ≠ 0 :=
        mul_ne_zero (mul_ne_zero hQ₁ (group2ShiftPoly_ne_zero .Gm2 (t := t) (hH_ne t ht.1) hQ₁)) hF
      obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hG
      simp only [map_mul, eval_group2ShiftPoly_Gm2] at hx
      exact ⟨x, ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).1,
                 (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2⟩, (mul_ne_zero_iff.mp hx).2⟩
    let A : PlanePoly (PlanePoly k) :=
      group2ShiftPoly_poly .Gm2 Pt * liftX2Alg Q₁ * MvPolynomial.C Q₁ -
      liftX2Alg Pt * MvPolynomial.C Pt * group2ShiftPoly_poly .Gm2 Q₁
    have hA_deg : ∀ s : Fin 2 → k,
        (MvPolynomial.map (MvPolynomial.eval s) A).totalDegree ≤ Pt.totalDegree + Q₁.totalDegree := fun s => by
      dsimp only [A]
      simp only [map_sub, map_mul, map_liftX2Alg, MvPolynomial.map_C, map_eval_group2ShiftPoly_poly]
      have hPt_deg := totalDegree_group2ShiftPoly_le .Gm2 s Pt
      have hQt_deg := totalDegree_group2ShiftPoly_le .Gm2 s Q₁
      have hCQ : (MvPolynomial.C (MvPolynomial.eval s Q₁) : PlanePoly k).totalDegree = 0 := MvPolynomial.totalDegree_C _
      have hCP : (MvPolynomial.C (MvPolynomial.eval s Pt) : PlanePoly k).totalDegree = 0 := MvPolynomial.totalDegree_C _
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans
            (by rw [hCQ, add_zero]; exact Nat.add_le_add_right hPt_deg _))
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans
            (by rw [hCP, add_zero]; exact Nat.add_le_add_left hQt_deg _))
    have hA_zero : ∀ s : Fin 2 → k, MvPolynomial.map (MvPolynomial.eval s) A = 0 :=
      extend_planePoly_eq_zero_of_dense_param (fun _ => Set.univ)
        (fun _ _ _ hF => let ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hF; ⟨x, Set.mem_univ x, hx⟩)
        hH' A (Pt.totalDegree + Q₁.totalDegree) hA_deg fun s hs x _ => by
        dsimp only [A]
        simp only [map_sub, map_mul, map_liftX2Alg, MvPolynomial.map_C, MvPolynomial.eval_C,
          map_eval_group2ShiftPoly_poly, eval_group2ShiftPoly_Gm2]
        have h1 := hcross₁ s hs.1
        have h1ev := congr_arg (MvPolynomial.eval x) h1
        simp only [map_mul, MvPolynomial.eval_C, eval_group2ShiftPoly_Gm2] at h1ev
        have hPQ_s : MvPolynomial.eval s P₁ = MvPolynomial.eval s Q₁ * χ s j := by
          have h := hχ_eq₁ s hs.1 hs.2
          rw [div_eq_iff hs.2] at h
          simpa [mul_comm] using h
        dsimp only [Pt]
        linear_combination MvPolynomial.eval s Q₁ * h1ev -
          MvPolynomial.eval x P₁ * MvPolynomial.eval (group2Mul .Gm2 x s) Q₁ * hPQ_s
    have hsh : ∀ (t : Fin 2 → k) (R : PlanePoly k), group2ShiftPoly .Gm2 t R =
        MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) R := fun t R => by
      have hadd_s : ∀ a b, group2ShiftPoly .Gm2 t (a + b) =
          group2ShiftPoly .Gm2 t a + group2ShiftPoly .Gm2 t b := fun a b => map_add _ a b
      have hmul_s : ∀ a b, group2ShiftPoly .Gm2 t (a * b) =
          group2ShiftPoly .Gm2 t a * group2ShiftPoly .Gm2 t b := fun a b => map_mul _ a b
      induction R using MvPolynomial.induction_on with
      | C c => simp [group2ShiftPoly, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [hadd_s, map_add, ha, hb]
      | mul_X a i ha =>
        rw [hmul_s, map_mul, ha]; congr 1
        dsimp only [group2ShiftPoly]; rw [MvPolynomial.aeval_X]
        fin_cases i <;> simp [group2TransPoly, mul_comm]
    have hsh_inv : ∀ (t : Fin 2 → k) (ht0 : t 0 ≠ 0) (ht1 : t 1 ≠ 0) (R : PlanePoly k),
        MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (t i)⁻¹ * MvPolynomial.X i) (group2ShiftPoly .Gm2 t R) = R := fun t ht0 ht1 R => by
      have hadd_s : ∀ a b, group2ShiftPoly .Gm2 t (a + b) =
          group2ShiftPoly .Gm2 t a + group2ShiftPoly .Gm2 t b := fun a b => map_add _ a b
      have hmul_s : ∀ a b, group2ShiftPoly .Gm2 t (a * b) =
          group2ShiftPoly .Gm2 t a * group2ShiftPoly .Gm2 t b := fun a b => map_mul _ a b
      induction R using MvPolynomial.induction_on with
      | C c => simp [group2ShiftPoly, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [hadd_s, map_add, ha, hb]
      | mul_X a i ha =>
        rw [hmul_s, map_mul, ha]; congr 1
        dsimp only [group2ShiftPoly]; rw [MvPolynomial.aeval_X]
        fin_cases i
        · simp [group2TransPoly, ← mul_assoc]
          rw [← MvPolynomial.C_mul, mul_inv_cancel₀ ht0, map_one]
        · simp [group2TransPoly, ← mul_assoc]
          rw [← MvPolynomial.C_mul, mul_inv_cancel₀ ht1, map_one]
    have hmul_hom : ∀ t : Fin 2 → k, t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q₁ ≠ 0 →
        toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Pt) /
          toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Q₁) =
        toFunc Pt / toFunc Q₁ * toFunc (MvPolynomial.C (MvPolynomial.eval t Pt / MvPolynomial.eval t Q₁)) := by
      intro t ht0 ht1 htQ
      have h0 := congr_arg toFunc (hA_zero t)
      dsimp only [A] at h0
      simp only [map_sub, map_mul, map_liftX2Alg, MvPolynomial.map_C,
        map_eval_group2ShiftPoly_poly, toFunc_sub, toFunc_mul, toFunc_zero] at h0
      have h0' : toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Pt) *
          toFunc Q₁ * toFunc (MvPolynomial.C (MvPolynomial.eval t Q₁)) =
          toFunc Pt * toFunc (MvPolynomial.C (MvPolynomial.eval t Pt)) *
            toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Q₁) := by
        rw [← hsh t Pt, ← hsh t Q₁]; linear_combination h0
      have haeval_Q : toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Q₁) ≠ 0 := by
        rw [← hsh t Q₁]; exact toFunc_ne_zero_iff.mpr (group2ShiftPoly_ne_zero .Gm2 (t := t) ⟨ht0, ht1⟩ hQ₁)
      have hCtQ_ne : toFunc (MvPolynomial.C (MvPolynomial.eval t Q₁)) ≠ 0 :=
        toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr htQ)
      have hdiv : toFunc (MvPolynomial.C (MvPolynomial.eval t Pt)) =
          toFunc (MvPolynomial.C (MvPolynomial.eval t Pt / MvPolynomial.eval t Q₁)) *
            toFunc (MvPolynomial.C (MvPolynomial.eval t Q₁)) := by
        rw [← toFunc_mul, ← MvPolynomial.C_mul, div_mul_cancel₀ _ htQ]
      rw [← mul_div_right_comm, div_eq_div_iff haeval_Q hQ₁F]
      apply mul_right_cancel₀ hCtQ_ne
      rw [hdiv] at h0'
      linear_combination h0'
    obtain ⟨c, k₀, k₁, hck⟩ := rat_mul_hom_eq_monom (toFunc Pt / toFunc Q₁)
      fun P' Q' hQ' hP'Q'_rp hfrac t ht0 ht1 htQ' => by
      obtain ⟨u, huP, huQ⟩ := unit_mul_eq_of_frac_eq hQ' hQ₁ hP'Q'_rp hP₁Q₁_rp (hfrac.symm.trans rfl)
      have hu_ne : MvPolynomial.eval t (u : PlanePoly k) ≠ 0 := by
        intro h0
        have h1 : MvPolynomial.eval t (u : PlanePoly k) * MvPolynomial.eval t ((u⁻¹ : (PlanePoly k)ˣ) : PlanePoly k) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [h0, zero_mul] at h1; exact zero_ne_one h1
      have htQ : MvPolynomial.eval t Q₁ ≠ 0 := fun h0 => htQ' (by rw [huQ, map_mul, h0, zero_mul])
      have hsu_ne : toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) (u : PlanePoly k)) ≠ 0 := by
        rw [← hsh t]
        intro h0
        have h1 := congr_arg (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (t i)⁻¹ * MvPolynomial.X i))
          (toFunc_injective (h0.trans toFunc_zero.symm))
        rw [hsh_inv t ht0 ht1 (u : PlanePoly k), map_zero] at h1
        exact u.ne_zero h1
      have huP' : P' = Pt * (u : PlanePoly k) := huP
      have huQ' : Q' = Q₁ * (u : PlanePoly k) := huQ
      have hdiv_eq : toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) P') /
            toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Q') =
          toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Pt) /
            toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Q₁) := by
        rw [huP', huQ']; simp only [map_mul, toFunc_mul, mul_div_mul_right _ _ hsu_ne]
      have hq_eq : MvPolynomial.eval t P' / MvPolynomial.eval t Q' =
          MvPolynomial.eval t Pt / MvPolynomial.eval t Q₁ := by
        rw [huP', huQ']; simp only [map_mul, mul_div_mul_right _ _ hu_ne]
      rw [hdiv_eq, hmul_hom t ht0 ht1 htQ, hq_eq]
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hf₁_ne; change toFunc Pt / toFunc Q₁ = 0
      rw [hck, hc0, map_zero, toFunc_zero, zero_mul, zero_mul]
    let c' : k := (c0 / χ a j) * c
    have hc'_ne : c' ≠ 0 := mul_ne_zero (div_ne_zero hc0_ne hχa_ne) hc_ne
    refine ⟨c', k₀, k₁, hc'_ne, ?_⟩
    have hmul_back : toFunc (MvPolynomial.C (c0 / χ a j)) * (toFunc P₁ / toFunc Q₁) = ratTuple h j := by
      rw [hf₁_eq, ← mul_assoc, ← toFunc_mul, ← MvPolynomial.C_mul]
      have h1 : c0 / χ a j * (χ a j / c0) = 1 := by field_simp [hc0_ne, hχa_ne]
      rw [h1, map_one, toFunc_one, one_mul]
    change ratTuple h j = toFunc (MvPolynomial.C c') * intPowFunc (MvPolynomial.X 0) k₀ * intPowFunc (MvPolynomial.X 1) k₁
    rw [← hmul_back, hck, ← mul_assoc, ← mul_assoc, ← toFunc_mul, ← MvPolynomial.C_mul]
  obtain ⟨c₀, m, n, hc₀, h0_eq⟩ := hmon 0
  obtain ⟨c₁, p, q, hc₁, h1_eq⟩ := hmon 1
  have hdet : m * q - n * p ≠ 0 := by
    intro hd0
    apply hh
    unfold jacobian
    simp only [ratTuple] at h0_eq h1_eq
    change pderivFunc 0 h.1 * pderivFunc 1 h.2 - pderivFunc 1 h.1 * pderivFunc 0 h.2 = 0
    rw [h0_eq, h1_eq]
    simp only [pderivFunc_mul, pderivFunc_const, pderivFunc_intPowFunc_X,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    have hX0m : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (m - 1) * toFunc (MvPolynomial.X (0 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) m := by
      have hm := intPowFunc_add (MvPolynomial.X_ne_zero (R := k) 0) (m - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hm; exact hm.symm
    have hX0p : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (p - 1) * toFunc (MvPolynomial.X (0 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) p := by
      have hp := intPowFunc_add (MvPolynomial.X_ne_zero (R := k) 0) (p - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hp; exact hp.symm
    have hX1n : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) (n - 1) * toFunc (MvPolynomial.X (1 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) n := by
      have hn := intPowFunc_add (MvPolynomial.X_ne_zero (R := k) 1) (n - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hn; exact hn.symm
    have hX1q : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) (q - 1) * toFunc (MvPolynomial.X (1 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) q := by
      have hq := intPowFunc_add (MvPolynomial.X_ne_zero (R := k) 1) (q - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hq; exact hq.symm
    let F : PlaneFunc k := intPowFunc (k := k) (MvPolynomial.X 0) (m - 1) * intPowFunc (k := k) (MvPolynomial.X 0) (p - 1) *
      intPowFunc (k := k) (MvPolynomial.X 1) (n - 1) * intPowFunc (k := k) (MvPolynomial.X 1) (q - 1) *
      toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1)
    have hmulL1 : toFunc (MvPolynomial.C c₀) * ((m : PlaneFunc k) * intPowFunc (k := k) (MvPolynomial.X 0) (m - 1) * intPowFunc (k := k) (MvPolynomial.X 1) n) *
          (toFunc (MvPolynomial.C c₁) * ((q : PlaneFunc k) * intPowFunc (k := k) (MvPolynomial.X 0) p * intPowFunc (k := k) (MvPolynomial.X 1) (q - 1))) =
        toFunc (MvPolynomial.C c₀) * toFunc (MvPolynomial.C c₁) * ((m * q : ℤ) : PlaneFunc k) * F := by
      dsimp only [F]
      have hrhs : intPowFunc (k := k) (MvPolynomial.X 0) (m - 1) * intPowFunc (k := k) (MvPolynomial.X 0) (p - 1) *
            intPowFunc (k := k) (MvPolynomial.X 1) (n - 1) * intPowFunc (k := k) (MvPolynomial.X 1) (q - 1) *
            toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1) =
          intPowFunc (k := k) (MvPolynomial.X 0) (m - 1) * intPowFunc (k := k) (MvPolynomial.X 1) n *
            intPowFunc (k := k) (MvPolynomial.X 0) p * intPowFunc (k := k) (MvPolynomial.X 1) (q - 1) := by
        rw [← hX0p, ← hX1n]; ring
      rw [hrhs]; push_cast; ring
    have hmulL2 : toFunc (MvPolynomial.C c₀) * ((n : PlaneFunc k) * intPowFunc (MvPolynomial.X 0) m * intPowFunc (MvPolynomial.X 1) (n - 1)) *
          (toFunc (MvPolynomial.C c₁) * ((p : PlaneFunc k) * intPowFunc (MvPolynomial.X 0) (p - 1) * intPowFunc (MvPolynomial.X 1) q)) =
        toFunc (MvPolynomial.C c₀) * toFunc (MvPolynomial.C c₁) * ((n * p : ℤ) : PlaneFunc k) * F := by
      dsimp only [F]
      have hrhs : intPowFunc (k := k) (MvPolynomial.X 0) (m - 1) * intPowFunc (k := k) (MvPolynomial.X 0) (p - 1) *
            intPowFunc (k := k) (MvPolynomial.X 1) (n - 1) * intPowFunc (k := k) (MvPolynomial.X 1) (q - 1) *
            toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1) =
          intPowFunc (k := k) (MvPolynomial.X 0) m * intPowFunc (k := k) (MvPolynomial.X 1) (n - 1) *
            intPowFunc (k := k) (MvPolynomial.X 0) (p - 1) * intPowFunc (k := k) (MvPolynomial.X 1) q := by
        rw [← hX0m, ← hX1q]; ring
      rw [hrhs]; push_cast; ring
    have hsub : ((m * q : ℤ) : PlaneFunc k) = ((n * p : ℤ) : PlaneFunc k) := by exact_mod_cast sub_eq_zero.mp hd0
    linear_combination hmulL1 - hmulL2 + toFunc (MvPolynomial.C c₀) * toFunc (MvPolynomial.C c₁) * F * hsub
  exact isGroupTranslateEndo_of_endo (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet) hh (Prod.ext h0_eq h1_eq)

/-! ### Case 3: `G_a × G_m` open-orbit rigidity -/

private lemma eval_aeval_line {k : Type*} [Field k] (f : Fin 2 → Polynomial k) (y : k) (R : PlanePoly k) :
    (MvPolynomial.aeval f R).eval y = MvPolynomial.eval (fun i => (f i).eval y) R := by
  have h : (Polynomial.evalRingHom y).comp (MvPolynomial.aeval (R := k) f).toRingHom =
      MvPolynomial.eval (fun i => (f i).eval y) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [Polynomial.algebraMap_eq]
    · intro i; simp [MvPolynomial.aeval_X]
  exact RingHom.congr_fun h R

set_option maxHeartbeats 800000 in
theorem open_orbit_rigidity_gagm {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    (H : Set (Fin 2 → k))
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (hH_ne : ∀ t ∈ H, t 1 ≠ 0)
    (hH_mul : ∀ s ∈ H, ∀ t ∈ H, group2Mul .GaGm s t ∈ H)
    (χ : (Fin 2 → k) → (Fin 2 → k))
    (hχ_ne : ∀ t ∈ H, χ t 1 ≠ 0)
    (hequiv : ∀ (t : Fin 2 → k) (ht : t ∈ H),
      ratComp h (group2Trans .GaGm t) (by exact isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))) =
      ratComp (group2Trans .GaGm (χ t)) h hh) :
    IsGroupTranslateEndo h := by
  classical
  let H₁ : Set k := {s : k | ∃ t : k, ![t, s] ∈ H}
  have hH₁_inf : H₁.Infinite := infinite_proj1_of_zariski_dense hH
  have hH₁_ne : ∀ s ∈ H₁, s ≠ 0 := fun s ⟨t, ht⟩ => hH_ne ![t, s] ht
  have hpb : ∀ j : Fin 2, ∀ (t : Fin 2 → k) (ht : t ∈ H),
      ratPullback (group2Trans .GaGm t) (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))) (ratTuple h j) =
      if j = 0 then ratTuple h j + toFunc (MvPolynomial.C (χ t 0))
      else toFunc (MvPolynomial.C (χ t 1)) * ratTuple h j := fun j t ht => by
    have h1 := equiv_pullback_left hh (hH_ne t ht) (hχ_ne t ht) (hequiv t ht) (toFunc (MvPolynomial.X j))
    rw [ratPullback_toFunc, ratPullback_toFunc] at h1
    fin_cases j
    · change ratPullback (group2Trans .GaGm t) _ h.1 = h.1 + toFunc (MvPolynomial.C (χ t 0))
      change ratPullback (group2Trans .GaGm t) _ ((aevalRat h) (MvPolynomial.X 0)) =
        ratPullback h hh (aevalRat (group2Trans .GaGm (χ t)) (MvPolynomial.X 0)) at h1
      rw [aevalRat_gagm_X0, ratPullback_toFunc, map_add, aevalRat_X0, aevalRat_C, ← toFunc_C] at h1
      exact h1
    · change ratPullback (group2Trans .GaGm t) _ h.2 = toFunc (MvPolynomial.C (χ t 1)) * h.2
      change ratPullback (group2Trans .GaGm t) _ ((aevalRat h) (MvPolynomial.X 1)) =
        ratPullback h hh (aevalRat (group2Trans .GaGm (χ t)) (MvPolynomial.X 1)) at h1
      rw [aevalRat_gagm_X1, ratPullback_toFunc, map_mul, aevalRat_C, aevalRat_X1, ← toFunc_C] at h1
      exact h1
  have hχ_0 : ∀ s ∈ H, ∀ t ∈ H, χ (group2Mul .GaGm s t) 0 = χ s 0 + χ t 0 := fun s hs t ht => by
    have hdom_s := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne s hs))
    have hdom_t := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))
    have hdom_st := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne _ (hH_mul s hs t ht)))
    have h1 := hpb 0 (group2Mul .GaGm s t) (hH_mul s hs t ht)
    have h2 : ratPullback (group2Trans .GaGm (group2Mul .GaGm s t)) hdom_st (ratTuple h 0) =
        ratPullback (group2Trans .GaGm s) hdom_s (ratPullback (group2Trans .GaGm t) hdom_t (ratTuple h 0)) := by
      have hcomp := group2Trans_mul_eq .GaGm (hH_ne s hs) (hH_ne t ht)
      calc ratPullback (group2Trans .GaGm (group2Mul .GaGm s t)) hdom_st (ratTuple h 0)
          = ratPullback (ratComp (group2Trans .GaGm t) (group2Trans .GaGm s) hdom_s)
              (jacobian_ratComp_ne_zero hdom_s hdom_t) (ratTuple h 0) :=
            ratPullback_congr hdom_st (jacobian_ratComp_ne_zero hdom_s hdom_t) hcomp.symm (ratTuple h 0)
        _ = ratPullback (group2Trans .GaGm s) hdom_s (ratPullback (group2Trans .GaGm t) hdom_t (ratTuple h 0)) :=
            (ratPullback_ratComp hdom_t hdom_s (ratTuple h 0)).symm
    simp only [↓reduceIte] at h1
    rw [hpb 0 t ht] at h2
    simp only [↓reduceIte, map_add] at h2
    rw [hpb 0 s hs] at h2
    simp only [↓reduceIte] at h2
    have h3 : toFunc (MvPolynomial.C (χ (group2Mul .GaGm s t) 0)) = toFunc (MvPolynomial.C (χ s 0 + χ t 0)) := by
      rw [map_add, toFunc_add]
      linear_combination h1.symm.trans (h2.trans (by rw [ratPullback_C_eq]))
    have hC_inj : ∀ a b : k, toFunc (MvPolynomial.C a) = toFunc (MvPolynomial.C b) → a = b := fun a b hab => by
      have h := congr_arg (aevalRat (toFunc (MvPolynomial.X (0 : Fin 2)), toFunc (MvPolynomial.X (1 : Fin 2))))
        (toFunc_injective hab)
      simpa [aevalRat_C] using h
    exact hC_inj _ _ h3
  have hh1 : ratTuple h 1 ≠ 0 := fun h0 => by
    have h2 : h.2 = 0 := h0
    apply hh; unfold jacobian
    change pderivFunc 0 h.1 * pderivFunc 1 h.2 - pderivFunc 1 h.1 * pderivFunc 0 h.2 = 0
    rw [h2, pderivFunc_zero, pderivFunc_zero]; ring
  have hχ_1 : ∀ s ∈ H, ∀ t ∈ H, χ (group2Mul .GaGm s t) 1 = χ s 1 * χ t 1 := fun s hs t ht => by
    have hdom_s := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne s hs))
    have hdom_t := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))
    have hdom_st := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne _ (hH_mul s hs t ht)))
    have h1 := hpb 1 (group2Mul .GaGm s t) (hH_mul s hs t ht)
    have h2 : ratPullback (group2Trans .GaGm (group2Mul .GaGm s t)) hdom_st (ratTuple h 1) =
        ratPullback (group2Trans .GaGm s) hdom_s (ratPullback (group2Trans .GaGm t) hdom_t (ratTuple h 1)) := by
      have hcomp := group2Trans_mul_eq .GaGm (hH_ne s hs) (hH_ne t ht)
      calc ratPullback (group2Trans .GaGm (group2Mul .GaGm s t)) hdom_st (ratTuple h 1)
          = ratPullback (ratComp (group2Trans .GaGm t) (group2Trans .GaGm s) hdom_s)
              (jacobian_ratComp_ne_zero hdom_s hdom_t) (ratTuple h 1) :=
            ratPullback_congr hdom_st (jacobian_ratComp_ne_zero hdom_s hdom_t) hcomp.symm (ratTuple h 1)
        _ = ratPullback (group2Trans .GaGm s) hdom_s (ratPullback (group2Trans .GaGm t) hdom_t (ratTuple h 1)) :=
            (ratPullback_ratComp hdom_t hdom_s (ratTuple h 1)).symm
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
    rw [hpb 1 t ht] at h2
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h2
    rw [map_mul, ratPullback_C_eq] at h2
    change ratPullback (group2Trans .GaGm (group2Mul .GaGm s t)) hdom_st (ratTuple h 1) =
      toFunc (MvPolynomial.C (χ t 1)) * ratPullback (group2Trans .GaGm s) hdom_s (ratTuple h 1) at h2
    rw [hpb 1 s hs] at h2
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h2
    have h3 : toFunc (MvPolynomial.C (χ (group2Mul .GaGm s t) 1)) * ratTuple h 1 =
        toFunc (MvPolynomial.C (χ s 1 * χ t 1)) * ratTuple h 1 := by
      rw [map_mul, toFunc_mul]
      linear_combination h1.symm.trans h2
    have hC_inj : ∀ a b : k, toFunc (MvPolynomial.C a) = toFunc (MvPolynomial.C b) → a = b := fun a b hab => by
      have h := congr_arg (aevalRat (toFunc (MvPolynomial.X (0 : Fin 2)), toFunc (MvPolynomial.X (1 : Fin 2))))
        (toFunc_injective hab)
      simpa [aevalRat_C] using h
    exact hC_inj _ _ (mul_right_cancel₀ hh1 h3)
  have hC_inj : ∀ a b : k, toFunc (MvPolynomial.C a) = toFunc (MvPolynomial.C b) → a = b := fun a b hab => by
    have h := congr_arg (aevalRat (toFunc (MvPolynomial.X (0 : Fin 2)), toFunc (MvPolynomial.X (1 : Fin 2))))
      (toFunc_injective hab)
    simpa [aevalRat_C] using h
  have hpderiv0_eq_C_0 : ∃ c : k, pderivFunc 0 (ratTuple h 0) = toFunc (MvPolynomial.C c) := by
    have hinv_H : ∀ (t : Fin 2 → k) (ht : t ∈ H),
        ratPullback (group2Trans .GaGm t)
          (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht)))
          (pderivFunc 0 (ratTuple h 0)) = pderivFunc 0 (ratTuple h 0) := fun t ht => by
      have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))
      have hd0 : pderivFunc 0 (group2Trans .GaGm t).1 = 1 := by
        change pderivFunc 0 (toFunc (MvPolynomial.X 0 + MvPolynomial.C (t 0))) = 1
        rw [pderivFunc_toFunc, map_add, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C,
          Pi.single_eq_same, add_zero, toFunc_one]
      have hd1 : pderivFunc 0 (group2Trans .GaGm t).2 = 0 := by
        change pderivFunc 0 (toFunc (MvPolynomial.C (t 1) * MvPolynomial.X 1)) = 0
        rw [pderivFunc_toFunc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        simp [MvPolynomial.pderiv_X, toFunc_zero]
      have hpd := congr_arg (pderivFunc 0) (hpb 0 t ht)
      rw [pderivFunc_ratPullback 0 (group2Trans .GaGm t) hdom (ratTuple h 0), hd0, hd1, mul_one, mul_zero, add_zero] at hpd
      change ratPullback (group2Trans .GaGm t) hdom (pderivFunc 0 (ratTuple h 0)) =
          pderivFunc 0 (ratTuple h 0 + toFunc (MvPolynomial.C (χ t 0))) at hpd
      simp only [pderivFunc_add, pderivFunc_const, add_zero] at hpd
      exact hpd
    obtain ⟨P, Q, hQ, hPQ_eq, _⟩ := exists_relPrime_frac (pderivFunc 0 (ratTuple h 0))
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    let H_x : (Fin 2 → k) → Set (Fin 2 → k) := fun t =>
      {x | MvPolynomial.eval x Q ≠ 0 ∧ MvPolynomial.eval (group2Mul .GaGm x t) Q ≠ 0}
    have hHx : ∀ t ∈ H, ∀ F : PlanePoly k, F ≠ 0 → ∃ x ∈ H_x t, MvPolynomial.eval x F ≠ 0 := fun t ht F hF => by
      have hG : Q * group2ShiftPoly .GaGm t Q * F ≠ 0 :=
        mul_ne_zero (mul_ne_zero hQ (group2ShiftPoly_ne_zero .GaGm (t := t) (hH_ne t ht) hQ)) hF
      obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hG
      simp only [map_mul, eval_group2ShiftPoly_GaGm] at hx
      exact ⟨x, ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).1,
                 (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2⟩, (mul_ne_zero_iff.mp hx).2⟩
    let liftXG : PlanePoly k →ₐ[k] PlanePoly (PlanePoly k) :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    let liftXTG : PlanePoly k →ₐ[k] PlanePoly (PlanePoly k) :=
      MvPolynomial.aeval ![MvPolynomial.C (MvPolynomial.X 0) + MvPolynomial.X 0,
        MvPolynomial.C (MvPolynomial.X 1) * MvPolynomial.X 1]
    have hmap_XG : ∀ (t : Fin 2 → k) (R : PlanePoly k),
        MvPolynomial.map (MvPolynomial.eval t) (liftXG R) = R := fun t R => by
      induction R using MvPolynomial.induction_on with
      | C c =>
        dsimp only [liftXG]; rw [MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply k (PlanePoly k) (PlanePoly (PlanePoly k))]
        simp only [MvPolynomial.algebraMap_eq]
        rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      | add u v hu hv => simp only [map_add, hu, hv]
      | mul_X u i hu =>
        simp only [map_mul, hu]; congr 1; fin_cases i <;> simp [liftXG]
    have hmap_XTG : ∀ (t : Fin 2 → k) (R : PlanePoly k),
        MvPolynomial.map (MvPolynomial.eval t) (liftXTG R) = group2ShiftPoly .GaGm t R := fun t R => by
      induction R using MvPolynomial.induction_on with
      | C c =>
        dsimp only [liftXTG]; rw [group2ShiftPoly, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply k (PlanePoly k) (PlanePoly (PlanePoly k))]
        simp only [MvPolynomial.algebraMap_eq]
        rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      | add u v hu hv => rw [group2ShiftPoly, map_add, map_add, map_add, hu, hv]; rfl
      | mul_X u i hu =>
        rw [group2ShiftPoly, map_mul, map_mul, map_mul, hu]; congr 1
        fin_cases i <;> simp [liftXTG, group2TransPoly, add_comm]
    let A : PlanePoly (PlanePoly k) :=
      liftXG P * liftXTG Q - liftXTG P * liftXG Q
    have hA_deg : ∀ t : Fin 2 → k,
        (MvPolynomial.map (MvPolynomial.eval t) A).totalDegree ≤ P.totalDegree + Q.totalDegree := fun t => by
      dsimp only [A]
      simp only [map_sub, map_mul, hmap_XG, hmap_XTG]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl (totalDegree_group2ShiftPoly_le .GaGm t Q)))
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_group2ShiftPoly_le .GaGm t P) le_rfl)))
    have hA_zero : ∀ t : Fin 2 → k, MvPolynomial.map (MvPolynomial.eval t) A = 0 :=
      extend_planePoly_eq_zero_of_dense_param H_x hHx hH A _ hA_deg fun t ht x hx => by
        dsimp only [A]
        simp only [map_sub, map_mul, hmap_XG, hmap_XTG, eval_group2ShiftPoly_GaGm]
        have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))
        have h1 := hinv_H t ht
        rw [hPQ_eq, map_div₀, group2Trans_eval_poly .GaGm t hdom P, group2Trans_eval_poly .GaGm t hdom Q,
            div_eq_div_iff (toFunc_ne_zero_iff.mpr (group2ShiftPoly_ne_zero .GaGm (t := t) (hH_ne t ht) hQ)) hQF] at h1
        have h1' : group2ShiftPoly .GaGm t P * Q = P * group2ShiftPoly .GaGm t Q :=
          toFunc_injective (by rw [toFunc_mul, toFunc_mul]; exact h1)
        have hev := congr_arg (MvPolynomial.eval x) h1'
        simp only [map_mul, eval_group2ShiftPoly_GaGm] at hev
        linear_combination -hev
    have hinv_all : ∀ (t : Fin 2 → k) (ht1 : t 1 ≠ 0),
        ratPullback (group2Trans .GaGm t)
          (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (t := t) ht1))
          (pderivFunc 0 (ratTuple h 0)) = pderivFunc 0 (ratTuple h 0) := fun t ht1 => by
      have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (t := t) ht1)
      have h0 := congr_arg toFunc (hA_zero t)
      dsimp only [A] at h0
      simp only [map_sub, map_mul, hmap_XG, hmap_XTG, toFunc_sub, toFunc_mul] at h0
      rw [hPQ_eq, map_div₀, group2Trans_eval_poly .GaGm t hdom P, group2Trans_eval_poly .GaGm t hdom Q,
          div_eq_div_iff (toFunc_ne_zero_iff.mpr (group2ShiftPoly_ne_zero .GaGm (t := t) ht1 hQ)) hQF]
      have h0' : toFunc (group2ShiftPoly .GaGm t P) * toFunc Q = toFunc P * toFunc (group2ShiftPoly .GaGm t Q) := by
        have hz : toFunc (0 : PlanePoly k) = (0 : PlaneFunc k) := toFunc_zero
        rw [hz] at h0; linear_combination -h0
      linear_combination h0'
    have hd00 : pderivFunc 0 (pderivFunc 0 (ratTuple h 0)) = 0 := by
      apply pderiv0_zero_of_add_inv_all
      intro τ
      have htr_eq : group2Trans .Ga2 ![τ, 0] = group2Trans .GaGm ![τ, 1] := by
        apply Prod.ext <;> (simp [group2Trans, toFunc_add, toFunc_C])
      have h1 := hinv_all ![τ, 1] one_ne_zero
      rw [ratPullback_congr _ _ htr_eq]; exact h1
    have hd10 : pderivFunc 1 (pderivFunc 0 (ratTuple h 0)) = 0 := by
      apply planeFunc_pderiv1_zero_of_mul_inv hQ (pderivFunc 0 (ratTuple h 0)) hPQ_eq H₁ hH₁_inf hH₁_ne
      intro τ hτ
      have h1 := hinv_all ![0, τ] (hH₁_ne τ hτ)
      have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (t := ![0, τ]) (hH₁_ne τ hτ))
      have haeq : ∀ R : PlanePoly k, group2ShiftPoly .GaGm ![0, τ] R =
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 else MvPolynomial.C τ * MvPolynomial.X 1) R := fun R => by
        have hadd_s : ∀ a b, group2ShiftPoly .GaGm ![0, τ] (a + b) =
            group2ShiftPoly .GaGm ![0, τ] a + group2ShiftPoly .GaGm ![0, τ] b :=
          fun a b => map_add (MvPolynomial.aeval (group2TransPoly .GaGm ![0, τ])) a b
        have hmul_s : ∀ a b, group2ShiftPoly .GaGm ![0, τ] (a * b) =
            group2ShiftPoly .GaGm ![0, τ] a * group2ShiftPoly .GaGm ![0, τ] b :=
          fun a b => map_mul (MvPolynomial.aeval (group2TransPoly .GaGm ![0, τ])) a b
        induction R using MvPolynomial.induction_on with
        | C c => simp [group2ShiftPoly, MvPolynomial.algebraMap_eq]
        | add a b ha hb => rw [hadd_s, map_add, ha, hb]
        | mul_X a i ha =>
          rw [hmul_s, map_mul, ha]; congr 1
          dsimp only [group2ShiftPoly]; rw [MvPolynomial.aeval_X]
          fin_cases i <;> simp [group2TransPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
            show (1 : Fin 2) ≠ 0 by decide]
      rw [hPQ_eq, map_div₀, group2Trans_eval_poly .GaGm ![0, τ] hdom P,
          group2Trans_eval_poly .GaGm ![0, τ] hdom Q, haeq P, haeq Q] at h1
      exact h1
    exact planeFunc_pderiv_both_zero_eq_C _ hd00 hd10
  -- Helper: factor out `X ^ m` from a nonzero univariate polynomial vanishing at `0`.
  have hfactor_X : ∀ (r : Polynomial k), r ≠ 0 → r.eval 0 = 0 →
      ∃ (m : ℕ) (r₂ : Polynomial k), 1 ≤ m ∧ r₂ ≠ 0 ∧ r₂.eval 0 ≠ 0 ∧ r = Polynomial.X ^ m * r₂ := fun r => by
    have hgen : ∀ (n : ℕ) (p : Polynomial k), p.natDegree ≤ n → p ≠ 0 → p.eval 0 = 0 →
        ∃ (m : ℕ) (r₂ : Polynomial k), 1 ≤ m ∧ r₂ ≠ 0 ∧ r₂.eval 0 ≠ 0 ∧ p = Polynomial.X ^ m * r₂ := by
      intro n
      induction n with
      | zero =>
        intro p hdeg hp hp0
        have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C] at hp0
        exfalso; apply hp; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hp0, map_zero]
      | succ n ih =>
        intro p hdeg hp hp0
        obtain ⟨r₁, hr₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
        rw [map_zero, sub_zero] at hr₁_eq
        have hr₁_ne : r₁ ≠ 0 := fun h => hp (by rw [hr₁_eq, h, mul_zero])
        by_cases hr₁0 : r₁.eval 0 = 0
        · have hr₁_deg : r₁.natDegree ≤ n := by
            have h1 : p.natDegree = r₁.natDegree + 1 := by
              rw [hr₁_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hr₁_ne, Polynomial.natDegree_X]; omega
            omega
          obtain ⟨m, r₂, hm, hr₂, hr₂0, hr₁_fac⟩ := ih r₁ hr₁_deg hr₁_ne hr₁0
          refine ⟨m + 1, r₂, by omega, hr₂, hr₂0, ?_⟩
          rw [hr₁_eq, hr₁_fac, pow_succ', mul_assoc]
        · exact ⟨1, r₁, le_rfl, hr₁_ne, hr₁0, by rw [hr₁_eq, pow_one]⟩
    exact hgen r.natDegree r le_rfl
  -- Helper: any `H`-invariant rational function on `G_a × G_m` is constant (15-line PlanePoly k proof!).
  have eq_const_of_gagm_invariant : ∀ w : PlaneFunc k,
      (∀ (t : Fin 2 → k) (ht : t ∈ H), ratPullback (group2Trans .GaGm t)
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))) w = w) →
      ∃ c : k, w = toFunc (MvPolynomial.C c) := fun w hw => by
    obtain ⟨P, Q, hQ, hPQ_eq, _⟩ := exists_relPrime_frac w
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    obtain ⟨y₀, hy₀_mul⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero hQ (MvPolynomial.X_ne_zero (R := k) (1 : Fin 2)))
    simp only [map_mul, MvPolynomial.eval_X] at hy₀_mul
    have hy₀Q : MvPolynomial.eval y₀ Q ≠ 0 := (mul_ne_zero_iff.mp hy₀_mul).1
    have hy₀1 : y₀ 1 ≠ 0 := (mul_ne_zero_iff.mp hy₀_mul).2
    let H_y : Set (Fin 2 → k) := {s ∈ H | MvPolynomial.eval (group2Mul .GaGm s y₀) Q ≠ 0}
    have hHy : ∀ F : PlanePoly k, F ≠ 0 → ∃ s ∈ H_y, MvPolynomial.eval s F ≠ 0 := fun F hF => by
      have hG : group2ShiftPoly .GaGm y₀ Q * F ≠ 0 :=
        mul_ne_zero (group2ShiftPoly_ne_zero .GaGm (t := y₀) hy₀1 hQ) hF
      obtain ⟨s, hs, hQG, hFs⟩ := zariski_dense_filter_nonzero hH hG F hF
      rw [map_mul, eval_group2ShiftPoly_GaGm] at hQG
      exact ⟨s, ⟨hs, (mul_ne_zero_iff.mp hQG).1⟩, hFs⟩
    let B : PlanePoly k :=
      P * MvPolynomial.C (MvPolynomial.eval y₀ Q) -
      MvPolynomial.C (MvPolynomial.eval y₀ P) * Q
    have hBy_zero : group2ShiftPoly .GaGm y₀ B = 0 := poly_eq_zero_of_zariski_dense hHy fun s hs => by
      dsimp only [B]
      have hadd_s : ∀ a b, group2ShiftPoly .GaGm y₀ (a + b) =
          group2ShiftPoly .GaGm y₀ a + group2ShiftPoly .GaGm y₀ b := fun a b => map_add _ a b
      have hmul_s : ∀ a b, group2ShiftPoly .GaGm y₀ (a * b) =
          group2ShiftPoly .GaGm y₀ a * group2ShiftPoly .GaGm y₀ b := fun a b => map_mul _ a b
      have hneg_s : ∀ a, group2ShiftPoly .GaGm y₀ (-a) = -group2ShiftPoly .GaGm y₀ a := fun a => map_neg _ a
      have hsub_s : group2ShiftPoly .GaGm y₀ (P * MvPolynomial.C (MvPolynomial.eval y₀ Q) -
          MvPolynomial.C (MvPolynomial.eval y₀ P) * Q) =
          group2ShiftPoly .GaGm y₀ P * MvPolynomial.C (MvPolynomial.eval y₀ Q) -
          MvPolynomial.C (MvPolynomial.eval y₀ P) * group2ShiftPoly .GaGm y₀ Q := by
        rw [sub_eq_add_neg, hadd_s, hmul_s, hneg_s, hmul_s]
        simp [group2ShiftPoly, MvPolynomial.algebraMap_eq, sub_eq_add_neg]
      rw [hsub_s, map_sub, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
        eval_group2ShiftPoly_GaGm, eval_group2ShiftPoly_GaGm]
      have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne s hs.1))
      have h1 := hw s hs.1
      rw [hPQ_eq, map_div₀, group2Trans_eval_poly .GaGm s hdom P, group2Trans_eval_poly .GaGm s hdom Q,
        div_eq_div_iff (toFunc_ne_zero_iff.mpr (group2ShiftPoly_ne_zero .GaGm (t := s) (hH_ne s hs.1) hQ)) hQF] at h1
      have h1' : group2ShiftPoly .GaGm s P * Q = P * group2ShiftPoly .GaGm s Q :=
        toFunc_injective (by rw [toFunc_mul, toFunc_mul]; exact h1)
      have hev := congr_arg (MvPolynomial.eval y₀) h1'
      simp only [map_mul, eval_group2ShiftPoly_GaGm] at hev
      have hmul_comm : group2Mul .GaGm s y₀ = group2Mul .GaGm y₀ s := by
        ext j; fin_cases j <;> simp [group2Mul, add_comm, mul_comm]
      rw [hmul_comm]; linear_combination hev
    have hinv_sh : ∀ R : PlanePoly k,
        MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C (y₀ 0), MvPolynomial.C (y₀ 1)⁻¹ * MvPolynomial.X 1]
          (group2ShiftPoly .GaGm y₀ R) = R := fun R => by
      have hadd_s : ∀ a b, group2ShiftPoly .GaGm y₀ (a + b) =
          group2ShiftPoly .GaGm y₀ a + group2ShiftPoly .GaGm y₀ b := fun a b => map_add _ a b
      have hmul_s : ∀ a b, group2ShiftPoly .GaGm y₀ (a * b) =
          group2ShiftPoly .GaGm y₀ a * group2ShiftPoly .GaGm y₀ b := fun a b => map_mul _ a b
      induction R using MvPolynomial.induction_on with
      | C c => simp [group2ShiftPoly, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [hadd_s, map_add, ha, hb]
      | mul_X a i ha =>
        rw [hmul_s, map_mul, ha]; congr 1
        dsimp only [group2ShiftPoly]; rw [MvPolynomial.aeval_X]
        fin_cases i
        · simp [group2TransPoly]
        · simp [group2TransPoly]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hy₀1, map_one, one_mul]
    have hB_zero : B = 0 := by rw [← hinv_sh B, hBy_zero, map_zero]
    have hB_fn : toFunc P * toFunc (MvPolynomial.C (MvPolynomial.eval y₀ Q)) =
        toFunc (MvPolynomial.C (MvPolynomial.eval y₀ P)) * toFunc Q := by
      have h0 := congr_arg toFunc hB_zero
      dsimp only [B] at h0
      simp only [toFunc_sub, toFunc_mul, toFunc_zero] at h0
      exact sub_eq_zero.mp h0
    have hCyQ : toFunc (MvPolynomial.C (MvPolynomial.eval y₀ Q)) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hy₀Q)
    refine ⟨MvPolynomial.eval y₀ P / MvPolynomial.eval y₀ Q, ?_⟩
    rw [hPQ_eq, toFunc_C_div hy₀Q]
    have hCyP : toFunc (MvPolynomial.C (MvPolynomial.eval y₀ P)) =
        toFunc (MvPolynomial.C (MvPolynomial.eval y₀ P / MvPolynomial.eval y₀ Q)) *
          toFunc (MvPolynomial.C (MvPolynomial.eval y₀ Q)) := by
      rw [← toFunc_mul, ← MvPolynomial.C_mul, div_mul_cancel₀ _ hy₀Q]
    rw [div_eq_div_iff hQF hCyQ]
    exact hB_fn
  -- Step 1: `pderivFunc 0 (h.2) = 0`.
  have hpderiv0_eq_C_1 : pderivFunc 0 (ratTuple h 1) = 0 := by
    by_contra hc0
    let d := pderivFunc 0 (ratTuple h 1)
    have hd_pb : ∀ (s : Fin 2 → k) (hs : s ∈ H), ratPullback (group2Trans .GaGm s)
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne s hs))) d =
        toFunc (MvPolynomial.C (χ s 1)) * d := fun s hs => by
      have h1 := congr_arg (pderivFunc 0) (hpb 1 s hs)
      have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne s hs))
      have hd0 : pderivFunc 0 (group2Trans .GaGm s).1 = 1 := by
        change pderivFunc 0 (toFunc (MvPolynomial.X 0 + MvPolynomial.C (s 0))) = 1
        rw [pderivFunc_toFunc, map_add, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C,
          Pi.single_eq_same, add_zero, toFunc_one]
      have hd1 : pderivFunc 0 (group2Trans .GaGm s).2 = 0 := by
        change pderivFunc 0 (toFunc (MvPolynomial.C (s 1) * MvPolynomial.X 1)) = 0
        rw [pderivFunc_toFunc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        simp [MvPolynomial.pderiv_X, toFunc_zero]
      rw [pderivFunc_ratPullback 0 (group2Trans .GaGm s) hdom (ratTuple h 1), hd0, hd1,
        mul_one, mul_zero, add_zero] at h1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, pderivFunc_mul, pderivFunc_const] at h1
      rw [zero_mul, zero_add] at h1
      exact h1
    have hw_pb : ∀ (s : Fin 2 → k) (hs : s ∈ H), ratPullback (group2Trans .GaGm s)
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne s hs))) (ratTuple h 1 / d) =
        ratTuple h 1 / d := fun s hs => by
      rw [map_div₀]
      have h1 : ratPullback (group2Trans .GaGm s)
          (isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne s hs))) (ratTuple h 1) =
          toFunc (MvPolynomial.C (χ s 1)) * ratTuple h 1 := by
        simpa [show (1 : Fin 2) ≠ 0 by decide] using hpb 1 s hs
      rw [h1, hd_pb s hs]
      exact mul_div_mul_left _ _ (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr (hχ_ne s hs)))
    obtain ⟨cw, hcw⟩ := eq_const_of_gagm_invariant (ratTuple h 1 / d) hw_pb
    have hcw_ne : cw ≠ 0 := fun h0 => div_ne_zero hh1 hc0 (by rw [hcw, h0, map_zero, toFunc_zero])
    have hd_eq : d = toFunc (MvPolynomial.C cw⁻¹) * ratTuple h 1 := by
      have h1 : toFunc (MvPolynomial.C cw) * d = ratTuple h 1 := by
        dsimp only [d]; exact ((div_eq_iff hc0).mp hcw).symm
      rw [← h1]
      calc d = 1 * d := (one_mul d).symm
        _ = (toFunc (MvPolynomial.C cw⁻¹) * toFunc (MvPolynomial.C cw)) * d := by
            rw [← toFunc_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hcw_ne, map_one, toFunc_one]
        _ = toFunc (MvPolynomial.C cw⁻¹) * (toFunc (MvPolynomial.C cw) * d) := mul_assoc _ _ _
    dsimp only [d] at hd_eq
    obtain ⟨P, Q, hQ, hPQ_eq, hPQ_rp⟩ := exists_relPrime_frac (ratTuple h 1)
    have hP : P ≠ 0 := fun h0 => hh1 (by
      rw [hPQ_eq, h0, toFunc_zero, zero_div])
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    have hderiv_rhs : pderivFunc 0 (toFunc P / toFunc Q) =
        (toFunc (MvPolynomial.pderiv 0 P) * toFunc Q - toFunc P * toFunc (MvPolynomial.pderiv 0 Q)) / toFunc Q ^ 2 := by
      rw [pderivFunc_div 0 (toFunc P) (toFunc Q) hQF, pderivFunc_toFunc, pderivFunc_toFunc]
    have hderiv_eq : (toFunc (MvPolynomial.pderiv 0 P) * toFunc Q - toFunc P * toFunc (MvPolynomial.pderiv 0 Q)) /
        toFunc Q ^ 2 = toFunc (MvPolynomial.C cw⁻¹) * (toFunc P / toFunc Q) := by
      have h0 := hd_eq
      rw [hPQ_eq] at h0
      rw [← hderiv_rhs]
      exact h0
    have hderiv_poly : MvPolynomial.pderiv 0 P * Q - P * MvPolynomial.pderiv 0 Q =
        MvPolynomial.C cw⁻¹ * (P * Q) := by
      apply toFunc_injective
      simp only [toFunc_sub, toFunc_mul]
      have h1 : (toFunc (MvPolynomial.pderiv 0 P) * toFunc Q - toFunc P * toFunc (MvPolynomial.pderiv 0 Q)) /
          toFunc Q ^ 2 = toFunc (MvPolynomial.C cw⁻¹) * (toFunc P / toFunc Q) := hderiv_eq
      have hQ2 : toFunc Q ^ 2 ≠ 0 := pow_ne_zero 2 hQF
      calc toFunc (MvPolynomial.pderiv 0 P) * toFunc Q - toFunc P * toFunc (MvPolynomial.pderiv 0 Q)
          = toFunc (MvPolynomial.C cw⁻¹) * (toFunc P / toFunc Q) * toFunc Q ^ 2 := (div_eq_iff hQ2).mp h1
        _ = toFunc (MvPolynomial.C cw⁻¹) * ((toFunc P / toFunc Q) * toFunc Q ^ 2) := by ring
        _ = toFunc (MvPolynomial.C cw⁻¹) * (toFunc P * toFunc Q) := by
            rw [pow_two, ← mul_assoc (toFunc P / toFunc Q), div_mul_cancel₀ _ hQF]
    have hPdvd : P ∣ MvPolynomial.pderiv 0 P := by
      have h1 : P * (MvPolynomial.pderiv 0 Q + MvPolynomial.C cw⁻¹ * Q) = MvPolynomial.pderiv 0 P * Q := by
        linear_combination -hderiv_poly
      exact IsRelPrime.dvd_of_dvd_mul_right (fun g hgP hgQ => hPQ_rp g hgP hgQ) ⟨_, h1.symm⟩
    have hQdvd : Q ∣ MvPolynomial.pderiv 0 Q := by
      have h1 : Q * (MvPolynomial.pderiv 0 P - MvPolynomial.C cw⁻¹ * P) = P * MvPolynomial.pderiv 0 Q := by
        linear_combination hderiv_poly
      exact IsRelPrime.dvd_of_dvd_mul_right (fun g hgQ hgP => hPQ_rp g hgP hgQ)
        ⟨MvPolynomial.pderiv 0 P - MvPolynomial.C cw⁻¹ * P, by linear_combination -h1⟩
    have hPd0 : MvPolynomial.pderiv 0 P = 0 := hpoly_pderiv0_zero' P hP hPdvd
    have hQd0 : MvPolynomial.pderiv 0 Q = 0 := hpoly_pderiv0_zero' Q hQ hQdvd
    rw [hPd0, hQd0, mul_zero, zero_mul, sub_self] at hderiv_poly
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (inv_ne_zero hcw_ne)) (mul_ne_zero hP hQ) hderiv_poly.symm
  -- Step 2: `h.1 = toFunc (C c₀ * X 0 + C d₀)` and `h.2 = toFunc (C c_end) * intPowFunc (X 1) m_end`.
  obtain ⟨c₀, hc₀_eq⟩ := hpderiv0_eq_C_0
  let u₀ : PlaneFunc k := h.1 - toFunc (MvPolynomial.C c₀) * toFunc (MvPolynomial.X 0)
  have hu₀_d0 : pderivFunc 0 u₀ = 0 := by
    dsimp only [u₀]
    rw [pderivFunc_sub, show h.1 = ratTuple h 0 from rfl, hc₀_eq, pderivFunc_mul, pderivFunc_const,
      zero_mul, zero_add, pderivFunc_toFunc, MvPolynomial.pderiv_X, Pi.single_eq_same, toFunc_one, mul_one, sub_self]
  obtain ⟨Pg, Qg, hQg, hPgQg_cop, hu₀_eq⟩ := planeFunc_pderiv0_zero_iff_univar u₀ hu₀_d0
  have haeq_univar : ∀ (t : Fin 2 → k) (R : Polynomial k),
      MvPolynomial.aeval (group2TransPoly .GaGm t) (univarToPlane R) =
      univarToPlane (R.comp (Polynomial.C (t 1) * Polynomial.X)) := fun t R => by
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.add_comp, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
      have hX1 : MvPolynomial.aeval (group2TransPoly .GaGm t) (MvPolynomial.X (1 : Fin 2) : PlanePoly k) =
          MvPolynomial.C (t 1) * MvPolynomial.X 1 := by
        rw [MvPolynomial.aeval_X (group2TransPoly .GaGm t) 1]; simp [group2TransPoly, mul_comm]
      rw [map_mul, map_mul, map_pow, map_mul, map_pow, univarToPlane_C, univarToPlane_C, univarToPlane_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hX1, mul_pow, ← mul_assoc, ← map_pow, ← map_mul,
        map_pow, univarToPlane_X]
  have hu₀_pb : ∀ (t : Fin 2 → k) (ht : t ∈ H) (x : k),
      Qg.eval x ≠ 0 → Qg.eval (t 1 * x) ≠ 0 →
      Pg.eval (t 1 * x) * Qg.eval x - Pg.eval x * Qg.eval (t 1 * x) =
      (χ t 0 - c₀ * t 0) * (Qg.eval x * Qg.eval (t 1 * x)) := fun t ht x hQx hQtx => by
    have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))
    have h0 : ratPullback (group2Trans .GaGm t) hdom (ratTuple h 0) =
        ratTuple h 0 + toFunc (MvPolynomial.C (χ t 0)) := by
      simpa [show (0 : Fin 2) ≠ 1 by decide] using hpb 0 t ht
    have hd0 : ratPullback (group2Trans .GaGm t) hdom (toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0)) =
        toFunc (MvPolynomial.C c₀) * (toFunc (MvPolynomial.X 0) + toFunc (MvPolynomial.C (t 0))) := by
      rw [ratPullback_toFunc, aevalRat_group2Trans_toFunc]
      have hmul_c : MvPolynomial.aeval (group2TransPoly .GaGm t) (MvPolynomial.C c₀ * MvPolynomial.X 0) =
          MvPolynomial.C c₀ * (MvPolynomial.X 0 + MvPolynomial.C (t 0)) := by
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        simp only [MvPolynomial.aeval_X]; simp [group2TransPoly]
      rw [hmul_c, toFunc_mul, toFunc_add]
    have hsub : u₀ = ratTuple h 0 - toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0) := by
      dsimp only [u₀]; rw [toFunc_mul]; rfl
    have h1 : ratPullback (group2Trans .GaGm t) hdom u₀ =
        u₀ + toFunc (MvPolynomial.C (χ t 0 - c₀ * t 0)) := by
      have hmul_c2 : toFunc (MvPolynomial.C (χ t 0 - c₀ * t 0)) =
          toFunc (MvPolynomial.C (χ t 0)) - toFunc (MvPolynomial.C c₀) * toFunc (MvPolynomial.C (t 0)) := by
        rw [map_sub, toFunc_sub, map_mul, toFunc_mul]
      rw [hsub, map_sub, hd0, h0, hmul_c2, toFunc_mul]
      ring
    have hu_comp : toFunc (univarToPlane (Pg.comp (Polynomial.C (t 1) * Polynomial.X))) /
        toFunc (univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X))) =
        u₀ + toFunc (MvPolynomial.C (χ t 0 - c₀ * t 0)) := by
      rw [← h1, hu₀_eq, map_div₀, ratPullback_toFunc, ratPullback_toFunc,
        aevalRat_group2Trans_toFunc, aevalRat_group2Trans_toFunc, haeq_univar t Pg, haeq_univar t Qg]
    have hQp_ne : ∀ R : Polynomial k, R ≠ 0 → toFunc (univarToPlane R) ≠ 0 := fun R hR =>
      toFunc_ne_zero_iff.mpr (fun h0 => hR ((univarToPlane_eq_zero_iff R).mp h0))
    have hQtxF : toFunc (univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X))) ≠ 0 :=
      hQp_ne _ (fun h0 => hQtx (by
        have h := congr_arg (Polynomial.eval x) h0
        simp [Polynomial.eval_comp] at h; exact h))
    have hQxF : toFunc (univarToPlane Qg) ≠ 0 := hQp_ne _ hQg
    have hpoly_id : univarToPlane (Pg.comp (Polynomial.C (t 1) * Polynomial.X)) * univarToPlane Qg =
        univarToPlane Pg * univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X)) +
        MvPolynomial.C (χ t 0 - c₀ * t 0) * (univarToPlane Qg * univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X))) := by
      apply toFunc_injective
      simp only [toFunc_add, toFunc_mul]
      have hstep : toFunc (univarToPlane (Pg.comp (Polynomial.C (t 1) * Polynomial.X))) =
          (u₀ + toFunc (MvPolynomial.C (χ t 0 - c₀ * t 0))) *
            toFunc (univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X))) :=
        (div_eq_iff hQtxF).mp hu_comp
      rw [hstep, hu₀_eq]
      have hcancel : (toFunc (univarToPlane Pg) / toFunc (univarToPlane Qg)) *
          toFunc (univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X))) * toFunc (univarToPlane Qg) =
          toFunc (univarToPlane Pg) * toFunc (univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X))) := by
        rw [mul_assoc, mul_comm (toFunc (univarToPlane (Qg.comp (Polynomial.C (t 1) * Polynomial.X)))),
          ← mul_assoc, div_mul_cancel₀ _ hQxF]
      rw [add_mul, add_mul, hcancel, mul_assoc (toFunc (MvPolynomial.C (χ t 0 - c₀ * t 0)))]; congr 1; congr 1; ring
    have hev := congr_arg (MvPolynomial.eval ![0, x]) hpoly_id
    simp only [eval_univarToPlane_eq, map_add, map_mul, MvPolynomial.eval_C, Matrix.cons_val_one, Matrix.cons_val_zero,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
    linear_combination hev
  have hQg_poly_id : ∀ (t : Fin 2 → k), t ∈ H → ∀ x : k,
      Pg.eval (t 1 * x) * Qg.eval x - Pg.eval x * Qg.eval (t 1 * x) =
      (χ t 0 - c₀ * t 0) * (Qg.eval x * Qg.eval (t 1 * x)) := fun t ht x => by
    let R : Polynomial k :=
      Pg.comp (Polynomial.C (t 1) * Polynomial.X) * Qg -
      Pg * Qg.comp (Polynomial.C (t 1) * Polynomial.X) -
      Polynomial.C (χ t 0 - c₀ * t 0) * (Qg * Qg.comp (Polynomial.C (t 1) * Polynomial.X))
    have hR0 : R = 0 := by
      have hne : t 1 ≠ 0 := hH_ne t ht
      have hfin : {s : k | Qg.eval s * Qg.eval (t 1 * s) = 0}.Finite := by
        have hinj : Function.Injective (fun s : k => t 1 * s) := fun a b h => mul_left_cancel₀ hne h
        refine ((finite_eval_zero hQg).union ((finite_eval_zero hQg).preimage hinj.injOn)).subset fun s hs => ?_
        rcases mul_eq_zero.mp hs with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      apply univar_eq_zero_of_infinite R (Set.univ \ {s : k | Qg.eval s * Qg.eval (t 1 * s) = 0})
        (Set.infinite_univ.sdiff hfin)
      intro s hs
      have hs' : Qg.eval s * Qg.eval (t 1 * s) ≠ 0 := by simpa using hs
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_C, Polynomial.eval_X]
      exact sub_eq_zero.mpr (hu₀_pb t ht s (mul_ne_zero_iff.mp hs').1 (mul_ne_zero_iff.mp hs').2)
    have hev := congr_arg (Polynomial.eval x) hR0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hev
    linear_combination hev
  have hQg0 : Qg.eval 0 ≠ 0 := by
    intro hq0_zero
    obtain ⟨m, q₂, hm, hq₂, hq₂0, hqg_fac⟩ := hfactor_X Qg hQg hq0_zero
    have hPg0 : Pg.eval 0 ≠ 0 := fun h0 => by
      obtain ⟨a, b, hab⟩ := hPgQg_cop
      have h1 := congr_arg (Polynomial.eval 0) hab
      simp [h0, hq0_zero] at h1
    have h0m : (0 : k) ^ m = 0 := zero_pow (by omega)
    have hpow1 : ∀ s ∈ H₁, s ^ m = 1 := fun s hs => by
      obtain ⟨t₀, ht⟩ := hs
      let R : Polynomial k :=
        Pg.comp (Polynomial.C s * Polynomial.X) * q₂ -
        Polynomial.C (s ^ m) * Pg * q₂.comp (Polynomial.C s * Polynomial.X) -
        Polynomial.C ((χ ![t₀, s] 0 - c₀ * t₀) * s ^ m) * (q₂ * q₂.comp (Polynomial.C s * Polynomial.X) * Polynomial.X ^ m)
      have hR0 : R = 0 := by
        apply univar_eq_zero_of_infinite R (Set.univ \ {(0 : k)})
          (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k)))
        intro x hx
        have hx0 : x ≠ 0 := by simpa using hx
        have hid := hQg_poly_id ![t₀, s] ht x
        change Pg.eval (s * x) * Qg.eval x - Pg.eval x * Qg.eval (s * x) =
          (χ ![t₀, s] 0 - c₀ * t₀) * (Qg.eval x * Qg.eval (s * x)) at hid
        rw [hqg_fac] at hid
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_pow] at hid
        simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        apply mul_left_cancel₀ (pow_ne_zero m hx0)
        rw [mul_zero]
        linear_combination hid
      have hev := congr_arg (Polynomial.eval 0) hR0
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
        mul_zero, h0m, sub_zero] at hev
      have h1 : Pg.eval 0 * q₂.eval 0 * (1 - s ^ m) = 0 := by linear_combination hev
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hPg0 hq₂0))).symm
    let P1 : Polynomial k := Polynomial.X ^ m - 1
    have hP1 : P1 = 0 := univar_eq_zero_of_infinite P1 H₁ hH₁_inf fun s hs => by
      simp [P1, hpow1 s hs]
    have hdeg : P1.natDegree = m := Polynomial.natDegree_X_pow_sub_C (n := m) (r := 1)
    rw [hP1, Polynomial.natDegree_zero] at hdeg
    omega
  have hQg_noroot : ∀ r : k, Qg.eval r ≠ 0 := fun r => by
    by_cases hr0 : r = 0
    · rw [hr0]; exact hQg0
    · intro hQr
      have hPgr : Pg.eval r ≠ 0 := fun h0 => by
        obtain ⟨a, b, hab⟩ := hPgQg_cop
        have h1 := congr_arg (Polynomial.eval r) hab
        simp [h0, hQr] at h1
      have hQir : ∀ s ∈ H₁, Qg.eval (s * r) = 0 := fun s hs => by
        obtain ⟨t₀, ht⟩ := hs
        have hid := hQg_poly_id ![t₀, s] ht r
        change Pg.eval (s * r) * Qg.eval r - Pg.eval r * Qg.eval (s * r) =
          (χ ![t₀, s] 0 - c₀ * t₀) * (Qg.eval r * Qg.eval (s * r)) at hid
        rw [hQr] at hid
        have h1 : Pg.eval r * Qg.eval (s * r) = 0 := by linear_combination -hid
        exact (mul_eq_zero.mp h1).resolve_left hPgr
      have hinj : Function.Injective (fun s : k => s * r) := fun a b h => mul_right_cancel₀ hr0 h
      have hfin : (H₁ ∩ {s : k | Qg.eval (s * r) = 0}).Finite :=
        ((finite_eval_zero hQg).preimage hinj.injOn).subset Set.inter_subset_right
      have hEq : H₁ ∩ {s : k | Qg.eval (s * r) = 0} = H₁ := by
        ext s; constructor
        · exact fun h => h.1
        · intro hs; exact ⟨hs, hQir s hs⟩
      rw [hEq] at hfin
      exact hH₁_inf hfin
  have hQg_deg0 : Qg.natDegree = 0 := by
    by_contra hne
    have hdeg_ne : Qg.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hQg]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_ne_zero hne))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Qg hdeg_ne
    exact hQg_noroot r hr
  obtain ⟨q₀_c, hq₀_c_eq⟩ : ∃ c : k, c ≠ 0 ∧ Qg = Polynomial.C c :=
    ⟨Qg.coeff 0, fun h0 => hQg (by rw [Polynomial.eq_C_of_natDegree_eq_zero hQg_deg0, h0, map_zero]),
      Polynomial.eq_C_of_natDegree_eq_zero hQg_deg0⟩
  let p_u : Polynomial k := Polynomial.C q₀_c⁻¹ * Pg
  have hu₀_poly : u₀ = toFunc (univarToPlane p_u) := by
    rw [hu₀_eq, show Qg = Polynomial.C q₀_c from hq₀_c_eq.2, univarToPlane_C]
    have h1 : toFunc (univarToPlane p_u) =
        toFunc (MvPolynomial.C q₀_c⁻¹) * toFunc (univarToPlane Pg) := by
      dsimp only [p_u]; simp only [map_mul, univarToPlane_C, toFunc_mul]
    rw [h1, div_eq_iff (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hq₀_c_eq.1))]
    calc toFunc (univarToPlane Pg)
        = (toFunc (MvPolynomial.C q₀_c) * toFunc (MvPolynomial.C q₀_c⁻¹)) * toFunc (univarToPlane Pg) := by
            rw [← toFunc_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hq₀_c_eq.1, map_one, toFunc_one, one_mul]
      _ = toFunc (MvPolynomial.C q₀_c⁻¹) * toFunc (univarToPlane Pg) * toFunc (MvPolynomial.C q₀_c) := by ring
  have hpu_diff : ∀ (s : k), s ∈ H₁ → ∀ x : k,
      p_u.eval (s * x) - p_u.eval x = p_u.eval s - p_u.eval 1 := fun s hs x => by
    obtain ⟨t₀, ht⟩ := hs
    let R : Polynomial k :=
      p_u.comp (Polynomial.C x * Polynomial.X) - Polynomial.C (p_u.eval x) -
      (p_u.comp (Polynomial.C 1 * Polynomial.X) - Polynomial.C (p_u.eval 1))
    have hR0 : R = 0 := by
      apply univar_eq_zero_of_infinite R H₁ hH₁_inf
      intro r hr
      obtain ⟨u₀', hu⟩ := hr
      simp only [R, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have h1 := hu₀_pb ![u₀', r] hu 1 (hQg_noroot 1) (by rw [mul_one]; exact hQg_noroot r)
      have h2 := hu₀_pb ![u₀', r] hu x (hQg_noroot x) (hQg_noroot (r * x))
      rw [hq₀_c_eq.2, Polynomial.eval_C] at h1 h2
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, p_u, Polynomial.eval_mul, Polynomial.eval_C] at h1 h2 ⊢
      have hqne := hq₀_c_eq.1
      field_simp [hqne] at h1 h2 ⊢
      linear_combination h2 - h1
    have hev := congr_arg (Polynomial.eval s) hR0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hev
    rw [one_mul, mul_comm x s] at hev
    linear_combination hev
  have hpu_const : ∀ x : k, p_u.eval x = p_u.eval 1 := fun x => by
    let R : Polynomial k := p_u - Polynomial.C (p_u.eval 1)
    have hR0 : R = 0 := by
      apply univar_eq_zero_of_infinite R H₁ hH₁_inf
      intro s hs
      simp only [R, Polynomial.eval_sub, Polynomial.eval_C]
      have h := hpu_diff s hs 0
      rw [mul_zero] at h
      linear_combination -h
    have hev := congr_arg (Polynomial.eval x) hR0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero] at hev
    exact sub_eq_zero.mp hev
  let d₀ : k := p_u.eval 1
  have hpu_eq : p_u = Polynomial.C d₀ := by
    apply Polynomial.funext; intro x; rw [Polynomial.eval_C]; exact hpu_const x
  have hh0_eq : h.1 = toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C d₀) := by
    have hu_c : u₀ = toFunc (MvPolynomial.C d₀) := by rw [hu₀_poly, hpu_eq, univarToPlane_C]
    dsimp only [u₀] at hu_c
    rw [toFunc_add, toFunc_mul]
    linear_combination hu_c
  -- Now prove `h.2 = toFunc (C c_end) * intPowFunc (X 1) m_end`!
  obtain ⟨p₁, q₀, hq₀, hp₁q₀_cop, hh1_eq⟩ := planeFunc_pderiv0_zero_iff_univar (ratTuple h 1) hpderiv0_eq_C_1
  have hp₁_ne : p₁ ≠ 0 := fun h0 => hh1 (by
    rw [hh1_eq, h0, map_zero, toFunc_zero, zero_div])
  have hfactor_X_any : ∀ (r : Polynomial k), r ≠ 0 →
      ∃ (m : ℕ) (r₂ : Polynomial k), r₂ ≠ 0 ∧ r₂.eval 0 ≠ 0 ∧ r = Polynomial.X ^ m * r₂ := fun r hr => by
    by_cases hr0 : r.eval 0 = 0
    · obtain ⟨m, r₂, _, hr₂, hr₂0, hfac⟩ := hfactor_X r hr hr0
      exact ⟨m, r₂, hr₂, hr₂0, hfac⟩
    · exact ⟨0, r, hr, hr0, by rw [pow_zero, one_mul]⟩
  have hpb1_poly : ∀ (t : Fin 2 → k), t ∈ H → ∀ x : k,
      p₁.eval (t 1 * x) * q₀.eval x = χ t 1 * p₁.eval x * q₀.eval (t 1 * x) := fun t ht x => by
    have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .GaGm (hH_ne t ht))
    have h1 : ratPullback (group2Trans .GaGm t) hdom (ratTuple h 1) =
        toFunc (MvPolynomial.C (χ t 1)) * ratTuple h 1 := by
      simpa [show (1 : Fin 2) ≠ 0 by decide] using hpb 1 t ht
    rw [hh1_eq, map_div₀, ratPullback_toFunc, ratPullback_toFunc,
      aevalRat_group2Trans_toFunc, aevalRat_group2Trans_toFunc, haeq_univar t p₁, haeq_univar t q₀,
      ← mul_div_assoc] at h1
    have hQp_ne : ∀ R : Polynomial k, R ≠ 0 → toFunc (univarToPlane R) ≠ 0 := fun R hR =>
      toFunc_ne_zero_iff.mpr (fun h0 => hR ((univarToPlane_eq_zero_iff R).mp h0))
    have hQtF : toFunc (univarToPlane (q₀.comp (Polynomial.C (t 1) * Polynomial.X))) ≠ 0 :=
      hQp_ne _ (fun h0 => hq₀ (Polynomial.funext fun z => by
        have hne : t 1 ≠ 0 := hH_ne t ht
        have h := congr_arg (Polynomial.eval (z / t 1)) h0
        simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_zero] at h
        rw [mul_div_cancel₀ z hne] at h; exact h.trans Polynomial.eval_zero.symm))
    have hQxF : toFunc (univarToPlane q₀) ≠ 0 := hQp_ne _ hq₀
    rw [div_eq_div_iff hQtF hQxF] at h1
    have hpoly : univarToPlane (p₁.comp (Polynomial.C (t 1) * Polynomial.X)) * univarToPlane q₀ =
        MvPolynomial.C (χ t 1) * (univarToPlane p₁ * univarToPlane (q₀.comp (Polynomial.C (t 1) * Polynomial.X))) :=
      toFunc_injective (by simp only [toFunc_mul]; linear_combination h1)
    have hev := congr_arg (MvPolynomial.eval ![0, x]) hpoly
    simp only [eval_univarToPlane_eq, map_mul, MvPolynomial.eval_C, Matrix.cons_val_one, Matrix.cons_val_zero,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
    linear_combination hev
  have hq₀_nz : ∀ r : k, r ≠ 0 → q₀.eval r ≠ 0 := fun r hr hQr => by
    have hpr : p₁.eval r ≠ 0 := fun h0 => by
      obtain ⟨a, b, hab⟩ := hp₁q₀_cop
      have h1 := congr_arg (Polynomial.eval r) hab
      simp [h0, hQr] at h1
    have hfin : {s : k | q₀.eval (s * r) = 0}.Finite := by
      have hinj : Function.Injective (fun s : k => s * r) := fun a b h => mul_right_cancel₀ hr h
      exact (finite_eval_zero hq₀).preimage hinj.injOn
    have hEq : H₁ ∩ {s : k | q₀.eval (s * r) ≠ 0} = H₁ \ {s : k | q₀.eval (s * r) = 0} := by
      ext s; simp [and_comm]
    have hinf : (H₁ ∩ {s : k | q₀.eval (s * r) ≠ 0}).Infinite := by
      rw [hEq]; exact hH₁_inf.sdiff hfin
    obtain ⟨s, ⟨⟨a₀, ha⟩, hQsr⟩⟩ := hinf.nonempty
    have hid := hpb1_poly ![a₀, s] ha r
    change p₁.eval (s * r) * q₀.eval r = χ ![a₀, s] 1 * p₁.eval r * q₀.eval (s * r) at hid
    rw [hQr, mul_zero] at hid
    exact mul_ne_zero (hχ_ne ![a₀, s] ha) (mul_ne_zero hpr hQsr) (by rw [← mul_assoc]; exact hid.symm)
  -- Factor `p₁ = X ^ a * P₀` and `q₀ = X ^ b * Q₀` with `P₀(0) ≠ 0`, `Q₀(0) ≠ 0`!
  obtain ⟨a, P₀, hP₀, hP₀0, hp₁_fac⟩ := hfactor_X_any p₁ hp₁_ne
  obtain ⟨b, Q₀, hQ₀, hQ₀0, hq₀_fac⟩ := hfactor_X_any q₀ hq₀
  have hQ₀_noroot : ∀ r : k, Q₀.eval r ≠ 0 := fun r => by
    by_cases hr0 : r = 0
    · rw [hr0]; exact hQ₀0
    · intro hQr
      have hqr : q₀.eval r = 0 := by rw [hq₀_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hQr, mul_zero]
      have hpr : p₁.eval r ≠ 0 := fun h0 => by
        obtain ⟨u, v, huv⟩ := hp₁q₀_cop
        have h1 := congr_arg (Polynomial.eval r) huv
        simp [h0, hqr] at h1
      have hfin : {s : k | q₀.eval (s * r) = 0}.Finite := by
        have hinj : Function.Injective (fun s : k => s * r) := fun x y h => mul_right_cancel₀ hr0 h
        exact (finite_eval_zero hq₀).preimage hinj.injOn
      have hEq : H₁ ∩ {s : k | q₀.eval (s * r) ≠ 0} = H₁ \ {s : k | q₀.eval (s * r) = 0} := by
        ext s; simp [and_comm]
      have hinf : (H₁ ∩ {s : k | q₀.eval (s * r) ≠ 0}).Infinite := by
        rw [hEq]; exact hH₁_inf.sdiff hfin
      obtain ⟨s, ⟨⟨a₀, ha⟩, hQsr⟩⟩ := hinf.nonempty
      have hid := hpb1_poly ![a₀, s] ha r
      change p₁.eval (s * r) * q₀.eval r = χ ![a₀, s] 1 * p₁.eval r * q₀.eval (s * r) at hid
      rw [hqr, mul_zero] at hid
      exact mul_ne_zero (hχ_ne ![a₀, s] ha) (mul_ne_zero hpr hQsr) (by rw [← mul_assoc]; exact hid.symm)
  have hQ₀_deg0 : Q₀.natDegree = 0 := by
    by_contra hne
    have hdeg_ne : Q₀.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hQ₀]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_ne_zero hne))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q₀ hdeg_ne
    exact hQ₀_noroot r hr
  obtain ⟨q₀_c, hq₀_c_ne, hq₀_c_eq⟩ : ∃ c : k, c ≠ 0 ∧ Q₀ = Polynomial.C c :=
    ⟨Q₀.coeff 0, fun h0 => hQ₀ (by rw [Polynomial.eq_C_of_natDegree_eq_zero hQ₀_deg0, h0, map_zero]),
      Polynomial.eq_C_of_natDegree_eq_zero hQ₀_deg0⟩
  let p₂ : Polynomial k := Polynomial.C q₀_c⁻¹ * P₀
  have hp₂_ne : p₂ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hq₀_c_ne)) hP₀
  have hp₂_0 : p₂.eval 0 ≠ 0 := by
    dsimp only [p₂]; rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_ne_zero (inv_ne_zero hq₀_c_ne) hP₀0
  let d_z : ℤ := (a : ℤ) - (b : ℤ)
  have hh1_decomp : h.2 = toFunc (univarToPlane p₂) * intPowFunc (MvPolynomial.X 1) d_z := by
    change ratTuple h 1 = _
    rw [hh1_eq, hp₁_fac, hq₀_fac, hq₀_c_eq]
    have hmap_p : univarToPlane (Polynomial.X ^ a * P₀) = MvPolynomial.X 1 ^ a * univarToPlane P₀ := by
      simp only [map_mul, map_pow, univarToPlane_X]
    have hmap_q : univarToPlane (Polynomial.X ^ b * Polynomial.C q₀_c) = MvPolynomial.X 1 ^ b * MvPolynomial.C q₀_c := by
      simp only [map_mul, map_pow, univarToPlane_X, univarToPlane_C]
    rw [hmap_p, hmap_q]
    have hX_ne : toFunc (MvPolynomial.X (1 : Fin 2)) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero (R := k) (1 : Fin 2))
    have hQc_ne : toFunc (MvPolynomial.C q₀_c) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hq₀_c_ne)
    unfold intPowFunc
    rw [zpow_sub₀ hX_ne (a : ℤ) (b : ℤ), zpow_natCast, zpow_natCast]
    have hp2_eq : toFunc (univarToPlane P₀) / toFunc (MvPolynomial.C q₀_c) = toFunc (univarToPlane p₂) := by
      dsimp only [p₂]; simp only [map_mul, univarToPlane_C, toFunc_mul]
      rw [div_eq_iff hQc_ne]
      calc toFunc (univarToPlane P₀)
          = (toFunc (MvPolynomial.C q₀_c) * toFunc (MvPolynomial.C q₀_c⁻¹)) * toFunc (univarToPlane P₀) := by
              rw [← toFunc_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hq₀_c_ne, map_one, toFunc_one, one_mul]
        _ = toFunc (MvPolynomial.C q₀_c⁻¹) * toFunc (univarToPlane P₀) * toFunc (MvPolynomial.C q₀_c) := by ring
    rw [toFunc_mul, toFunc_mul, toFunc_pow, toFunc_pow, ← hp2_eq]
    field_simp [hX_ne, hQc_ne]
  have hp₂_pb_nz : ∀ (t : Fin 2 → k), t ∈ H → ∀ y : k, y ≠ 0 →
      p₂.eval (t 1 * y) * (t 1) ^ d_z = χ t 1 * p₂.eval y := fun t ht y hy0 => by
    have ht1_ne : t 1 ≠ 0 := hH_ne t ht
    have hdiv := hpb1_poly t ht y
    rw [hp₁_fac, hq₀_fac, hq₀_c_eq] at hdiv
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow] at hdiv
    simp only [p₂, Polynomial.eval_mul, Polynomial.eval_C]
    have hzd : (t 1) ^ a = (t 1) ^ d_z * (t 1) ^ b := by
      rw [← zpow_natCast (t 1) a, ← zpow_natCast (t 1) b, ← zpow_add₀ ht1_ne]
      congr 1; dsimp only [d_z]; ring
    rw [hzd] at hdiv
    have hqne := hq₀_c_ne
    have hyne := hy0
    field_simp [hqne, hyne] at hdiv ⊢
    linear_combination hdiv
  have hp₂_pb_poly : ∀ (t : Fin 2 → k), t ∈ H → ∀ x : k,
      p₂.eval (t 1 * x) * (t 1) ^ d_z = χ t 1 * p₂.eval x := fun t ht x => by
    let R : Polynomial k :=
      p₂.comp (Polynomial.C (t 1) * Polynomial.X) * Polynomial.C ((t 1) ^ d_z) -
      Polynomial.C (χ t 1) * p₂
    have hR0 : R = 0 := univar_eq_zero_of_infinite R (Set.univ \ {(0 : k)})
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))) fun y hy => by
        simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_C, Polynomial.eval_X]
        exact sub_eq_zero.mpr (hp₂_pb_nz t ht y (by simpa using hy))
    have hev := congr_arg (Polynomial.eval x) hR0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hev
    exact sub_eq_zero.mp hev
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    apply hh
    have hh0_z : h.1 = toFunc (MvPolynomial.C d₀) := by
      rw [hh0_eq, h0, map_zero, zero_mul, zero_add]
    rw [jacobian, hh0_z, pderivFunc_const, pderivFunc_const, zero_mul, zero_mul, sub_self]
  -- Evaluate `hp₂_pb_poly` at `x = 0` ⇒ `χ t 1 = (t 1) ^ d_z` ⇒ `p₂(t 1 * x) = p₂(x)` for all `t 1 ∈ H₁` ⇒ `p₂` is constant!
  have hχ_eq_dz : ∀ (t : Fin 2 → k), t ∈ H → χ t 1 = (t 1) ^ d_z := fun t ht => by
    have h0 := hp₂_pb_poly t ht 0
    rw [mul_zero] at h0
    exact mul_right_cancel₀ hp₂_0 (by rw [mul_comm ((t 1) ^ d_z)]; exact h0.symm)
  have hp₂_const_s : ∀ (s : k), s ∈ H₁ → ∀ y : k, p₂.eval (s * y) = p₂.eval y := fun s hs y => by
    obtain ⟨t₀, ht⟩ := hs
    have h1 := hp₂_pb_poly ![t₀, s] ht y
    have hχ1 : χ ![t₀, s] 1 = s ^ d_z := hχ_eq_dz ![t₀, s] ht
    rw [show (![t₀, s] : Fin 2 → k) 1 = s from rfl, hχ1] at h1
    have hs0 : s ≠ 0 := hH₁_ne s ⟨t₀, ht⟩
    exact mul_right_cancel₀ (zpow_ne_zero d_z hs0) (by rw [h1, mul_comm])
  have hp₂_deg0 : p₂.natDegree = 0 := by
    by_contra hne
    let d : ℕ := p₂.natDegree
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hne
    have hpow1 : ∀ s ∈ H₁, s ^ d = 1 := fun s hs => by
      have hcomp0 : p₂.comp (Polynomial.C s * Polynomial.X) - p₂ = 0 :=
        Polynomial.funext fun y => by simp [hp₂_const_s s hs y]
      have hc := congr_arg (fun p : Polynomial k => p.coeff d) hcomp0
      have hcoeff_c : ∀ (q : Polynomial k) (j : ℕ),
          (q.comp (Polynomial.C s * Polynomial.X)).coeff j = q.coeff j * s ^ j := fun q => by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => intro j; rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ha, hb, add_mul]
        | monomial n a =>
          intro j
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.X_comp, mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul,
            Polynomial.coeff_C_mul (a := a * s ^ n), Polynomial.coeff_C_mul (a := a), Polynomial.coeff_X_pow]
          by_cases h : j = n
          · subst h; simp
          · simp [h]
      rw [Polynomial.coeff_sub, Polynomial.coeff_zero, hcoeff_c p₂ d, sub_eq_zero] at hc
      have hlc : p₂.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₂_ne
      exact mul_left_cancel₀ hlc (hc.trans (mul_one _).symm)
    let P_z : Polynomial k := Polynomial.X ^ d - 1
    have hPz : P_z = 0 := univar_eq_zero_of_infinite P_z H₁ hH₁_inf fun s hs => by
      simp [P_z, hpow1 s hs]
    have hdeg : P_z.natDegree = d := Polynomial.natDegree_X_pow_sub_C (n := d) (r := 1)
    rw [hPz, Polynomial.natDegree_zero] at hdeg
    omega
  let c_end : k := p₂.eval 0
  have hc_end_ne : c_end ≠ 0 := hp₂_0
  have hp₂_eq : p₂ = Polynomial.C c_end := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hp₂_deg0
    apply Polynomial.funext; intro x
    rw [Polynomial.eval_C, hC, Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero]
  have hh1_monom : h.2 = toFunc (MvPolynomial.C c_end) * intPowFunc (MvPolynomial.X 1) d_z := by
    rw [hh1_decomp, hp₂_eq, univarToPlane_C]
  let m_end_z : ℤ := d_z
  have hm_ne : m_end_z ≠ 0 := by
    intro hm0
    apply hh
    have hh1_one : h.2 = toFunc (MvPolynomial.C c_end) := by
      rw [hh1_monom, show d_z = 0 from hm0, intPowFunc_zero, mul_one]
    rw [jacobian, hh1_one, pderivFunc_const, pderivFunc_const, mul_zero, mul_zero, sub_self]
  have h_eq : h = ratComp (group2Trans .GaGm ![d₀, 1])
      (Group2Endo.gagm c₀ c_end m_end_z hc₀_ne hc_end_ne hm_ne).toRatMap
      (Group2Endo.gagm c₀ c_end m_end_z hc₀_ne hc_end_ne hm_ne).jacobian_ne_zero := by
    apply Prod.ext
    · change h.1 = ratPullback (Group2Endo.gagm c₀ c_end m_end_z hc₀_ne hc_end_ne hm_ne).toRatMap
        (Group2Endo.gagm c₀ c_end m_end_z hc₀_ne hc_end_ne hm_ne).jacobian_ne_zero (group2Trans .GaGm ![d₀, 1]).1
      have hT0 : (group2Trans .GaGm ![d₀, 1]).1 = toFunc (MvPolynomial.X 0 + MvPolynomial.C d₀) := rfl
      rw [hT0, hh0_eq, ratPullback_toFunc]
      change toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C d₀) =
        aevalRat (toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0),
          toFunc (MvPolynomial.C c_end) * intPowFunc (MvPolynomial.X 1) m_end_z)
          (MvPolynomial.X 0 + MvPolynomial.C d₀)
      simp only [map_add, aevalRat_C, aevalRat_X0, toFunc_add, ← toFunc_C]
    · change h.2 = ratPullback (Group2Endo.gagm c₀ c_end m_end_z hc₀_ne hc_end_ne hm_ne).toRatMap
        (Group2Endo.gagm c₀ c_end m_end_z hc₀_ne hc_end_ne hm_ne).jacobian_ne_zero (group2Trans .GaGm ![d₀, 1]).2
      have hT1 : (group2Trans .GaGm ![d₀, 1]).2 = toFunc (MvPolynomial.C 1 * MvPolynomial.X 1) := rfl
      rw [hT1, hh1_monom, ratPullback_toFunc]
      change toFunc (MvPolynomial.C c_end) * intPowFunc (MvPolynomial.X 1) m_end_z =
        aevalRat (toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0),
          toFunc (MvPolynomial.C c_end) * intPowFunc (MvPolynomial.X 1) m_end_z)
          (MvPolynomial.C 1 * MvPolynomial.X 1)
      simp only [aevalRat_X1, map_one, one_mul]
  exact isGroupTranslateEndo_of_comp (Group2Endo.gagm c₀ c_end m_end_z hc₀_ne hc_end_ne hm_ne)
    (group2Trans .GaGm ![d₀, 1]) (group2Trans_isGroupTranslate .GaGm one_ne_zero) hh h_eq

/-! ### Unified rigidity dispatch and birational conjugation -/

theorem open_orbit_rigidity {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (ty : Group2Type) {h : PlaneRatMap k} (hh : jacobian h ≠ 0)
    (H : Set (Fin 2 → k))
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (hH_in : ∀ t ∈ H, InGroup2 (k := k) ty t)
    (hH_mul : ∀ s ∈ H, ∀ t ∈ H, group2Mul ty s t ∈ H)
    (χ : (Fin 2 → k) → (Fin 2 → k))
    (hχ_in : ∀ t ∈ H, InGroup2 (k := k) ty (χ t))
    (hequiv : ∀ (t : Fin 2 → k) (ht : t ∈ H),
      ratComp h (group2Trans ty t) (by exact isGroupTranslate_dom (group2Trans_isGroupTranslate ty (hH_in t ht))) =
      ratComp (group2Trans ty (χ t)) h hh) :
    IsGroupTranslateEndo h := by
  cases ty with
  | Ga2 => exact open_orbit_rigidity_ga2 hh H hH χ hequiv
  | Gm2 => exact open_orbit_rigidity_gm2 hh H hH hH_in χ hχ_in hequiv
  | GaGm => exact open_orbit_rigidity_gagm hh H hH hH_in hH_mul χ hχ_in hequiv

theorem open_orbit_rigidity_of_birat {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (ty : Group2Type) {f : PlaneRatMap k} (hf : jacobian f ≠ 0)
    (H : Set (Fin 2 → k))
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (hH_in : ∀ t ∈ H, InGroup2 (k := k) ty t)
    (hH_mul : ∀ s ∈ H, ∀ t ∈ H, group2Mul ty s t ∈ H)
    (χ : (Fin 2 → k) → (Fin 2 → k))
    (hχ_in : ∀ t ∈ H, InGroup2 (k := k) ty (χ t))
    (hequiv : ∀ (t : Fin 2 → k) (ht : t ∈ H),
      ratComp f (group2Trans ty t) (by exact isGroupTranslate_dom (group2Trans_isGroupTranslate ty (hH_in t ht))) =
      ratComp (group2Trans ty (χ t)) f hf) :
    IsGroupTranslateEndo f :=
  open_orbit_rigidity ty hf H hH hH_in hH_mul χ hχ_in hequiv

end DML.PlaneModelsCover.FiniteGroupAction
