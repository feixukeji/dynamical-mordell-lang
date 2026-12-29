import FiniteGroupActionHelpers

/-!
# Univariate multiplicative and additive-multiplicative rigidity (§16.3)

Proves:
- `poly_eq_C_mul_X_pow_of_no_nonzero_root`: over an algebraically closed field, a nonzero univariate
  polynomial with no nonzero roots is `C p.leadingCoeff * X ^ p.natDegree`.
- `univar_mul_hom_eq_zpow_direct`: a univariate rational function `w(X₁)` satisfying
  `w(x * t) = w(x) * w(t)` off poles over an algebraically closed field of char 0 is `c * X₁ ^ m`.
- `univar_add_mul_eq_const`: a univariate rational function `w(X₁)` satisfying
  `w(x * t) = w(x) + w(t)` off poles over an algebraically closed field of char 0 is constant.
-/

noncomputable section

namespace DML.PlaneModelsCover.FiniteGroupAction

/-- Over an algebraically closed field, a nonzero polynomial with no nonzero roots is a monomial. -/
lemma poly_eq_C_mul_X_pow_of_no_nonzero_root {k : Type*} [Field k] [IsAlgClosed k]
    (p : Polynomial k) (hp : p ≠ 0) (hno : ∀ r : k, r ≠ 0 → p.eval r ≠ 0) :
    p = Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree := by
  suffices h : ∀ n : ℕ, ∀ q : Polynomial k, q ≠ 0 → q.natDegree = n →
      (∀ r : k, r ≠ 0 → q.eval r ≠ 0) → q = Polynomial.C q.leadingCoeff * Polynomial.X ^ n from
    h p.natDegree p hp rfl hno
  intro n
  induction n with
  | zero =>
    intro q _ hdeg _
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp [Polynomial.leadingCoeff_C]
  | succ m ih =>
    intro q hq hdeg hq_no
    have hdeg_ne : q.degree ≠ 0 := fun h0 => by
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
    have hr0 : r = 0 := by by_contra hne; exact hq_no r hne hr
    subst hr0
    obtain ⟨q₁, hq₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    rw [Polynomial.C_0, sub_zero] at hq₁_eq
    have hq₁_ne : q₁ ≠ 0 := fun h0 => hq (by rw [hq₁_eq, h0, mul_zero])
    have hq₁_deg : q₁.natDegree = m := by
      have h1 := congr_arg Polynomial.natDegree hq₁_eq
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq₁_ne, Polynomial.natDegree_X] at h1; omega
    have hq₁_no : ∀ s : k, s ≠ 0 → q₁.eval s ≠ 0 := fun s hs h0 =>
      hq_no s hs (by rw [hq₁_eq, Polynomial.eval_mul, Polynomial.eval_X, h0, mul_zero])
    have hq₁_lc : q₁.leadingCoeff = q.leadingCoeff := by
      rw [hq₁_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
    calc q = Polynomial.X * q₁ := hq₁_eq
      _ = Polynomial.X * (Polynomial.C q₁.leadingCoeff * Polynomial.X ^ m) := by
          conv_lhs => arg 2; rw [ih q₁ hq₁_ne hq₁_deg hq₁_no]
      _ = Polynomial.C q.leadingCoeff * Polynomial.X ^ (m + 1) := by
          rw [hq₁_lc, pow_succ', mul_comm Polynomial.X, mul_assoc, mul_comm (Polynomial.X ^ m)]

lemma roundtrip_univarToPlane {k : Type*} [CommSemiring k] (p : Polynomial k) :
    univarOfPlane (univarToPlane p) = p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X,
        map_mul, map_pow, univarOfPlane_C, univarOfPlane_X1, Polynomial.C_mul_X_pow_eq_monomial]

lemma toFunc_univarToPlane_eq_zero_iff {k : Type*} [Field k] (r : Polynomial k) :
    toFunc (univarToPlane r) = 0 ↔ r = 0 := by
  constructor
  · intro h
    have := congr_arg univarOfPlane (toFunc_injective (h.trans (map_zero _).symm))
    rwa [roundtrip_univarToPlane, map_zero] at this
  · intro h; rw [h, map_zero, toFunc_zero]

lemma finite_eval_zero {k : Type*} [Field k] {f : Polynomial k} (hf : f ≠ 0) :
    Set.Finite {x : k | f.eval x = 0} := by
  classical
  exact Set.Finite.subset f.roots.toFinset.finite_toSet fun x hx =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hx)

lemma natDegree_eq_zero_of_derivative_eq_zero {k : Type*} [Field k] [CharZero k]
    {r : Polynomial k} (hdr : r.derivative = 0) : r.natDegree = 0 := by
  by_contra hne
  have hge : 1 ≤ r.natDegree := by omega
  have hlc := congr_arg (fun f : Polynomial k => f.coeff (r.natDegree - 1)) hdr
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show r.natDegree - 1 + 1 = r.natDegree by omega] at hlc
  have hrc : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; rw [h0] at hne; simp at hne)
  have h1 : ((r.natDegree - 1 : ℕ) : k) + 1 = (r.natDegree : k) := by
    rw [Nat.cast_sub hge, Nat.cast_one, sub_add_cancel]
  rw [h1] at hlc
  exact mul_ne_zero hrc (Nat.cast_ne_zero.mpr (by omega)) hlc

lemma pderivFunc_univarToPlane {k : Type*} [Field k] [CharZero k] (r : Polynomial k) :
    pderivFunc 1 (toFunc (univarToPlane r)) = toFunc (univarToPlane r.derivative) := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, toFunc_add, pderivFunc_add, ha, hb, map_add, toFunc_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow,
        map_mul, map_pow, univarToPlane_C, univarToPlane_X,
        toFunc_mul, toFunc_pow, pderivFunc_mul, pderivFunc_const, zero_mul, zero_add,
        pderivFunc_pow, pderivFunc_X]
    simp only [↓reduceIte, mul_one]
    have hcast : (n : PlaneFunc k) = toFunc (MvPolynomial.C (n : k)) := by
      rw [toFunc_C]; simp
    rw [hcast, map_mul, map_mul, map_mul, map_pow, univarToPlane_C, univarToPlane_C, univarToPlane_X,
        toFunc_mul, toFunc_mul, toFunc_pow]
    ring

lemma eval_aeval_C_mul_X {k : Type*} [CommSemiring k] (c x : k) (r : Polynomial k) :
    (Polynomial.aeval (Polynomial.C c * Polynomial.X) r).eval x = r.eval (c * x) := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.algebraMap_eq, mul_pow]

/-- A univariate rational function `w(X₁)` satisfying `w(x * t) = w(x) * w(t)` off poles over an
algebraically closed field of characteristic zero is a monomial `c * X₁ ^ m` (`m : ℤ`). -/
theorem univar_mul_hom_eq_zpow_direct {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (w : PlaneFunc k) (p q : Polynomial k) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hw_eq : w = toFunc (univarToPlane p) / toFunc (univarToPlane q))
    (hmul : ∀ x t : k, x ≠ 0 → t ≠ 0 → q.eval x ≠ 0 → q.eval t ≠ 0 → q.eval (x * t) ≠ 0 →
      (p.eval (x * t) : k) * (q.eval x) * (q.eval t) =
        (p.eval x) * (p.eval t) * (q.eval (x * t))) :
    ∃ (c : k) (m : ℤ), w = toFunc (MvPolynomial.C c) * intPowFunc (MvPolynomial.X 1) m := by
  classical
  by_cases hp0 : p = 0
  · exact ⟨0, 0, by rw [hw_eq, hp0]; simp [intPowFunc_zero, toFunc_zero]⟩
  have hfin_scale : ∀ (f : Polynomial k) (r : k), f ≠ 0 → r ≠ 0 →
      Set.Finite {x : k | f.eval (r * x⁻¹) = 0} := fun f r hf hr =>
    ((Set.finite_singleton (0 : k)).union (f.roots.toFinset.finite_toSet.image (fun y => r * y⁻¹))).subset fun x hx => by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨r * x⁻¹, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hx), by field_simp [hr, hx0]⟩
  have hno_p : ∀ r : k, r ≠ 0 → p.eval r ≠ 0 := by
    intro r hr hpr0
    have hqr : q.eval r ≠ 0 := fun hqr0 => by
      have hunit := hcop.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr hpr0) (Polynomial.dvd_iff_isRoot.mpr hqr0)
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      rw [Polynomial.natDegree_X_sub_C] at h0; omega
    have hsub : {x : k | x ≠ 0 ∧ p.eval x ≠ 0 ∧ q.eval x ≠ 0 ∧ p.eval (r * x⁻¹) ≠ 0 ∧ q.eval (r * x⁻¹) ≠ 0} =
        Set.univ \ ({0} ∪ {x | p.eval x = 0} ∪ {x | q.eval x = 0} ∪ {x | p.eval (r * x⁻¹) = 0} ∪ {x | q.eval (r * x⁻¹) = 0}) := by
      ext x; simp [not_or, and_assoc]
    have hinf_x : Set.Infinite {x : k | x ≠ 0 ∧ p.eval x ≠ 0 ∧ q.eval x ≠ 0 ∧ p.eval (r * x⁻¹) ≠ 0 ∧ q.eval (r * x⁻¹) ≠ 0} := by
      rw [hsub]
      exact Set.infinite_univ.sdiff
        (((((Set.finite_singleton 0).union (finite_eval_zero hp0)).union (finite_eval_zero hq)).union
          (hfin_scale p r hp0 hr)).union (hfin_scale q r hq hr))
    obtain ⟨x₁, hx₁, hpx₁, hqx₁, hpt₁, hqt₁⟩ := hinf_x.nonempty
    set t₁ := r * x₁⁻¹
    have hxt₁ : x₁ * t₁ = r := by
      show x₁ * (r * x₁⁻¹) = r; rw [mul_left_comm, mul_inv_cancel₀ hx₁, mul_one]
    have hEq := hmul x₁ t₁ hx₁ (mul_ne_zero hr (inv_ne_zero hx₁)) hqx₁ hqt₁ (by rw [hxt₁]; exact hqr)
    rw [hxt₁, hpr0, zero_mul, zero_mul] at hEq
    exact mul_ne_zero (mul_ne_zero hpx₁ hpt₁) hqr hEq.symm
  have hno_q : ∀ r : k, r ≠ 0 → q.eval r ≠ 0 := by
    intro r hr hqr0
    have hpr := hno_p r hr
    have hsub : {t : k | t ≠ 0 ∧ q.eval t ≠ 0 ∧ p.eval t ≠ 0 ∧ q.eval (r * t⁻¹) ≠ 0} =
        Set.univ \ ({0} ∪ {t | q.eval t = 0} ∪ {t | p.eval t = 0} ∪ {t | q.eval (r * t⁻¹) = 0}) := by
      ext t; simp [not_or, and_assoc]
    obtain ⟨t₀, ht₀, hqt₀, hpt₀, hqrt₀⟩ := (show Set.Infinite
      {t : k | t ≠ 0 ∧ q.eval t ≠ 0 ∧ p.eval t ≠ 0 ∧ q.eval (r * t⁻¹) ≠ 0} by
      rw [hsub]; exact Set.infinite_univ.sdiff
        ((((Set.finite_singleton 0).union (finite_eval_zero hq)).union (finite_eval_zero hp0)).union
          (hfin_scale q r hq hr))).nonempty
    let L := Polynomial.aeval (Polynomial.C t₀ * Polynomial.X) p * q * Polynomial.C (q.eval t₀)
    let R := p * Polynomial.C (p.eval t₀) * Polynomial.aeval (Polynomial.C t₀ * Polynomial.X) q
    have hLR0 : L - R = 0 := by
      by_contra hne
      have hfin_qt : Set.Finite {x : k | q.eval (t₀ * x) = 0} :=
        Set.Finite.subset (q.roots.toFinset.finite_toSet.image (fun y => t₀⁻¹ * y)) fun x hx =>
          ⟨t₀ * x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx),
            by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ht₀, one_mul]⟩
      obtain ⟨x, _, hx⟩ :=
        (Set.infinite_univ.sdiff
          ((((Set.finite_singleton (0 : k)).union (finite_eval_zero hne)).union (finite_eval_zero hq)).union hfin_qt)).nonempty
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hx
      apply hx.1.1.2
      simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, sub_eq_zero, L, R, Polynomial.eval_mul,
        Polynomial.eval_C, eval_aeval_C_mul_X]
      have hEq := hmul x t₀ hx.1.1.1 ht₀ hx.1.2 hqt₀ (by rw [mul_comm x t₀]; exact hx.2)
      rw [mul_comm x t₀] at hEq; exact hEq
    have hEq0 : (L - R).eval (r * t₀⁻¹) = 0 := by rw [hLR0, Polynomial.eval_zero]
    simp only [L, R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      eval_aeval_C_mul_X, sub_eq_zero] at hEq0
    have hmul_rt : t₀ * (r * t₀⁻¹) = r := by rw [mul_left_comm, mul_inv_cancel₀ ht₀, mul_one]
    rw [hmul_rt, hqr0, mul_zero] at hEq0
    exact mul_ne_zero (mul_ne_zero hpr hqrt₀) hqt₀ hEq0
  have hp_mon := poly_eq_C_mul_X_pow_of_no_nonzero_root p hp0 hno_p
  have hq_mon := poly_eq_C_mul_X_pow_of_no_nonzero_root q hq hno_q
  set a := p.leadingCoeff
  set m := p.natDegree
  set b := q.leadingCoeff
  set n := q.natDegree
  have hq_lc : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  refine ⟨a / b, (m : ℤ) - (n : ℤ), ?_⟩
  rw [hw_eq, hp_mon, hq_mon, map_mul, map_mul, map_pow, map_pow, univarToPlane_C,
      univarToPlane_C, univarToPlane_X]
  unfold intPowFunc
  have hX_ne : toFunc (MvPolynomial.X (1 : Fin 2)) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero (R := k) (1 : Fin 2))
  rw [zpow_sub₀ hX_ne, zpow_natCast, zpow_natCast]
  simp only [toFunc_mul, toFunc_pow]
  have hcq : toFunc (MvPolynomial.C b) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hq_lc)
  field_simp [hcq, hX_ne]
  rw [← toFunc_mul, ← MvPolynomial.C_mul, mul_div_cancel₀ _ hq_lc]

/-- A univariate rational function `w(X₁)` (`pderivFunc 0 w = 0`) satisfying
`w(x * t) = w(x) + w(t)` for all `x, t ∈ k^*` off poles over an algebraically closed field of
characteristic zero is constant. -/
theorem univar_add_mul_eq_const {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (w : PlaneFunc k) (hw0 : pderivFunc 0 w = 0)
    (p q : Polynomial k) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hw_eq : w = toFunc (univarToPlane p) / toFunc (univarToPlane q))
    (hadd : ∀ x t : k, x ≠ 0 → t ≠ 0 → q.eval t ≠ 0 →
      (p.eval (x * t) : k) * (q.eval x) * (q.eval t) =
        ((p.eval x) * (q.eval t) + (p.eval t) * (q.eval x)) * (q.eval (x * t))) :
    ∃ c : k, w = toFunc (MvPolynomial.C c) := by
  classical
  by_cases hd0 : pderivFunc 1 w = 0
  · exact planeFunc_eq_C_of_pderiv_zero hw0 hd0
  · exfalso
    have hinf_q : Set.Infinite {t : k | t ≠ 0 ∧ q.eval t ≠ 0} := by
      have hsub : {t : k | t ≠ 0 ∧ q.eval t ≠ 0} = Set.univ \ ({0} ∪ {t | q.eval t = 0}) := by
        ext t; simp [not_or]
      rw [hsub]; exact Set.infinite_univ.sdiff ((Set.finite_singleton 0).union (finite_eval_zero hq))
    let A : Polynomial k := Polynomial.derivative p * q - p * Polynomial.derivative q
    have hpoly_t : ∀ t : k, t ≠ 0 → q.eval t ≠ 0 →
        Polynomial.aeval (Polynomial.C t * Polynomial.X) p * q * Polynomial.C (q.eval t) =
        (p * Polynomial.C (q.eval t) + Polynomial.C (p.eval t) * q) *
          Polynomial.aeval (Polynomial.C t * Polynomial.X) q := by
      intro t ht hqt
      let L := Polynomial.aeval (Polynomial.C t * Polynomial.X) p * q * Polynomial.C (q.eval t)
      let R := (p * Polynomial.C (q.eval t) + Polynomial.C (p.eval t) * q) *
        Polynomial.aeval (Polynomial.C t * Polynomial.X) q
      have hD0 : L - R = 0 := by
        by_contra hne
        obtain ⟨x, _, h⟩ := (Set.infinite_univ.sdiff ((Set.finite_singleton 0).union (finite_eval_zero hne))).nonempty
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
        apply h.2
        simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, sub_eq_zero, L, R, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C, eval_aeval_C_mul_X]
        rw [mul_comm t x]; exact hadd x t h.1 ht hqt
      exact sub_eq_zero.mp hD0
    have hderiv_aeval : ∀ (t : k) (r : Polynomial k),
        (Polynomial.aeval (Polynomial.C t * Polynomial.X) r).derivative =
        Polynomial.C t * Polynomial.aeval (Polynomial.C t * Polynomial.X) r.derivative := fun t r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb, mul_add]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
          Polynomial.algebraMap_eq]
        ring
    have hA_rel : ∀ t₀ t : k, t₀ ≠ 0 → t ≠ 0 → q.eval t₀ ≠ 0 → q.eval t ≠ 0 →
        t * A.eval (t₀ * t) * (q.eval t₀) ^ 2 = A.eval t₀ * (q.eval (t₀ * t)) ^ 2 := by
      intro t₀ t ht₀ ht hqt₀ hqt
      have hd := congr_arg (fun r : Polynomial k => r.derivative.eval t₀) (hpoly_t t ht hqt)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_C,
        zero_mul, mul_zero, zero_add, add_zero, hderiv_aeval, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, eval_aeval_C_mul_X] at hd
      rw [mul_comm t t₀] at hd
      have hU := hadd t₀ t ht₀ ht hqt
      have h2 : q.eval t * (t * A.eval (t₀ * t) * (q.eval t₀) ^ 2 * (q.eval t) ^ 2 -
          A.eval t₀ * (q.eval t) ^ 2 * (q.eval (t₀ * t)) ^ 2) = 0 := by
        dsimp only [A]; simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        linear_combination
          (q.eval t₀ * (q.eval t) ^ 2 * q.eval (t₀ * t)) * hd -
          (q.derivative.eval t₀ * (q.eval t) ^ 2 * q.eval (t₀ * t) +
            t * q.derivative.eval (t₀ * t) * q.eval t₀ * (q.eval t) ^ 2) * hU
      have h2' : t * A.eval (t₀ * t) * (q.eval t₀) ^ 2 * (q.eval t) ^ 2 -
          A.eval t₀ * (q.eval t) ^ 2 * (q.eval (t₀ * t)) ^ 2 = 0 :=
        (mul_eq_zero.mp h2).resolve_left hqt
      apply mul_right_cancel₀ (pow_ne_zero 2 hqt)
      calc t * A.eval (t₀ * t) * (q.eval t₀) ^ 2 * (q.eval t) ^ 2
          = A.eval t₀ * (q.eval t) ^ 2 * (q.eval (t₀ * t)) ^ 2 := sub_eq_zero.mp h2'
        _ = A.eval t₀ * (q.eval (t₀ * t)) ^ 2 * (q.eval t) ^ 2 := by ring
    have hA0 : A = 0 := by
      by_contra hAne
      have hinf_A : Set.Infinite {t₀ : k | t₀ ≠ 0 ∧ q.eval t₀ ≠ 0 ∧ A.eval t₀ ≠ 0} := by
        have hsub : {t₀ : k | t₀ ≠ 0 ∧ q.eval t₀ ≠ 0 ∧ A.eval t₀ ≠ 0} =
            Set.univ \ ({0} ∪ {t₀ | q.eval t₀ = 0} ∪ {t₀ | A.eval t₀ = 0}) := by
          ext t; simp [not_or, and_assoc]
        rw [hsub]
        exact Set.infinite_univ.sdiff
          (((Set.finite_singleton 0).union (finite_eval_zero hq)).union (finite_eval_zero hAne))
      by_cases hq_no : ∀ r : k, r ≠ 0 → q.eval r ≠ 0
      · have hq_mon := poly_eq_C_mul_X_pow_of_no_nonzero_root q hq hq_no
        have hq_lc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
        by_cases hqd : q.natDegree = 0
        · set q₀ := q.coeff 0
          have hqC : q = Polynomial.C q₀ := Polynomial.eq_C_of_natDegree_eq_zero hqd
          have hqc0 : q₀ ≠ 0 := fun h0 => hq (by rw [hqC, h0, map_zero])
          have hA_eq : A = Polynomial.C q₀ * p.derivative := by
            dsimp only [A]; conv_lhs => rw [hqC]
            rw [Polynomial.derivative_C, mul_zero, sub_zero]; ring
          obtain ⟨t₀, ht₀, hqt₀⟩ := hinf_q.nonempty
          have hp'_rel : ∀ t : k, t ≠ 0 → t * p.derivative.eval (t₀ * t) = p.derivative.eval t₀ := fun t ht => by
            have hqt : q.eval t ≠ 0 := fun h0 => by rw [hqC, Polynomial.eval_C] at h0; exact hqc0 h0
            have hrel := hA_rel t₀ t ht₀ ht hqt₀ hqt
            rw [hA_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C] at hrel
            simp only [hqC, Polynomial.eval_C] at hrel
            apply mul_left_cancel₀ (mul_ne_zero hqc0 (pow_ne_zero 2 hqc0))
            linear_combination hrel
          let P₀ : Polynomial k :=
            Polynomial.X * Polynomial.aeval (Polynomial.C t₀ * Polynomial.X) p.derivative -
              Polynomial.C (p.derivative.eval t₀)
          have hP0 : P₀ = 0 := by
            by_contra hP₀ne
            obtain ⟨t, _, h⟩ := (Set.infinite_univ.sdiff ((Set.finite_singleton 0).union (finite_eval_zero hP₀ne))).nonempty
            have ht0 : t ≠ 0 := fun h0 => h (Or.inl h0)
            apply h; right
            simp only [Set.mem_ofPred_eq, P₀, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, eval_aeval_C_mul_X, sub_eq_zero]
            exact hp'_rel t ht0
          have h0 : p.derivative.eval t₀ = 0 := by
            have h := congr_arg (Polynomial.eval 0) hP0
            simp only [P₀, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, zero_mul, zero_sub, neg_eq_zero, Polynomial.eval_zero] at h
            exact h
          have hP₁ : Polynomial.X * Polynomial.aeval (Polynomial.C t₀ * Polynomial.X) p.derivative = 0 := by
            dsimp only [P₀] at hP0; rw [h0, map_zero, sub_zero] at hP0; exact hP0
          have hzero : Polynomial.aeval (Polynomial.C t₀ * Polynomial.X) p.derivative = 0 :=
            (mul_eq_zero.mp hP₁).resolve_left Polynomial.X_ne_zero
          have hp'0 : p.derivative = 0 := Polynomial.funext fun z => by
            have hz := congr_arg (Polynomial.eval (t₀⁻¹ * z)) hzero
            rw [eval_aeval_C_mul_X, Polynomial.eval_zero,
                show t₀ * (t₀⁻¹ * z) = z by field_simp [ht₀]] at hz
            rw [Polynomial.eval_zero]; exact hz
          have hp'0 : p.derivative = 0 := Polynomial.funext fun z => by
            have hz := congr_arg (Polynomial.eval (t₀⁻¹ * z)) hzero
            rw [eval_aeval_C_mul_X, Polynomial.eval_zero, show t₀ * (t₀⁻¹ * z) = z by field_simp [ht₀]] at hz
            rw [Polynomial.eval_zero]; exact hz
          rw [hA_eq, hp'0, mul_zero] at hAne; exact hAne rfl
        · set d := q.natDegree
          have hd_pos : 1 ≤ d := by omega
          have hA_monom : ∃ c_A : k, c_A ≠ 0 ∧ A = Polynomial.C c_A * Polynomial.X ^ (2 * d - 1) := by
            obtain ⟨t₀, ht₀, hqt₀, hAt₀⟩ := hinf_A.nonempty
            set c_A := A.eval t₀ * t₀ * ((t₀ ^ (2 * d))⁻¹)
            have hcA : c_A ≠ 0 := mul_ne_zero (mul_ne_zero hAt₀ ht₀) (inv_ne_zero (pow_ne_zero _ ht₀))
            let D_poly : Polynomial k := A - Polynomial.C c_A * Polynomial.X ^ (2 * d - 1)
            have hD0 : D_poly = 0 := by
              by_contra hDne
              obtain ⟨s, _, h⟩ := (Set.infinite_univ.sdiff ((Set.finite_singleton 0).union (finite_eval_zero hDne))).nonempty
              have hs0 : s ≠ 0 := fun h0 => h (Or.inl h0)
              apply h; right
              have hqs : q.eval (s * t₀⁻¹) ≠ 0 := fun h0 => by
                rw [hq_mon, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                    Polynomial.eval_X, mul_pow] at h0
                exact mul_ne_zero hq_lc (mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ (inv_ne_zero ht₀))) h0
              have hrel := hA_rel t₀ (s * t₀⁻¹) ht₀ (mul_ne_zero hs0 (inv_ne_zero ht₀)) hqt₀ hqs
              have hmul_st : t₀ * (s * t₀⁻¹) = s := by rw [mul_left_comm, mul_inv_cancel₀ ht₀, mul_one]
              rw [hmul_st] at hrel
              have hq_t0 : q.eval t₀ = q.leadingCoeff * t₀ ^ d := by
                conv_lhs => rw [hq_mon]
                rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
              have hq_s : q.eval s = q.leadingCoeff * s ^ d := by
                conv_lhs => rw [hq_mon]
                rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
              rw [hq_t0, hq_s] at hrel
              have hAs : A.eval s = c_A * s ^ (2 * d - 1) := by
                dsimp only [c_A]
                have hs_pow : s ^ (2 * d) = s * s ^ (2 * d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                have ht0_ne : t₀ ^ (2 * d) ≠ 0 := pow_ne_zero _ ht₀
                have hrel' : s * t₀⁻¹ * A.eval s * t₀ ^ (2 * d) = A.eval t₀ * s ^ (2 * d) := by
                  apply mul_right_cancel₀ (pow_ne_zero 2 hq_lc)
                  linear_combination hrel
                rw [hs_pow] at hrel'
                have h1 : A.eval s * (s * t₀ ^ (2 * d)) =
                    (A.eval t₀ * t₀ * (t₀ ^ (2 * d))⁻¹ * s ^ (2 * d - 1)) * (s * t₀ ^ (2 * d)) :=
                  mul_left_cancel₀ (mul_ne_zero hs0 ht0_ne) (a := s * t₀ ^ (2 * d)) (by
                    have h0' : t₀⁻¹ * t₀ = 1 := inv_mul_cancel₀ ht₀
                    have h1' : t₀ ^ (2 * d) * (t₀ ^ (2 * d))⁻¹ = 1 := mul_inv_cancel₀ ht0_ne
                    linear_combination (s * t₀ * t₀ ^ (2 * d)) * hrel' -
                      (A.eval s * s ^ 2 * t₀ ^ (2 * d) * t₀ ^ (2 * d)) * h0' -
                      (A.eval t₀ * s ^ 2 * s ^ (2 * d - 1) * t₀ * t₀ ^ (2 * d)) * h1')
                exact mul_left_cancel₀ (mul_ne_zero hs0 ht0_ne) (a := s * t₀ ^ (2 * d)) (by linear_combination h1)
              simp only [Set.mem_ofPred_eq, D_poly, Polynomial.eval_sub, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hAs, sub_self]
            exact ⟨c_A, hcA, sub_eq_zero.mp hD0⟩
          obtain ⟨c_A, hcA, hA_eq⟩ := hA_monom
          have hp0 : p ≠ 0 := fun h0 => hAne (by simp [A, h0])
          have hp_factor : ∃ (k₀ : ℕ) (p₀ : Polynomial k), p₀ ≠ 0 ∧ p₀.eval 0 ≠ 0 ∧
              p = Polynomial.X ^ k₀ * p₀ := by
            suffices ∀ n : ℕ, ∀ r : Polynomial k, r ≠ 0 → r.natDegree = n →
                ∃ (k₀ : ℕ) (r₀ : Polynomial k), r₀ ≠ 0 ∧ r₀.eval 0 ≠ 0 ∧ r = Polynomial.X ^ k₀ * r₀ from
              this p.natDegree p hp0 rfl
            intro n; induction n with
            | zero =>
              intro r hr hdeg; refine ⟨0, r, hr, ?_, by simp⟩
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hr ⊢; simpa [Polynomial.eval_C] using hr
            | succ m ih =>
              intro r hr hdeg
              by_cases h0 : r.eval 0 = 0
              · obtain ⟨r₁, hr₁⟩ := Polynomial.dvd_iff_isRoot.mpr h0
                rw [Polynomial.C_0, sub_zero] at hr₁
                have hr₁_ne : r₁ ≠ 0 := fun hz => hr (by rw [hr₁, hz, mul_zero])
                have hr₁_deg : r₁.natDegree = m := by
                  have := congr_arg Polynomial.natDegree hr₁
                  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hr₁_ne, Polynomial.natDegree_X] at this; omega
                obtain ⟨k₀, r₀, hr₀, hr₀0, hr₀eq⟩ := ih r₁ hr₁_ne hr₁_deg
                exact ⟨k₀ + 1, r₀, hr₀, hr₀0, by rw [hr₁, hr₀eq, pow_succ', mul_assoc]⟩
              · exact ⟨0, r, hr, h0, by simp⟩
          obtain ⟨k₀, p₀, _, hp₀0, hp_eq⟩ := hp_factor
          have hq_deriv : q.derivative = Polynomial.C (q.leadingCoeff * (d : k)) * Polynomial.X ^ (d - 1) := by
            conv_lhs => rw [hq_mon]
            rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
          by_cases hk₀ : k₀ = 0
          · rw [hk₀, pow_zero, one_mul] at hp_eq
            have hA0_eq : A = Polynomial.C q.leadingCoeff * Polynomial.X ^ (d - 1) *
                (Polynomial.X * p.derivative - Polynomial.C (d : k) * p) := by
              have hqm : p₀.derivative * q = p₀.derivative * (Polynomial.C q.leadingCoeff * Polynomial.X ^ d) :=
                congr_arg _ hq_mon
              dsimp only [A]; rw [hp_eq]; rw [hqm, hq_deriv, map_mul]
              have hd1 : (Polynomial.X : Polynomial k) * Polynomial.X ^ (d - 1) = Polynomial.X ^ d := by
                rw [← pow_succ', Nat.sub_add_cancel hd_pos]
              linear_combination Polynomial.C q.leadingCoeff * p₀.derivative * (-hd1)
            have hcoeff : A.coeff (d - 1) = -(q.leadingCoeff * (d : k) * p₀.eval 0) := by
              rw [hA0_eq, mul_assoc, Polynomial.coeff_C_mul]
              conv_lhs => arg 2; arg 2; rw [← zero_add (d - 1)]
              rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero]
              simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              rw [hp_eq]; ring
            rw [hA_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => by omega)] at hcoeff
            exact mul_ne_zero (mul_ne_zero hq_lc (Nat.cast_ne_zero.mpr (by omega))) hp₀0 (neg_eq_zero.mp hcoeff.symm)
          · have hk₀_pos : 1 ≤ k₀ := by omega
            have hp_deriv : (Polynomial.X ^ k₀ * p₀).derivative =
                Polynomial.X ^ (k₀ - 1) * (Polynomial.C (k₀ : k) * p₀ + Polynomial.X * p₀.derivative) := by
              rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
              simp only [map_natCast]
              have h1 : (Polynomial.X : Polynomial k) * Polynomial.X ^ (k₀ - 1) = Polynomial.X ^ k₀ := by
                rw [← pow_succ', Nat.sub_add_cancel hk₀_pos]
              rw [← h1]; ring
            have hA_k_eq : A = Polynomial.C q.leadingCoeff * Polynomial.X ^ (k₀ + d - 1) *
                (Polynomial.X * p₀.derivative + Polynomial.C ((k₀ : k) - (d : k)) * p₀) := by
              have hqm : (Polynomial.X ^ k₀ * p₀).derivative * q =
                  (Polynomial.X ^ k₀ * p₀).derivative * (Polynomial.C q.leadingCoeff * Polynomial.X ^ d) :=
                congr_arg _ hq_mon
              dsimp only [A]; rw [hp_eq]
              rw [hqm, hp_deriv, hq_deriv]
              have hCmul : Polynomial.C (q.leadingCoeff * (d : k)) =
                  Polynomial.C q.leadingCoeff * Polynomial.C (d : k) := map_mul _ _ _
              rw [hCmul]
              have hexp : (Polynomial.X : Polynomial k) ^ (k₀ - 1) * Polynomial.X ^ d = Polynomial.X ^ (k₀ + d - 1) := by
                rw [← pow_add]; congr 1; omega
              have hexp2 : (Polynomial.X : Polynomial k) ^ k₀ * Polynomial.X ^ (d - 1) = Polynomial.X ^ (k₀ + d - 1) := by
                rw [← pow_add]; congr 1; omega
              calc (Polynomial.X ^ (k₀ - 1) * (Polynomial.C (k₀ : k) * p₀ + Polynomial.X * p₀.derivative)) *
                    (Polynomial.C q.leadingCoeff * Polynomial.X ^ d) -
                    Polynomial.X ^ k₀ * p₀ *
                    (Polynomial.C q.leadingCoeff * Polynomial.C (d : k) * Polynomial.X ^ (d - 1))
                  = Polynomial.C q.leadingCoeff * (Polynomial.X ^ (k₀ - 1) * Polynomial.X ^ d) *
                      (Polynomial.C (k₀ : k) * p₀ + Polynomial.X * p₀.derivative) -
                    Polynomial.C q.leadingCoeff * (Polynomial.X ^ k₀ * Polynomial.X ^ (d - 1)) *
                      (Polynomial.C (d : k) * p₀) := by ring
                _ = Polynomial.C q.leadingCoeff * Polynomial.X ^ (k₀ + d - 1) *
                      (Polynomial.C (k₀ : k) * p₀ + Polynomial.X * p₀.derivative) -
                    Polynomial.C q.leadingCoeff * Polynomial.X ^ (k₀ + d - 1) *
                      (Polynomial.C (d : k) * p₀) := by rw [hexp, hexp2]
                _ = Polynomial.C q.leadingCoeff * Polynomial.X ^ (k₀ + d - 1) *
                      (Polynomial.X * p₀.derivative + Polynomial.C ((k₀ : k) - (d : k)) * p₀) := by
                        rw [map_sub]; ring
            by_cases hkd : k₀ < d
            · have hcoeff : A.coeff (k₀ + d - 1) = q.leadingCoeff * ((k₀ : k) - (d : k)) * p₀.eval 0 := by
                rw [hA_k_eq, mul_assoc, Polynomial.coeff_C_mul]
                conv_lhs => arg 2; arg 2; rw [← zero_add (k₀ + d - 1)]
                rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero]
                simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
              rw [hA_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => by omega)] at hcoeff
              have hne_sub : (k₀ : k) - (d : k) ≠ 0 := fun h0 =>
                by have := Nat.cast_injective (R := k) (sub_eq_zero.mp h0); omega
              exact mul_ne_zero (mul_ne_zero hq_lc hne_sub) hp₀0 hcoeff.symm
            · have hX_dvd : Polynomial.X ^ (2 * d) ∣ A := by
                rcases eq_or_lt_of_le (show d ≤ k₀ by omega) with hkeq | hlt
                · subst hkeq
                  rw [hA_k_eq, sub_self, map_zero, zero_mul, add_zero]
                  refine ⟨Polynomial.C q.leadingCoeff * p₀.derivative, ?_⟩
                  calc Polynomial.C q.leadingCoeff * Polynomial.X ^ (d + d - 1) * (Polynomial.X * p₀.derivative)
                      = Polynomial.C q.leadingCoeff * (Polynomial.X ^ (d + d - 1) * Polynomial.X) * p₀.derivative := by ring
                    _ = Polynomial.C q.leadingCoeff * Polynomial.X ^ (2 * d) * p₀.derivative := by
                        rw [← pow_succ, show d + d - 1 + 1 = 2 * d by omega]
                    _ = Polynomial.X ^ (2 * d) * (Polynomial.C q.leadingCoeff * p₀.derivative) := by ring
                · have hle : 2 * d ≤ k₀ + d - 1 := by omega
                  rw [hA_k_eq]
                  refine ⟨Polynomial.C q.leadingCoeff * Polynomial.X ^ (k₀ + d - 1 - 2 * d) *
                    (Polynomial.X * p₀.derivative + Polynomial.C ((k₀ : k) - (d : k)) * p₀), ?_⟩
                  calc Polynomial.C q.leadingCoeff * Polynomial.X ^ (k₀ + d - 1) *
                        (Polynomial.X * p₀.derivative + Polynomial.C ((k₀ : k) - (d : k)) * p₀)
                      = Polynomial.C q.leadingCoeff * (Polynomial.X ^ (2 * d) * Polynomial.X ^ (k₀ + d - 1 - 2 * d)) *
                        (Polynomial.X * p₀.derivative + Polynomial.C ((k₀ : k) - (d : k)) * p₀) := by
                          rw [← pow_add, Nat.add_sub_of_le hle]
                    _ = Polynomial.X ^ (2 * d) * (Polynomial.C q.leadingCoeff * Polynomial.X ^ (k₀ + d - 1 - 2 * d) *
                        (Polynomial.X * p₀.derivative + Polynomial.C ((k₀ : k) - (d : k)) * p₀)) := by ring
              have hcoeff0 : A.coeff (2 * d - 1) = 0 := by
                obtain ⟨R, hR⟩ := hX_dvd
                rw [hR, Polynomial.coeff_X_pow_mul', ite_eq_right (fun h => by omega)]
              rw [hA_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcoeff0
              exact hcA hcoeff0
      · push Not at hq_no
        obtain ⟨r, hr, hqr⟩ := hq_no
        have hfin_rt : Set.Finite {t : k | q.eval (r * t⁻¹) = 0} :=
          Set.Finite.subset (q.roots.toFinset.finite_toSet.image (fun y => r * y⁻¹)) fun t ht =>
            ⟨r * t⁻¹, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ht), by
              dsimp only; rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]⟩
        obtain ⟨t, _, ht⟩ :=
          (Set.infinite_univ.sdiff (((Set.finite_singleton (0 : k)).union (finite_eval_zero hq)).union hfin_rt)).nonempty
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or] at ht
        have hmul : (r * t⁻¹) * t = r := by rw [mul_assoc, inv_mul_cancel₀ ht.1.1, mul_one]
        have hEv := congr_arg (Polynomial.eval (r * t⁻¹)) (hpoly_t t ht.1.1 ht.1.2)
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, eval_aeval_C_mul_X] at hEv
        rw [mul_comm t (r * t⁻¹), hmul, hqr, mul_zero] at hEv
        have hpr0 : p.eval r = 0 := by
          by_contra hpr
          exact mul_ne_zero (mul_ne_zero hpr ht.2) ht.1.2 hEv
        have hunit := hcop.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr hpr0) (Polynomial.dvd_iff_isRoot.mpr hqr)
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
        rw [Polynomial.natDegree_X_sub_C] at h0; omega
    apply hd0
    have hQ_ne : toFunc (univarToPlane q) ≠ 0 := fun h0 => hq ((toFunc_univarToPlane_eq_zero_iff q).mp h0)
    rw [hw_eq, pderivFunc_div 1 _ _ hQ_ne, pderivFunc_univarToPlane p, pderivFunc_univarToPlane q]
    have hnum : toFunc (univarToPlane p.derivative) * toFunc (univarToPlane q) -
        toFunc (univarToPlane p) * toFunc (univarToPlane q.derivative) = 0 := by
      rw [← toFunc_mul, ← toFunc_mul, ← toFunc_sub]
      have hcomm : univarToPlane p.derivative * univarToPlane q -
          univarToPlane p * univarToPlane q.derivative = univarToPlane A := by
        dsimp only [A]; rw [map_sub, map_mul, map_mul]
      rw [hcomm, hA0, map_zero, toFunc_zero]
    rw [hnum, zero_div]

end DML.PlaneModelsCover.FiniteGroupAction
