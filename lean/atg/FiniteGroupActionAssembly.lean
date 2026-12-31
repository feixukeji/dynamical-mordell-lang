import FiniteGroupActionDescent
import PlaneClass
import SimultaneousMarkings
noncomputable section
namespace DML.PlaneModelsCover.FiniteGroupAction
open Filter
section Group1OrbitQuotient
inductive Group1Type where | Ga1 | Gm1Diag | Gm1Hyp deriving DecidableEq
abbrev InGroup1 {k : Type*} [Field k] : Group1Type → k → Prop
  | .Ga1, _ => True | .Gm1Diag, t => t ≠ 0 | .Gm1Hyp, t => t ≠ 0
def group1Trans {k : Type*} [Field k] : Group1Type → k → PlaneRatMap k
  | .Ga1, t => (toFunc (MvPolynomial.X 0 + MvPolynomial.C t), toFunc (MvPolynomial.X 1))
  | .Gm1Diag, t => (toFunc (MvPolynomial.C t * MvPolynomial.X 0), toFunc (MvPolynomial.X 1))
  | .Gm1Hyp, t => (toFunc (MvPolynomial.C t * MvPolynomial.X 0), toFunc (MvPolynomial.C t⁻¹ * MvPolynomial.X 1))
def group1Quot {k : Type*} [Field k] : Group1Type → PlaneFunc k
  | .Ga1 => toFunc (MvPolynomial.X 1)
  | .Gm1Diag => toFunc (MvPolynomial.X 1)
  | .Gm1Hyp => toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1)
lemma group1Trans_dom {k : Type*} [Field k] (gt : Group1Type) {t : k} (ht : InGroup1 (k := k) gt t) :
    jacobian (group1Trans gt t) ≠ 0 := by
  cases gt with
  | Ga1 =>
    have h1 : group1Trans .Ga1 t = group2Trans .Ga2 ![t, 0] := Prod.ext rfl (by dsimp only [group1Trans, group2Trans]; simp)
    rw [h1]; exact isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 trivial)
  | Gm1Diag =>
    have h1 : group1Trans .Gm1Diag t = group2Trans .Gm2 ![t, 1] := Prod.ext rfl (by dsimp only [group1Trans, group2Trans]; simp)
    rw [h1]; exact isGroupTranslate_dom (group2Trans_isGroupTranslate .Gm2 ⟨ht, one_ne_zero⟩)
  | Gm1Hyp =>
    have h1 : group1Trans .Gm1Hyp t = group2Trans .Gm2 ![t, t⁻¹] := rfl
    rw [h1]; exact isGroupTranslate_dom (group2Trans_isGroupTranslate .Gm2 ⟨ht, inv_ne_zero ht⟩)
lemma group1Quot_nonconst {k : Type*} [Field k] (gt : Group1Type) (c : k) :
    group1Quot gt ≠ toFunc (MvPolynomial.C c) := by
  intro hc; cases gt with
  | Ga1 | Gm1Diag =>
    have h1 : (MvPolynomial.X (1 : Fin 2) : PlanePoly k) * 1 = MvPolynomial.C c * 1 :=
      (ofFrac_eq_iff one_ne_zero one_ne_zero).mp (by rw [ofFrac_div_one, ofFrac_div_one]; exact hc)
    have h0 := congr_arg (MvPolynomial.eval ![0, 0]) h1; have h1' := congr_arg (MvPolynomial.eval ![0, 1]) h1
    simp at h0 h1'; exact zero_ne_one (h0.trans h1'.symm)
  | Gm1Hyp =>
    have hc' : toFunc (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) : PlanePoly k) = toFunc (MvPolynomial.C c) := by rw [toFunc_mul]; exact hc
    have h1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) : PlanePoly k) * 1 = MvPolynomial.C c * 1 :=
      (ofFrac_eq_iff one_ne_zero one_ne_zero).mp (by rw [ofFrac_div_one, ofFrac_div_one]; exact hc')
    have h0 := congr_arg (MvPolynomial.eval ![0, 1]) h1; have h1' := congr_arg (MvPolynomial.eval ![1, 1]) h1
    simp at h0 h1'; exact zero_ne_one (h0.trans h1'.symm)
private lemma comm_ring_mul2 {R : Type*} [CommRing R] (a b c d : R) : a * b * (c * d) = (a * c) * (b * d) := by ring
private lemma comm_ring_gm2 {R : Type*} [CommRing R] (a b c d e f : R) :
    a * (b * c * d) * (e * f) = a * b * (c * e) * (d * f) := by ring
lemma group1Quot_inv {k : Type*} [Field k] [CharZero k] (gt : Group1Type) {t : k} (ht : InGroup1 (k := k) gt t) :
    ratPullback (group1Trans gt t) (group1Trans_dom gt ht) (group1Quot gt) = group1Quot gt := by
  cases gt with
  | Ga1 => change ratPullback (group1Trans .Ga1 t) _ (toFunc (MvPolynomial.X 1)) = toFunc (MvPolynomial.X 1); rw [ratPullback_toFunc, aevalRat_X1]; rfl
  | Gm1Diag => change ratPullback (group1Trans .Gm1Diag t) _ (toFunc (MvPolynomial.X 1)) = toFunc (MvPolynomial.X 1); rw [ratPullback_toFunc, aevalRat_X1]; rfl
  | Gm1Hyp =>
    change ratPullback (group1Trans .Gm1Hyp t) _ (toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1)) =
      toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1)
    rw [← toFunc_mul, ratPullback_toFunc, map_mul, aevalRat_X0, aevalRat_X1]; dsimp only [group1Trans]; rw [← toFunc_mul]
    exact congr_arg toFunc (by rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul])
private lemma algebraMap_toFunc_C {k : Type*} [Field k] (c : k) :
    algebraMap k (PlaneFunc k) c = toFunc (MvPolynomial.C c) := rfl
lemma birat_conj_symm {k : Type*} [Field k] [CharZero k]
    {Φ Ψ h₁ h₂ : PlaneRatMap k} (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0)
    (hinv : IsBirationalInv Φ Ψ) (hh₁ : jacobian h₁ ≠ 0) (hh₂ : jacobian h₂ ≠ 0)
    (hconj : h₂ = ratComp (ratComp Ψ h₁ hh₁) Φ hΦ) :
    h₁ = ratComp (ratComp Φ h₂ hh₂) Ψ hΨ :=
  ratComp_eq_of_birat_conj hΨ hΦ hinv.2.2.2 hinv.2.2.1 hh₂ hh₁
    (by rw [hconj, ratComp_assoc (ratComp Ψ h₁ hh₁) Φ Ψ hΦ hΨ,
          ratComp_congr_right _ (jacobian_planeId_ne_zero k) hinv.2.2.2, ratComp_planeId_left])
private lemma pderivFunc_X_ite {k : Type*} [Field k] (i j : Fin 2) :
    pderivFunc i (toFunc (MvPolynomial.X j : PlanePoly k)) = if i = j then 1 else 0 := by
  rw [pderivFunc_toFunc, MvPolynomial.pderiv_X]
  by_cases hij : i = j
  · subst hij; simp [toFunc_one]
  · simp [hij, toFunc_zero]
lemma univarToPlane_eq_aeval_X1 {k : Type*} [Field k] (p : Polynomial k) :
    toFunc (univarToPlane p) = Polynomial.aeval (toFunc (MvPolynomial.X (1 : Fin 2))) p := by
  change toFunc (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) p) = _
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.eval₂_add, Polynomial.aeval_add, toFunc_add, ha, hb]
  | monomial n c => rw [Polynomial.eval₂_monomial, Polynomial.aeval_monomial, toFunc_mul, toFunc_pow]; congr 1
private def hypPhi {k : Type*} [Field k] : PlaneRatMap k :=
  (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1))
private def hypPsi {k : Type*} [Field k] : PlaneRatMap k :=
  (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.X 1) / toFunc (MvPolynomial.X 0))
private lemma hypPhi_dom {k : Type*} [Field k] : jacobian (hypPhi (k := k)) ≠ 0 := by
  let X0 : PlaneFunc k := toFunc (MvPolynomial.X 0); let X1 : PlaneFunc k := toFunc (MvPolynomial.X 1)
  have hd0 : pderivFunc (0 : Fin 2) X0 = 1 := by rw [show X0 = toFunc (MvPolynomial.X 0) from rfl, pderivFunc_X_ite]; simp
  have hd1 : pderivFunc (0 : Fin 2) X1 = 0 := by rw [show X1 = toFunc (MvPolynomial.X 1) from rfl, pderivFunc_X_ite]; simp
  have hd2 : pderivFunc (1 : Fin 2) X0 = 0 := by rw [show X0 = toFunc (MvPolynomial.X 0) from rfl, pderivFunc_X_ite]; simp
  have hd3 : pderivFunc (1 : Fin 2) X1 = 1 := by rw [show X1 = toFunc (MvPolynomial.X 1) from rfl, pderivFunc_X_ite]; simp
  unfold jacobian hypPhi; dsimp only [ratTuple]
  change pderivFunc 0 X0 * pderivFunc 1 (X0 * X1) - pderivFunc 1 X0 * pderivFunc 0 (X0 * X1) ≠ 0
  rw [pderivFunc_mul, pderivFunc_mul, hd0, hd1, hd2, hd3]
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul, sub_zero]
  exact toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 0)
private lemma hypPsi_dom {k : Type*} [Field k] : jacobian (hypPsi (k := k)) ≠ 0 := by
  let X0 : PlaneFunc k := toFunc (MvPolynomial.X 0); let X1 : PlaneFunc k := toFunc (MvPolynomial.X 1)
  have hX0 : X0 ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 0)
  have hd0 : pderivFunc (0 : Fin 2) X0 = 1 := by rw [show X0 = toFunc (MvPolynomial.X 0) from rfl, pderivFunc_X_ite]; simp
  have hd1 : pderivFunc (0 : Fin 2) X1 = 0 := by rw [show X1 = toFunc (MvPolynomial.X 1) from rfl, pderivFunc_X_ite]; simp
  have hd2 : pderivFunc (1 : Fin 2) X0 = 0 := by rw [show X0 = toFunc (MvPolynomial.X 0) from rfl, pderivFunc_X_ite]; simp
  have hd3 : pderivFunc (1 : Fin 2) X1 = 1 := by rw [show X1 = toFunc (MvPolynomial.X 1) from rfl, pderivFunc_X_ite]; simp
  have hdiv : pderivFunc (1 : Fin 2) (X1 / X0) = X0⁻¹ := by
    rw [pderivFunc_div (1 : Fin 2) X1 X0 hX0, hd3, hd2]
    simp only [one_mul, mul_zero, sub_zero, sq]
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hX0, one_mul]
  unfold jacobian hypPsi; dsimp only [ratTuple]
  change pderivFunc 0 X0 * pderivFunc 1 (X1 / X0) - pderivFunc 1 X0 * pderivFunc 0 (X1 / X0) ≠ 0
  rw [pderivFunc_div (0 : Fin 2) X1 X0 hX0, hdiv, hd0, hd1, hd2]
  simp only [one_mul, zero_mul, sub_zero]; exact inv_ne_zero hX0
private lemma hypPhiPsi_inv {k : Type*} [Field k] [CharZero k] :
    IsBirationalInv (hypPhi (k := k)) (hypPsi (k := k)) := by
  have hX0 : toFunc (MvPolynomial.X (0 : Fin 2) : PlanePoly k) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 0)
  refine ⟨hypPhi_dom, hypPsi_dom, ?_, ?_⟩
  · apply Prod.ext <;> dsimp only [ratComp, planeId]
    · change ratPullback hypPhi hypPhi_dom (toFunc (MvPolynomial.X 0)) = _; rw [ratPullback_toFunc, aevalRat_X0]; rfl
    · dsimp only [hypPsi]; rw [map_div₀, ratPullback_toFunc, ratPullback_toFunc, aevalRat_X1, aevalRat_X0]
      exact mul_div_cancel_left₀ _ hX0
  · apply Prod.ext <;> dsimp only [ratComp, planeId]
    · change ratPullback hypPsi hypPsi_dom (toFunc (MvPolynomial.X 0)) = _; rw [ratPullback_toFunc, aevalRat_X0]; rfl
    · dsimp only [hypPhi]; rw [← toFunc_mul, ratPullback_toFunc, map_mul, aevalRat_X0, aevalRat_X1]
      change toFunc (MvPolynomial.X 0) * (toFunc (MvPolynomial.X 1) / toFunc (MvPolynomial.X 0)) = _
      rw [mul_div_left_comm, div_self hX0, mul_one]
private lemma hypPsi_conj_Gm1Hyp {k : Type*} [Field k] [CharZero k] {t : k} (_ht : t ≠ 0) :
    ratComp (group1Trans .Gm1Hyp t) hypPsi hypPsi_dom =
      ratComp hypPsi (group1Trans .Gm1Diag t) (group1Trans_dom .Gm1Diag _ht) := by
  apply Prod.ext <;> dsimp only [ratComp]
  · change ratPullback hypPsi hypPsi_dom (toFunc (MvPolynomial.C t * MvPolynomial.X 0)) =
      ratPullback (group1Trans .Gm1Diag t) _ (toFunc (MvPolynomial.X 0))
    rw [ratPullback_toFunc, ratPullback_toFunc, map_mul, aevalRat_C, algebraMap_toFunc_C, aevalRat_X0, aevalRat_X0]
    dsimp only [hypPsi, group1Trans]; rw [← toFunc_mul]
  · change ratPullback hypPsi hypPsi_dom (toFunc (MvPolynomial.C t⁻¹ * MvPolynomial.X 1)) =
      ratPullback (group1Trans .Gm1Diag t) _ (toFunc (MvPolynomial.X 1) / toFunc (MvPolynomial.X 0))
    rw [ratPullback_toFunc, show (toFunc (MvPolynomial.X 1) / toFunc (MvPolynomial.X 0) : PlaneFunc k) =
        ofFrac (MvPolynomial.X (1 : Fin 2) : PlanePoly k) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) from rfl,
      ratPullback_ofFrac (k := k) _ _ (MvPolynomial.X (1 : Fin 2) : PlanePoly k) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) (MvPolynomial.X_ne_zero 0),
      map_mul, aevalRat_C, algebraMap_toFunc_C, aevalRat_X1, aevalRat_X1]
    dsimp only [hypPsi, group1Trans]
    rw [aevalRat_X0]; dsimp only
    rw [div_eq_mul_inv, div_eq_mul_inv, toFunc_mul (MvPolynomial.C t) (MvPolynomial.X 0),
      mul_inv, toFunc_C, toFunc_C, map_inv₀, algebraMap_toFunc_C]; ring
private lemma toFunc_prod {k : Type*} [Field k] {ι : Type*} (t : Finset ι) (g : ι → PlanePoly k) :
    toFunc (∏ i ∈ t, g i) = ∏ i ∈ t, toFunc (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [toFunc_one]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFunc_mul, ih]
private lemma toFunc_aeval {k : Type*} [Field k] (s : Fin 2 → PlanePoly k) (P : PlanePoly k) :
    toFunc (MvPolynomial.aeval s P) = MvPolynomial.aeval (fun i => toFunc (s i)) P := by
  induction P using MvPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, toFunc_add, ha, hb]
  | monomial m c =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod,
      toFunc_mul, toFunc_prod]
    simp only [MvPolynomial.algebraMap_eq, toFunc_C, toFunc_pow]
private lemma aevalRat_eq_of_coords {k : Type*} [Field k] (f g : PlaneRatMap k) (P : PlanePoly k)
    (h0 : f.1 = g.1) (h1 : f.2 = g.2) : aevalRat f P = aevalRat g P := by
  have heq : f = g := Prod.ext h0 h1; subst heq; rfl
private lemma group1Trans_inv_field_diag {k : Type*} [Field k] [CharZero k]
    (w : PlaneFunc k) (S : Set k) (hS : S.Infinite) (hS0 : ∀ t ∈ S, t ≠ 0)
    (hinv : ∀ t : k, ∀ ht : t ∈ S,
      ratPullback (group1Trans .Gm1Diag t) (group1Trans_dom .Gm1Diag (hS0 t ht)) w = w) :
    ∃ P Q : Polynomial k, Q ≠ 0 ∧
      w = Polynomial.aeval (group1Quot .Gm1Diag) P / Polynomial.aeval (group1Quot .Gm1Diag) Q := by
  obtain ⟨P, Q, hQ, hw_eq, _⟩ := exists_relPrime_frac w
  have hd0 : pderivFunc 0 w = 0 := by
    refine planeFunc_pderiv0_zero_of_mul_inv hQ w hw_eq S hS hS0 fun t ht => ?_
    have h1 := hinv t ht
    rw [hw_eq, map_div₀, ratPullback_toFunc, ratPullback_toFunc] at h1
    have h0 : (fun i : Fin 2 => toFunc (if i = 0 then MvPolynomial.C t * MvPolynomial.X (0 : Fin 2) else MvPolynomial.X i)) =
        ratTuple (group1Trans .Gm1Diag t) := funext fun i => by fin_cases i <;> rfl
    rw [toFunc_aeval, toFunc_aeval, h0]; exact h1
  obtain ⟨p, q, hq, _, hw_u⟩ := planeFunc_pderiv0_zero_iff_univar w hd0
  exact ⟨p, q, hq, by rw [hw_u, univarToPlane_eq_aeval_X1, univarToPlane_eq_aeval_X1]; rfl⟩
theorem group1Trans_inv_field {k : Type*} [Field k] [CharZero k] (gt : Group1Type)
    (w : PlaneFunc k) (S : Set k) (hS : S.Infinite)
    (hS_in : ∀ t ∈ S, InGroup1 (k := k) gt t)
    (hinv : ∀ t : k, ∀ ht : t ∈ S,
      ratPullback (group1Trans gt t) (group1Trans_dom gt (hS_in t ht)) w = w) :
    ∃ P Q : Polynomial k, Q ≠ 0 ∧
      w = Polynomial.aeval (group1Quot gt) P / Polynomial.aeval (group1Quot gt) Q := by
  cases gt with
  | Gm1Diag => exact group1Trans_inv_field_diag w S hS hS_in hinv
  | Ga1 =>
    obtain ⟨P, Q, hQ, hw_eq, _⟩ := exists_relPrime_frac w
    have hd0 : pderivFunc 0 w = 0 := by
      refine planeFunc_pderiv0_zero_of_add_inv hQ w hw_eq S hS fun t ht => ?_
      have h1 := hinv t ht; rw [hw_eq, map_div₀, ratPullback_toFunc, ratPullback_toFunc] at h1
      have h0 : (fun i : Fin 2 => toFunc (if i = 0 then MvPolynomial.X (0 : Fin 2) + MvPolynomial.C t else MvPolynomial.X i)) =
          ratTuple (group1Trans .Ga1 t) := funext fun i => by fin_cases i <;> rfl
      rw [toFunc_aeval, toFunc_aeval, h0]; exact h1
    obtain ⟨p, q, hq, _, hw_u⟩ := planeFunc_pderiv0_zero_iff_univar w hd0
    exact ⟨p, q, hq, by rw [hw_u, univarToPlane_eq_aeval_X1, univarToPlane_eq_aeval_X1]; rfl⟩
  | Gm1Hyp =>
    let w' : PlaneFunc k := ratPullback hypPsi hypPsi_dom w
    have hinv' : ∀ t : k, ∀ ht : t ∈ S,
        ratPullback (group1Trans .Gm1Diag t) (group1Trans_dom .Gm1Diag (hS_in t ht)) w' = w' := by
      intro t ht; dsimp only [w']
      have hpull : ∀ {g₁ g₂ : PlaneRatMap k} (hg₁ : jacobian g₁ ≠ 0) (hg₂ : jacobian g₂ ≠ 0),
          g₁ = g₂ → ratPullback g₁ hg₁ w = ratPullback g₂ hg₂ w := by rintro g₁ _ hg₁ hg₂ rfl; rfl
      rw [ratPullback_ratComp hypPsi_dom (group1Trans_dom .Gm1Diag (hS_in t ht)),
        hpull _ (jacobian_ratComp_ne_zero hypPsi_dom (group1Trans_dom .Gm1Hyp (hS_in t ht)))
          (hypPsi_conj_Gm1Hyp (hS_in t ht)).symm,
        ← ratPullback_ratComp (group1Trans_dom .Gm1Hyp (hS_in t ht)) hypPsi_dom, hinv t ht]
    obtain ⟨p, q, hq, hw'_eq⟩ := group1Trans_inv_field_diag w' S hS hS_in hinv'
    refine ⟨p, q, hq, ?_⟩
    have h1 := congr_arg (ratPullback hypPhi hypPhi_dom) hw'_eq
    have hlhs : ratPullback hypPhi hypPhi_dom w' = w := by
      dsimp only [w']; rw [ratPullback_ratComp hypPsi_dom hypPhi_dom]
      have hrc : ratPullback (ratComp hypPsi hypPhi hypPhi_dom) (jacobian_ratComp_ne_zero hypPhi_dom hypPsi_dom) w =
          ratPullback (planeId k) (jacobian_planeId_ne_zero k) w := by
        obtain ⟨P, Q, hQ, rfl, _⟩ := exists_relPrime_frac w
        rw [show (toFunc P / toFunc Q : PlaneFunc k) = ofFrac P Q from rfl,
          ratPullback_ofFrac _ _ P Q hQ, ratPullback_ofFrac _ _ P Q hQ,
          aevalRat_eq_of_coords _ _ P (congr_arg Prod.fst hypPhiPsi_inv.2.2.1) (congr_arg Prod.snd hypPhiPsi_inv.2.2.1),
          aevalRat_eq_of_coords _ _ Q (congr_arg Prod.fst hypPhiPsi_inv.2.2.1) (congr_arg Prod.snd hypPhiPsi_inv.2.2.1)]
      rw [hrc]; obtain ⟨P, Q, hQ, rfl, _⟩ := exists_relPrime_frac w
      have hid : ∀ U : PlanePoly k,
          aevalRat (toFunc (k := k) (MvPolynomial.X (0 : Fin 2) : PlanePoly k), toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly k)) U = toFunc (k := k) U := by
        intro U; change MvPolynomial.aeval (ratTuple (toFunc (k := k) (MvPolynomial.X (0 : Fin 2) : PlanePoly k), toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly k))) U = _
        have h0 : ratTuple (toFunc (k := k) (MvPolynomial.X (0 : Fin 2) : PlanePoly k), toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly k)) =
            fun i : Fin 2 => toFunc (k := k) (MvPolynomial.X i) := funext fun i => by fin_cases i <;> rfl
        rw [h0, ← toFunc_aeval (k := k) (fun i : Fin 2 => MvPolynomial.X i) U, MvPolynomial.aeval_X_left]; rfl
      rw [show (toFunc P / toFunc Q : PlaneFunc k) = ofFrac P Q from rfl, ratPullback_ofFrac _ _ P Q hQ,
        aevalRat_eq_of_coords (planeId k) (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.X 1)) P rfl rfl,
        aevalRat_eq_of_coords (planeId k) (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.X 1)) Q rfl rfl, hid P, hid Q]; rfl
    rw [hlhs, map_div₀, ratPullback_poly_aeval, ratPullback_poly_aeval] at h1
    have hqphi : ratPullback (hypPhi (k := k)) (hypPhi_dom (k := k)) (group1Quot (k := k) .Gm1Diag) =
        group1Quot (k := k) .Gm1Hyp := by
      change ratPullback (hypPhi (k := k)) (hypPhi_dom (k := k)) (toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly k)) =
        toFunc (MvPolynomial.X 0) * toFunc (MvPolynomial.X 1)
      rw [ratPullback_toFunc, aevalRat_X1]; rfl
    rw [hqphi] at h1; exact h1
theorem isCurveProjection_of_group1Orbit {k : Type*} [Field k] [CharZero k]
    {f Φ Ψ : PlaneRatMap k} (hf : jacobian f ≠ 0) (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0)
    (hinv : IsBirationalInv Φ Ψ) (hf_reg : jacobian (ratComp (ratComp Ψ f hf) Φ hΦ) ≠ 0)
    (gt : Group1Type) (S : Set k) (hS : S.Infinite)
    (hS_in : ∀ t ∈ S, InGroup1 (k := k) gt t) (χ : k → k) (hχ_in : ∀ t ∈ S, InGroup1 (k := k) gt (χ t))
    (hequiv : ∀ t : k, ∀ ht : t ∈ S,
      ratComp (ratComp (ratComp Ψ f hf) Φ hΦ) (group1Trans gt t) (group1Trans_dom gt (hS_in t ht)) =
        ratComp (group1Trans gt (χ t)) (ratComp (ratComp Ψ f hf) Φ hΦ) hf_reg) :
    IsCurveProjection f hf := by
  let f_reg : PlaneRatMap k := ratComp (ratComp Ψ f hf) Φ hΦ
  have hpull : ∀ {g₁ g₂ : PlaneRatMap k} (hg₁ : jacobian g₁ ≠ 0) (hg₂ : jacobian g₂ ≠ 0),
      g₁ = g₂ → ratPullback g₁ hg₁ (group1Quot gt) = ratPullback g₂ hg₂ (group1Quot gt) := by rintro g₁ _ hg₁ hg₂ rfl; rfl
  have hw_inv : ∀ t : k, ∀ ht : t ∈ S,
      ratPullback (group1Trans gt t) (group1Trans_dom gt (hS_in t ht))
        (ratPullback f_reg hf_reg (group1Quot gt)) = ratPullback f_reg hf_reg (group1Quot gt) := fun t ht => by
    rw [ratPullback_ratComp hf_reg (group1Trans_dom gt (hS_in t ht)),
      hpull _ (jacobian_ratComp_ne_zero hf_reg (group1Trans_dom gt (hχ_in t ht))) (hequiv t ht),
      ← ratPullback_ratComp (group1Trans_dom gt (hχ_in t ht)) hf_reg, group1Quot_inv gt (hχ_in t ht)]
  obtain ⟨P_g, Q_g, hQg, hcp_eq⟩ := group1Trans_inv_field gt _ S hS hS_in hw_inv
  have hcp_reg : IsCurveProjection f_reg hf_reg := ⟨group1Quot gt, P_g, Q_g, group1Quot_nonconst gt, hQg, hcp_eq⟩
  exact isCurveProjection_of_birat_conj hΨ hΦ ⟨hΨ, hΦ, hinv.2.2.2, hinv.2.2.1⟩ hf_reg (birat_conj_symm hΦ hΨ hinv hf hf_reg rfl) hcp_reg
theorem isCurveProjection_of_invariant {k : Type*} [Field k] [CharZero k]
    {f Φ Ψ : PlaneRatMap k} (hf : jacobian f ≠ 0) (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0)
    (hinv : IsBirationalInv Φ Ψ) (hf_reg : jacobian (ratComp (ratComp Ψ f hf) Φ hΦ) ≠ 0)
    (gt : Group1Type) (coord : Fin 2) (H : Set (Fin 2 → k))
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (hH_in : ∀ t ∈ H, InGroup1 (k := k) gt (t coord)) (χ : k → k) (hχ_in : ∀ t ∈ H, InGroup1 (k := k) gt (χ (t coord)))
    (hequiv : ∀ t : Fin 2 → k, ∀ ht : t ∈ H,
      ratComp (ratComp (ratComp Ψ f hf) Φ hΦ) (group1Trans gt (t coord)) (group1Trans_dom gt (hH_in t ht)) =
        ratComp (group1Trans gt (χ (t coord))) (ratComp (ratComp Ψ f hf) Φ hΦ) hf_reg) :
    IsCurveProjection f hf := by
  let S : Set k := {c : k | ∃ t ∈ H, t coord = c}
  have hpair : ∀ t : Fin 2 → k, ![t 0, t 1] = t := fun t => funext fun i => by fin_cases i <;> rfl
  have hS : S.Infinite := by
    fin_cases coord
    · have hSeq : S = {t : k | ∃ s : k, ![t, s] ∈ H} := by
        ext c; exact ⟨fun ⟨t, ht, h⟩ => ⟨t 1, h ▸ (hpair t).symm ▸ ht⟩, fun ⟨s, hs⟩ => ⟨![c, s], hs, rfl⟩⟩
      rw [hSeq]; exact infinite_proj0_of_zariski_dense hH
    · have hSeq : S = {s : k | ∃ t : k, ![t, s] ∈ H} := by
        ext c; exact ⟨fun ⟨t, ht, h⟩ => ⟨t 0, h ▸ (hpair t).symm ▸ ht⟩, fun ⟨t, ht⟩ => ⟨![t, c], ht, rfl⟩⟩
      rw [hSeq]; exact infinite_proj1_of_zariski_dense hH
  exact isCurveProjection_of_group1Orbit hf hΦ hΨ hinv hf_reg gt S hS
    (fun c ⟨t, ht, hct⟩ => hct ▸ hH_in t ht) χ (fun c ⟨t, ht, hct⟩ => hct ▸ hχ_in t ht)
    (fun c hc => by obtain ⟨t, ht, rfl⟩ := hc; exact hequiv t ht)
end Group1OrbitQuotient
section ExactGroupTranslateDescent
lemma intPowFunc_X_mul_pow {k : Type*} [Field k] (i : Fin 2) (e : ℤ) (B : ℕ) (_hB : e.natAbs ≤ B) :
    intPowFunc (MvPolynomial.X i : PlanePoly k) e * toFunc ((MvPolynomial.X i : PlanePoly k) ^ B) =
      toFunc ((MvPolynomial.X i : PlanePoly k) ^ (B + e).toNat) := by
  have h2 : toFunc ((MvPolynomial.X i : PlanePoly k) ^ (B + e).toNat) =
      intPowFunc (MvPolynomial.X i : PlanePoly k) ((B : ℤ) + e) := by rw [← intPowFunc_ofNat]; congr 1; omega
  rw [h2, intPowFunc_add (MvPolynomial.X_ne_zero i), intPowFunc_ofNat, mul_comm]
lemma totalDegree_C_mul_X_pow_le {k : Type*} [CommRing k] [Nontrivial k] (c : k) (a b M : ℕ)
    (ha : a ≤ M) (hb : b ≤ M) :
    (MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) : PlanePoly k) ^ a *
      (MvPolynomial.X (1 : Fin 2) : PlanePoly k) ^ b).totalDegree ≤ 2 * M := by
  have h1 : (MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) : PlanePoly k) ^ a).totalDegree ≤ a :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]))
  have h2 : ((MvPolynomial.X (1 : Fin 2) : PlanePoly k) ^ b).totalDegree ≤ b :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2); omega
private lemma ga2_comp_aux {k : Type*} [Field k] [CharZero k] (a b c d d₀ d₁ : k)
    (hdet : a * d - b * c ≠ 0) :
    ratComp (toFunc (MvPolynomial.X 0 + MvPolynomial.C d₀), toFunc (MvPolynomial.X 1 + MvPolynomial.C d₁))
      (Group2Endo.ga2 a b c d hdet).toRatMap (Group2Endo.ga2 a b c d hdet).jacobian_ne_zero =
    (ofFrac (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C d₀) 1,
     ofFrac (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1 + MvPolynomial.C d₁) 1) := by
  have hcoord : ∀ (i : Fin 2) (di c₀ c₁ : k),
      (i = 0 → (Group2Endo.ga2 a b c d hdet).toRatMap.1 = toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1)) →
      (i = 1 → (Group2Endo.ga2 a b c d hdet).toRatMap.2 = toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1)) →
      aevalRat (Group2Endo.ga2 a b c d hdet).toRatMap (MvPolynomial.X i + MvPolynomial.C di) =
        toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C di) := by
    intro i di c₀ c₁ h0 h1
    rw [map_add, aevalRat_C, algebraMap_toFunc_C]
    have hX : aevalRat (Group2Endo.ga2 a b c d hdet).toRatMap (MvPolynomial.X i) =
        toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1) := by
      fin_cases i
      · change aevalRat _ (MvPolynomial.X 0) = _; rw [aevalRat_X0]; exact h0 rfl
      · change aevalRat _ (MvPolynomial.X 1) = _; rw [aevalRat_X1]; exact h1 rfl
    rw [hX, ← toFunc_add]
  apply Prod.ext <;> dsimp only [ratComp]
  · rw [ratPullback_toFunc, ofFrac_div_one]; exact hcoord 0 d₀ a b (fun _ => rfl) (fun h => absurd h (by decide))
  · rw [ratPullback_toFunc, ofFrac_div_one]; exact hcoord 1 d₁ c d (fun h => absurd h (by decide)) (fun _ => rfl)
private lemma gagm_comp_aux {k : Type*} [Field k] [CharZero k] (a c₁ : k) (m : ℤ)
    (ha : a ≠ 0) (hc₁ : c₁ ≠ 0) (hm : m ≠ 0) (d₀ d₁ : k) :
    let M : ℕ := m.natAbs
    ratComp (toFunc (MvPolynomial.X 0 + MvPolynomial.C d₀), toFunc (MvPolynomial.C d₁ * MvPolynomial.X 1))
      (Group2Endo.gagm a c₁ m ha hc₁ hm).toRatMap (Group2Endo.gagm a c₁ m ha hc₁ hm).jacobian_ne_zero =
    (ofFrac (MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1 ^ M + MvPolynomial.C d₀ * MvPolynomial.X 1 ^ M)
       (MvPolynomial.X 1 ^ M),
     ofFrac (if 0 ≤ m then MvPolynomial.C (c₁ * d₁) * MvPolynomial.X 1 ^ (M + M) else MvPolynomial.C (c₁ * d₁))
       (MvPolynomial.X 1 ^ M)) := by
  intro M
  have hX1F : toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly k) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 1)
  have hX1MF : toFunc ((MvPolynomial.X (1 : Fin 2) : PlanePoly k) ^ M) ≠ 0 := by rw [toFunc_pow]; exact pow_ne_zero M hX1F
  apply Prod.ext <;> dsimp only [ratComp]
  · rw [ratPullback_toFunc, map_add, aevalRat_X0, aevalRat_C, algebraMap_toFunc_C]
    dsimp only [Group2Endo.toRatMap]; unfold ofFrac
    rw [toFunc_add, toFunc_mul (MvPolynomial.C a) (MvPolynomial.X 0),
      toFunc_mul _ (MvPolynomial.X 1 ^ M), toFunc_mul (MvPolynomial.C a) (MvPolynomial.X 0),
      toFunc_mul (MvPolynomial.C d₀) (MvPolynomial.X 1 ^ M), add_div,
      mul_div_assoc, mul_div_assoc, div_self hX1MF, mul_one, mul_one]
  · rw [ratPullback_toFunc, map_mul, aevalRat_C, algebraMap_toFunc_C, aevalRat_X1, map_mul]
    dsimp only [Group2Endo.toRatMap]; split_ifs with hm0
    · have hm_eq : m = (M : ℤ) := by dsimp only [M]; exact (Int.natAbs_of_nonneg hm0).symm
      unfold ofFrac
      rw [hm_eq, intPowFunc_ofNat, toFunc_mul, toFunc_mul, toFunc_C, toFunc_pow, toFunc_pow, pow_add]
      field_simp [hX1F, hX1MF]
    · have hm_eq : m = -(M : ℤ) := by omega
      unfold ofFrac
      rw [hm_eq, intPowFunc_neg, intPowFunc_ofNat, toFunc_mul, toFunc_C, toFunc_pow]; field_simp [hX1F, hX1MF]
private lemma gm2_comp_aux {k : Type*} [Field k] [CharZero k] (c₀ c₁ : k) (m n p q : ℤ)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet : m * q - n * p ≠ 0) (d₀ d₁ : k) (B : ℕ)
    (hBm : m.natAbs ≤ B) (hBn : n.natAbs ≤ B) (hBp : p.natAbs ≤ B) (hBq : q.natAbs ≤ B) :
    ratComp (toFunc (MvPolynomial.C d₀ * MvPolynomial.X 0), toFunc (MvPolynomial.C d₁ * MvPolynomial.X 1))
      (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).toRatMap (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).jacobian_ne_zero =
    (ofFrac (MvPolynomial.C (c₀ * d₀) * MvPolynomial.X 0 ^ (B + m).toNat * MvPolynomial.X 1 ^ (B + n).toNat)
       (MvPolynomial.X 0 ^ B * MvPolynomial.X 1 ^ B),
     ofFrac (MvPolynomial.C (c₁ * d₁) * MvPolynomial.X 0 ^ (B + p).toNat * MvPolynomial.X 1 ^ (B + q).toNat)
       (MvPolynomial.X 0 ^ B * MvPolynomial.X 1 ^ B)) := by
  have hQB : toFunc ((MvPolynomial.X (0 : Fin 2) : PlanePoly k) ^ B * MvPolynomial.X 1 ^ B) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero B (MvPolynomial.X_ne_zero 0)) (pow_ne_zero B (MvPolynomial.X_ne_zero 1)))
  have hcoord : ∀ (c_i d_i : k) (e₀ e₁ : ℤ), e₀.natAbs ≤ B → e₁.natAbs ≤ B →
      toFunc (MvPolynomial.C d_i) *
        (toFunc (MvPolynomial.C c_i) * intPowFunc (MvPolynomial.X 0 : PlanePoly k) e₀ *
          intPowFunc (MvPolynomial.X 1 : PlanePoly k) e₁) =
      toFunc (MvPolynomial.C (c_i * d_i) * MvPolynomial.X 0 ^ (B + e₀).toNat *
          MvPolynomial.X 1 ^ (B + e₁).toNat) /
        toFunc (MvPolynomial.X 0 ^ B * MvPolynomial.X 1 ^ B) := by
    intro c_i d_i e₀ e₁ he₀ he₁
    rw [eq_div_iff hQB]
    simp only [toFunc_mul, ← intPowFunc_X_mul_pow 0 e₀ B he₀, ← intPowFunc_X_mul_pow 1 e₁ B he₁]
    rw [toFunc_C (c := c_i * d_i), toFunc_C (c := d_i), toFunc_C (c := c_i),
      map_mul (algebraMap k (PlaneFunc k)) c_i d_i]
    ring
  apply Prod.ext <;> dsimp only [ratComp]
  · have h0 : aevalRat (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).toRatMap (MvPolynomial.C d₀ * MvPolynomial.X 0) =
        toFunc (MvPolynomial.C d₀ : PlanePoly k) * (toFunc (MvPolynomial.C c₀ : PlanePoly k) * intPowFunc (MvPolynomial.X 0 : PlanePoly k) m * intPowFunc (MvPolynomial.X 1 : PlanePoly k) n) := by
      rw [map_mul, aevalRat_C, algebraMap_toFunc_C, aevalRat_X0]; rfl
    rw [ratPullback_toFunc, h0]; exact hcoord c₀ d₀ m n hBm hBn
  · have h1 : aevalRat (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).toRatMap (MvPolynomial.C d₁ * MvPolynomial.X 1) =
        toFunc (MvPolynomial.C d₁ : PlanePoly k) * (toFunc (MvPolynomial.C c₁ : PlanePoly k) * intPowFunc (MvPolynomial.X 0 : PlanePoly k) p * intPowFunc (MvPolynomial.X 1 : PlanePoly k) q) := by
      rw [map_mul, aevalRat_C, algebraMap_toFunc_C, aevalRat_X1]; rfl
    rw [ratPullback_toFunc, h1]; exact hcoord c₁ d₁ p q hBp hBq
private lemma descent_ga2 (𝒰 : Ultrafilter ℕ) {D : ℕ}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n)) (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    {a b c d : UltraField 𝒰} (hdet : a * d - b * c ≠ 0) {τ Φ Ψ : PlaneRatMap (UltraField 𝒰)}
    (hτ : IsGroupTranslate .Ga2 τ) (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0)
    (hΦΨ : IsBirationalInv Φ Ψ)
    (hconj : ratComp Φ (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) =
      ratComp (ratComp τ (Group2Endo.ga2 a b c d hdet).toRatMap (Group2Endo.ga2 a b c d hdet).jacobian_ne_zero) Φ hΦ) :
    ∃ n : ℕ, IsGroupTranslateEndo (f n) := by
  have hrep : ∀ z : UltraField 𝒰, ∃ s : ℕ → ℂ, UltraField.mk 𝒰 s = z := fun z => Quotient.exists_rep z
  obtain ⟨d₀, d₁, hτ_eq⟩ := hτ
  obtain ⟨as, has⟩ := hrep a; obtain ⟨bs, hbs⟩ := hrep b
  obtain ⟨cs, hcs⟩ := hrep c; obtain ⟨ds, hds⟩ := hrep d
  obtain ⟨d0s, hd0s⟩ := hrep d₀; obtain ⟨d1s, hd1s⟩ := hrep d₁
  let P_TE0 : PlanePoly (UltraField 𝒰) := MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C d₀
  let Q_TE : PlanePoly (UltraField 𝒰) := 1
  let P_TE1 : PlanePoly (UltraField 𝒰) := MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1 + MvPolynomial.C d₁
  have hTE_eq : ratComp τ (Group2Endo.ga2 a b c d hdet).toRatMap
      (Group2Endo.ga2 a b c d hdet).jacobian_ne_zero = (ofFrac P_TE0 Q_TE, ofFrac P_TE1 Q_TE) := by
    rw [hτ_eq]; exact ga2_comp_aux a b c d d₀ d₁ hdet
  let mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ := fun n =>
    (MvPolynomial.C (as n) * MvPolynomial.X 0 + MvPolynomial.C (bs n) * MvPolynomial.X 1 + MvPolynomial.C (d0s n), 1,
     MvPolynomial.C (cs n) * MvPolynomial.X 0 + MvPolynomial.C (ds n) * MvPolynomial.X 1 + MvPolynomial.C (d1s n))
  have hlin_lift : ∀ {u v w : ℕ → ℂ} {U V W : UltraField 𝒰},
      UltraField.mk 𝒰 u = U → UltraField.mk 𝒰 v = V → UltraField.mk 𝒰 w = W →
      liftPolySeq 𝒰 1 (fun n => MvPolynomial.C (u n) * MvPolynomial.X 0 + MvPolynomial.C (v n) * MvPolynomial.X 1 + MvPolynomial.C (w n)) =
        MvPolynomial.C U * MvPolynomial.X 0 + MvPolynomial.C V * MvPolynomial.X 1 + MvPolynomial.C W := fun {u v w U V W} hu hv hw => by
    have hX0 : ∀ (_ : ℕ), (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ).totalDegree ≤ 1 := fun _ => by rw [MvPolynomial.totalDegree_X]
    have hX1 : ∀ (_ : ℕ), (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ).totalDegree ≤ 1 := fun _ => by rw [MvPolynomial.totalDegree_X]
    have h1 : ∀ n : ℕ, (MvPolynomial.C (u n) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ).totalDegree ≤ 1 := fun _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
    have h2 : ∀ n : ℕ, (MvPolynomial.C (v n) * MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ).totalDegree ≤ 1 := fun _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
    have h3 : ∀ n : ℕ, (MvPolynomial.C (w n) : PlanePoly ℂ).totalDegree ≤ 1 := fun _ => by rw [MvPolynomial.totalDegree_C]; omega
    have h12 : ∀ n, (MvPolynomial.C (u n) * MvPolynomial.X 0 + MvPolynomial.C (v n) * MvPolynomial.X 1 : PlanePoly ℂ).totalDegree ≤ 1 := fun n =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (h1 n) (h2 n))
    rw [liftPolySeq_add 𝒰 1 _ _ h12 h3, liftPolySeq_add 𝒰 1 _ _ h1 h2,
      liftPolySeq_C_mul 𝒰 1 u (fun _ => MvPolynomial.X (0 : Fin 2)) hX0,
      liftPolySeq_C_mul 𝒰 1 v (fun _ => MvPolynomial.X (1 : Fin 2)) hX1,
      liftPolySeq_ofConst 𝒰 1 (MvPolynomial.X 0) (by rw [MvPolynomial.totalDegree_X]),
      liftPolySeq_ofConst 𝒰 1 (MvPolynomial.X 1) (by rw [MvPolynomial.totalDegree_X]),
      MvPolynomial.map_X, MvPolynomial.map_X, liftPolySeq_C, hu, hv, hw]
  have hQ1_lift : liftPolySeq 𝒰 1 (fun _ => (1 : PlanePoly ℂ)) = Q_TE := by
    have h1 : (fun _ : ℕ => (1 : PlanePoly ℂ)) = (fun _ : ℕ => MvPolynomial.C (1 : ℂ)) := by funext _; rw [map_one]
    rw [h1, liftPolySeq_C]; dsimp only [Q_TE]; exact map_one MvPolynomial.C
  have hS_det : {n : ℕ | as n * ds n - bs n * cs n ≠ 0} ∈ 𝒰 :=
    UltraField.mk_ne_zero_iff.mp (by
      change UltraField.mk 𝒰 as * UltraField.mk 𝒰 ds - UltraField.mk 𝒰 bs * UltraField.mk 𝒰 cs ≠ 0
      rw [has, hds, hbs, hcs]; exact hdet)
  refine isGroupTranslateEndo_descent_core (hΨ := hΨ) 𝒰 f hf_deg hf_dom hΦΨ hconj 1 P_TE0 Q_TE P_TE1 one_ne_zero hTE_eq
    _ hS_det mkTE
    (fun _ => ⟨by dsimp only [mkTE]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]))
          ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]))))
        (by rw [MvPolynomial.totalDegree_C]; omega)),
               by dsimp only [mkTE]; rw [MvPolynomial.totalDegree_one]; omega,
               by dsimp only [mkTE]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]))
          ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]))))
        (by rw [MvPolynomial.totalDegree_C]; omega))⟩)
    ⟨hlin_lift (u := as) (v := bs) (w := d0s) has hbs hd0s, hQ1_lift,
     hlin_lift (u := cs) (v := ds) (w := d1s) hcs hds hd1s⟩ ?_
  intro n hdn
  exact ⟨.ga2 (as n) (bs n) (cs n) (ds n) hdn,
    (toFunc (MvPolynomial.X 0 + MvPolynomial.C (d0s n)), toFunc (MvPolynomial.X 1 + MvPolynomial.C (d1s n))),
    rfl, ⟨d0s n, d1s n, rfl⟩, ga2_comp_aux (as n) (bs n) (cs n) (ds n) (d0s n) (d1s n) hdn⟩
private lemma descent_gagm (𝒰 : Ultrafilter ℕ) {D : ℕ}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n)) (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    {a c₁ : UltraField 𝒰} {m : ℤ} (ha : a ≠ 0) (hc₁ : c₁ ≠ 0) (hm : m ≠ 0) {τ Φ Ψ : PlaneRatMap (UltraField 𝒰)}
    (hτ : IsGroupTranslate .GaGm τ) (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0)
    (hΦΨ : IsBirationalInv Φ Ψ)
    (hconj : ratComp Φ (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) =
      ratComp (ratComp τ (Group2Endo.gagm a c₁ m ha hc₁ hm).toRatMap (Group2Endo.gagm a c₁ m ha hc₁ hm).jacobian_ne_zero) Φ hΦ) :
    ∃ n : ℕ, IsGroupTranslateEndo (f n) := by
  have hrep : ∀ z : UltraField 𝒰, ∃ s : ℕ → ℂ, UltraField.mk 𝒰 s = z := fun z => Quotient.exists_rep z
  obtain ⟨d₀, d₁, hd₁, hτ_eq⟩ := hτ
  obtain ⟨as, has⟩ := hrep a; obtain ⟨c1s, hc1s⟩ := hrep c₁
  obtain ⟨d0s, hd0s⟩ := hrep d₀; obtain ⟨d1s, hd1s⟩ := hrep d₁
  let M : ℕ := m.natAbs; let D_E : ℕ := 2 * M + 1
  let P_TE0 : PlanePoly (UltraField 𝒰) := MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1 ^ M + MvPolynomial.C d₀ * MvPolynomial.X 1 ^ M
  let Q_TE : PlanePoly (UltraField 𝒰) := MvPolynomial.X 1 ^ M
  let P_TE1 : PlanePoly (UltraField 𝒰) :=
    if 0 ≤ m then MvPolynomial.C (c₁ * d₁) * MvPolynomial.X 1 ^ (M + M) else MvPolynomial.C (c₁ * d₁)
  have hQ_ne : Q_TE ≠ 0 := pow_ne_zero M (MvPolynomial.X_ne_zero 1)
  have hX1_pow : ∀ K, K ≤ D_E → liftPolySeq 𝒰 D_E (fun _ => (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) ^ K) = MvPolynomial.X 1 ^ K := by
    intro K hK
    have h := liftPolySeq_pow 𝒰 1 (fun _ => (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ)) (fun _ => by simp) K
    rw [mul_one, liftPolySeq_X 𝒰 1 le_rfl 1] at h
    rw [← h]; exact liftPolySeq_eq_of_le 𝒰 hK (fun _ => (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) ^ K)
      (fun _ => (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]))
  have hTE_eq : ratComp τ (Group2Endo.gagm a c₁ m ha hc₁ hm).toRatMap
      (Group2Endo.gagm a c₁ m ha hc₁ hm).jacobian_ne_zero = (ofFrac P_TE0 Q_TE, ofFrac P_TE1 Q_TE) := by
    rw [hτ_eq]; exact gagm_comp_aux a c₁ m ha hc₁ hm d₀ d₁
  let mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ := fun n =>
    ((MvPolynomial.C (as n) * MvPolynomial.X 0 + MvPolynomial.C (d0s n)) * MvPolynomial.X 1 ^ M, MvPolynomial.X 1 ^ M,
     if 0 ≤ m then MvPolynomial.C (c1s n * d1s n) * MvPolynomial.X 1 ^ (M + M) else MvPolynomial.C (c1s n * d1s n))
  have hS_param : {n : ℕ | as n ≠ 0 ∧ c1s n ≠ 0 ∧ d1s n ≠ 0} ∈ 𝒰 :=
    𝒰.inter_mem (𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp (by rw [has]; exact ha)) fun _ h => h)
      (𝒰.inter_mem (𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp (by rw [hc1s]; exact hc₁)) fun _ h => h)
        (UltraField.mk_ne_zero_iff.mp (by rw [hd1s]; exact hd₁)))
  refine isGroupTranslateEndo_descent_core (hΨ := hΨ) 𝒰 f hf_deg hf_dom hΦΨ hconj D_E P_TE0 Q_TE P_TE1 hQ_ne hTE_eq _ hS_param mkTE ?_ ?_ ?_
  · intro n; refine ⟨?_, by dsimp only [mkTE]; exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]; dsimp only [D_E]; omega), ?_⟩
    · have h1a : (MvPolynomial.C (as n) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
      have h1b : (MvPolynomial.C (d0s n) : PlanePoly ℂ).totalDegree ≤ 1 := by rw [MvPolynomial.totalDegree_C]; omega
      have h1 : (MvPolynomial.C (as n) * MvPolynomial.X 0 + MvPolynomial.C (d0s n) : PlanePoly ℂ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le h1a h1b)
      have h2 : (MvPolynomial.X (1 : Fin 2) ^ M : PlanePoly ℂ).totalDegree ≤ M :=
        (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      have h3 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2); dsimp only [mkTE, D_E]; omega
    · dsimp only [mkTE, D_E]; split_ifs
      · have h2 : (MvPolynomial.X (1 : Fin 2) ^ (M + M) : PlanePoly ℂ).totalDegree ≤ M + M :=
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
        have h3 := (MvPolynomial.totalDegree_mul (MvPolynomial.C (c1s n * d1s n)) (MvPolynomial.X (1 : Fin 2) ^ (M + M) : PlanePoly ℂ)).trans
          (by simpa only [MvPolynomial.totalDegree_C, zero_add] using h2)
        omega
      · rw [MvPolynomial.totalDegree_C]; omega
  · refine ⟨?_, hX1_pow M (by dsimp only [D_E]; omega), ?_⟩
    · have h1a : ∀ n, (MvPolynomial.C (as n) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ).totalDegree ≤ 1 := fun _ =>
        (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
      have h1b : ∀ n, (MvPolynomial.C (d0s n) : PlanePoly ℂ).totalDegree ≤ 1 := fun _ => by rw [MvPolynomial.totalDegree_C]; omega
      have h1 : ∀ n, (MvPolynomial.C (as n) * MvPolynomial.X 0 + MvPolynomial.C (d0s n) : PlanePoly ℂ).totalDegree ≤ 1 := fun n =>
        (MvPolynomial.totalDegree_add _ _).trans (max_le (h1a n) (h1b n))
      have h2 : ∀ (_ : ℕ), (MvPolynomial.X (1 : Fin 2) ^ M : PlanePoly ℂ).totalDegree ≤ M := fun _ =>
        (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      dsimp only [mkTE, P_TE0]
      rw [liftPolySeq_eq_of_le 𝒰 (by dsimp only [D_E]; omega : 1 + M ≤ D_E) _
          (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (h1 n) (h2 n))),
        liftPolySeq_mul 𝒰 1 M (fun n => MvPolynomial.C (as n) * MvPolynomial.X 0 + MvPolynomial.C (d0s n))
          (fun _ => MvPolynomial.X (1 : Fin 2) ^ M) h1 h2,
        liftPolySeq_add 𝒰 1 (fun n => MvPolynomial.C (as n) * MvPolynomial.X 0) (fun n => MvPolynomial.C (d0s n)) h1a h1b,
        liftPolySeq_C_mul 𝒰 1 (fun n => as n) (fun _ => MvPolynomial.X (0 : Fin 2)) (fun _ => by rw [MvPolynomial.totalDegree_X]), has,
        liftPolySeq_ofConst 𝒰 1 (MvPolynomial.X 0) (by rw [MvPolynomial.totalDegree_X]), MvPolynomial.map_X,
        liftPolySeq_C, hd0s, ← liftPolySeq_eq_of_le 𝒰 (by dsimp only [D_E]; omega : M ≤ D_E) _ h2,
        hX1_pow M (by dsimp only [D_E]; omega), add_mul]
    · dsimp only [mkTE, P_TE1]; split_ifs
      · have h2 : ∀ _ : ℕ, (MvPolynomial.X (1 : Fin 2) ^ (M + M) : PlanePoly ℂ).totalDegree ≤ M + M := fun _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
        have h3 : ∀ n, (MvPolynomial.C (c1s n * d1s n) * MvPolynomial.X (1 : Fin 2) ^ (M + M) : PlanePoly ℂ).totalDegree ≤ M + M := fun n =>
          (MvPolynomial.totalDegree_mul _ _).trans (by simpa only [MvPolynomial.totalDegree_C, zero_add] using h2 n)
        have hmul : UltraField.mk 𝒰 (fun n => c1s n * d1s n) = c₁ * d₁ := by rw [← hc1s, ← hd1s]; rfl
        rw [liftPolySeq_eq_of_le 𝒰 (by dsimp only [D_E]; omega : M + M ≤ D_E) _ h3,
          liftPolySeq_C_mul 𝒰 (M + M) (fun n => c1s n * d1s n) (fun _ => MvPolynomial.X (1 : Fin 2) ^ (M + M)) h2,
          hmul, ← liftPolySeq_eq_of_le 𝒰 (by dsimp only [D_E]; omega : M + M ≤ D_E) _ h2, hX1_pow (M + M) (by dsimp only [D_E]; omega)]
      · rw [liftPolySeq_C]; congr 1; rw [← hc1s, ← hd1s]; rfl
  · intro n ⟨hna, hnc1, hnd1⟩
    refine ⟨.gagm (as n) (c1s n) m hna hnc1 hm,
      (toFunc (MvPolynomial.X 0 + MvPolynomial.C (d0s n)), toFunc (MvPolynomial.C (d1s n) * MvPolynomial.X 1)),
      rfl, ⟨d0s n, d1s n, hnd1, rfl⟩, ?_⟩
    dsimp only [mkTE]; change _ = (ofFrac _ _, ofFrac _ _); rw [add_mul]
    exact gagm_comp_aux (as n) (c1s n) m hna hnc1 hm (d0s n) (d1s n)
private lemma descent_gm2 (𝒰 : Ultrafilter ℕ) {D : ℕ}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n)) (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    {c₀ c₁ : UltraField 𝒰} {m n p q : ℤ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet : m * q - n * p ≠ 0)
    {τ Φ Ψ : PlaneRatMap (UltraField 𝒰)} (hτ : IsGroupTranslate .Gm2 τ) (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0)
    (hΦΨ : IsBirationalInv Φ Ψ)
    (hconj : ratComp Φ (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) =
      ratComp (ratComp τ (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).toRatMap (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).jacobian_ne_zero) Φ hΦ) :
    ∃ n : ℕ, IsGroupTranslateEndo (f n) := by
  have hrep : ∀ z : UltraField 𝒰, ∃ s : ℕ → ℂ, UltraField.mk 𝒰 s = z := fun z => Quotient.exists_rep z
  obtain ⟨d₀, d₁, hd₀, hd₁, hτ_eq⟩ := hτ
  obtain ⟨c0s, hc0s⟩ := hrep c₀; obtain ⟨c1s, hc1s⟩ := hrep c₁
  obtain ⟨d0s, hd0s⟩ := hrep d₀; obtain ⟨d1s, hd1s⟩ := hrep d₁
  let B : ℕ := max (max m.natAbs n.natAbs) (max p.natAbs q.natAbs) + 1; let D_E : ℕ := 4 * B
  let Q_TE : PlanePoly (UltraField 𝒰) := MvPolynomial.X 0 ^ B * MvPolynomial.X 1 ^ B
  let P_TE0 : PlanePoly (UltraField 𝒰) := MvPolynomial.C (c₀ * d₀) * MvPolynomial.X 0 ^ (B + m).toNat * MvPolynomial.X 1 ^ (B + n).toNat
  let P_TE1 : PlanePoly (UltraField 𝒰) := MvPolynomial.C (c₁ * d₁) * MvPolynomial.X 0 ^ (B + p).toNat * MvPolynomial.X 1 ^ (B + q).toNat
  have hBm : m.natAbs ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
  have hBn : n.natAbs ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
  have hBp : p.natAbs ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hBq : q.natAbs ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hQ_ne : Q_TE ≠ 0 := mul_ne_zero (pow_ne_zero B (MvPolynomial.X_ne_zero 0)) (pow_ne_zero B (MvPolynomial.X_ne_zero 1))
  have hTE_eq : ratComp τ (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).toRatMap
      (Group2Endo.gm2 c₀ c₁ m n p q hc₀ hc₁ hdet).jacobian_ne_zero = (ofFrac P_TE0 Q_TE, ofFrac P_TE1 Q_TE) := by
    rw [hτ_eq]; exact gm2_comp_aux c₀ c₁ m n p q hc₀ hc₁ hdet d₀ d₁ B hBm hBn hBp hBq
  have hXpow : ∀ (i : Fin 2) (K : ℕ),
      liftPolySeq 𝒰 K (fun _ => (MvPolynomial.X i : PlanePoly ℂ) ^ K) = MvPolynomial.X i ^ K := fun i K => by
    have h := liftPolySeq_pow 𝒰 1 (fun _ => (MvPolynomial.X i : PlanePoly ℂ)) (fun _ => by simp) K
    rw [mul_one, liftPolySeq_X 𝒰 1 le_rfl i] at h; exact h
  have hmon_lift : ∀ (s : ℕ → ℂ) (S : UltraField 𝒰) (a b : ℕ), UltraField.mk 𝒰 s = S → a ≤ 2 * B → b ≤ 2 * B →
      liftPolySeq 𝒰 D_E (fun k => MvPolynomial.C (s k) * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
        MvPolynomial.C S * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := fun s S a b hs ha hb => by
    have h1 : ∀ k, (MvPolynomial.C (s k) * (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ^ a).totalDegree ≤ a := fun k => by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]; simp
    have h2 : ∀ k : ℕ, ((MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) ^ b).totalDegree ≤ b := fun _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
    have hdeg : ∀ k : ℕ, (MvPolynomial.C (s k) * (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ^ a * MvPolynomial.X 1 ^ b).totalDegree ≤ a + b :=
      fun k => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (h1 k) (h2 k))
    have heq1 := liftPolySeq_eq_of_le 𝒰 (by dsimp only [D_E]; omega : a + b ≤ D_E)
      (fun k => MvPolynomial.C (s k) * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) hdeg
    have heq2 := liftPolySeq_mul 𝒰 a b
      (fun k => MvPolynomial.C (s k) * (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ^ a)
      (fun _ => (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) ^ b) h1 h2
    have heq3 := liftPolySeq_C_mul 𝒰 a s (fun _ => (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ^ a)
      (fun _ => (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]))
    rw [heq1, heq2, heq3, hs, hXpow 0 a, hXpow 1 b]
  have hQ_lift : liftPolySeq 𝒰 D_E (fun _ => (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ^ B * MvPolynomial.X 1 ^ B) = Q_TE := by
    have h1 : (MvPolynomial.C (1 : ℂ) * (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ^ B * MvPolynomial.X 1 ^ B) =
        MvPolynomial.X 0 ^ B * MvPolynomial.X 1 ^ B := by rw [map_one, one_mul]
    have h1_inf : (MvPolynomial.C (1 : UltraField 𝒰) * (MvPolynomial.X (0 : Fin 2) : PlanePoly (UltraField 𝒰)) ^ B * MvPolynomial.X 1 ^ B) = Q_TE := by
      rw [map_one, one_mul]
    rw [← h1_inf]; simpa [h1] using hmon_lift (fun _ => 1) 1 B B (by rfl) (Nat.le_mul_of_pos_left B (by decide)) (Nat.le_mul_of_pos_left B (by decide))
  have hB1 : (1 : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr (Nat.le_add_left 1 _)
  have hto : ∀ z : ℤ, z.natAbs ≤ B → (B + z).toNat ≤ 2 * B := fun z hz => by
    have h1 : z ≤ (B : ℤ) := Int.le_natAbs.trans (Int.ofNat_le.mpr hz)
    have hneg : -(B : ℤ) ≤ z := by
      have h := Int.le_natAbs (a := -z); rw [Int.natAbs_neg] at h; linarith [Int.ofNat_le.mpr hz]
    have hB0 : (0 : ℤ) ≤ (B : ℤ) := by linarith
    have hcast : ((2 * B : ℕ) : ℤ) = 2 * (B : ℤ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    exact Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg (by linarith), hcast]; linarith)
  let mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ := fun k =>
    (MvPolynomial.C (c0s k * d0s k) * MvPolynomial.X 0 ^ (B + m).toNat * MvPolynomial.X 1 ^ (B + n).toNat,
     MvPolynomial.X 0 ^ B * MvPolynomial.X 1 ^ B,
     MvPolynomial.C (c1s k * d1s k) * MvPolynomial.X 0 ^ (B + p).toNat * MvPolynomial.X 1 ^ (B + q).toNat)
  have hS_param : {k : ℕ | c0s k ≠ 0 ∧ c1s k ≠ 0 ∧ d0s k ≠ 0 ∧ d1s k ≠ 0} ∈ 𝒰 :=
    𝒰.inter_mem (𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp (by rw [hc0s]; exact hc₀)) fun _ h => h)
    (𝒰.inter_mem (𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp (by rw [hc1s]; exact hc₁)) fun _ h => h)
    (𝒰.inter_mem (𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp (by rw [hd0s]; exact hd₀)) fun _ h => h)
                 (𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp (by rw [hd1s]; exact hd₁)) fun _ h => h)))
  refine isGroupTranslateEndo_descent_core (hΨ := hΨ) 𝒰 f hf_deg hf_dom hΦΨ hconj D_E P_TE0 Q_TE P_TE1 hQ_ne hTE_eq _ hS_param mkTE ?_ ?_ ?_
  · intro k; dsimp only [mkTE]
    exact ⟨(totalDegree_C_mul_X_pow_le (c0s k * d0s k) (B + m).toNat (B + n).toNat (2 * B) (hto m hBm) (hto n hBn)).trans (by dsimp only [D_E]; omega),
           by have h : (MvPolynomial.C (1 : ℂ) * (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ^ B * MvPolynomial.X 1 ^ B).totalDegree ≤ D_E :=
                (totalDegree_C_mul_X_pow_le (1 : ℂ) B B (2 * B) (by omega) (by omega)).trans (by dsimp only [D_E]; omega)
              rw [map_one, one_mul] at h; exact h,
           (totalDegree_C_mul_X_pow_le (c1s k * d1s k) (B + p).toNat (B + q).toNat (2 * B) (hto p hBp) (hto q hBq)).trans (by dsimp only [D_E]; omega)⟩
  · exact ⟨hmon_lift (fun k => c0s k * d0s k) (c₀ * d₀) (B + m).toNat (B + n).toNat
             (by rw [← hc0s, ← hd0s]; rfl) (hto m hBm) (hto n hBn), hQ_lift,
           hmon_lift (fun k => c1s k * d1s k) (c₁ * d₁) (B + p).toNat (B + q).toNat
             (by rw [← hc1s, ← hd1s]; rfl) (hto p hBp) (hto q hBq)⟩
  · intro k ⟨hc0k, hc1k, hd0k, hd1k⟩
    refine ⟨.gm2 (c0s k) (c1s k) m n p q hc0k hc1k hdet,
      (toFunc (MvPolynomial.C (d0s k) * MvPolynomial.X 0), toFunc (MvPolynomial.C (d1s k) * MvPolynomial.X 1)),
      rfl, ⟨d0s k, d1s k, hd0k, hd1k, rfl⟩, ?_⟩
    dsimp only [mkTE]; change _ = (ofFrac _ _, ofFrac _ _)
    exact gm2_comp_aux (c0s k) (c1s k) m n p q hc0k hc1k hdet (d0s k) (d1s k) B hBm hBn hBp hBq
theorem isGroupTranslateEndo_descent (𝒰 : Ultrafilter ℕ) {D : ℕ}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n))
    (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    {E : Group2Endo (UltraField 𝒰)} {τ Φ Ψ : PlaneRatMap (UltraField 𝒰)}
    (hτ : IsGroupTranslate E.ty τ) (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0)
    (hΦΨ : IsBirationalInv Φ Ψ)
    (hconj : ratComp Φ (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) =
      ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ) :
    ∃ n : ℕ, IsGroupTranslateEndo (f n) := by
  cases E with
  | ga2 _ _ _ _ hdet => exact descent_ga2 𝒰 f hf_deg hf_dom hdet hτ hΦ hΨ hΦΨ hconj
  | gagm _ _ _ ha hc₁ hm => exact descent_gagm 𝒰 f hf_deg hf_dom ha hc₁ hm hτ hΦ hΨ hΦΨ hconj
  | gm2 _ _ _ _ _ _ hc₀ hc₁ hdet => exact descent_gm2 𝒰 f hf_deg hf_dom hc₀ hc₁ hdet hτ hΦ hΨ hΦΨ hconj
end ExactGroupTranslateDescent
section UltraAbelianAndDichotomy
def UltraAbelianSubgroup {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ}
    {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (B : ∀ n, Set (A n)) :
    Set (PlaneRatMap (UltraField 𝒰)) :=
  {g | ∃ a : ∀ n, A n, (∀ n, a n ∈ B n) ∧ g = ultraElem (𝒰 := 𝒰) S a}
theorem ultra_abelian_infinite {𝒰 : Ultrafilter ℕ} (h𝒰_cofin : (𝒰 : Filter ℕ) ≤ Filter.cofinite)
    {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (J : ℕ) (B : ∀ n, Set (A n)) (hB_one : ∀ n, (1 : A n) ∈ B n)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j) (m : ℕ) :
    ∃ g : Fin m → PlaneRatMap (UltraField 𝒰),
      Function.Injective g ∧ ∀ i, g i ∈ UltraAbelianSubgroup S B := by
  classical
  let S_big : Set ℕ := {n | m * J < Fintype.card (A n)}
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hcard (m * J + 1)).mono fun n hn => Nat.lt_of_succ_le hn)
  have hS_mem : S_big ∈ (𝒰 : Filter ℕ) := h𝒰_cofin (Filter.mem_cofinite.mpr
    ((Set.finite_lt_nat N).subset fun n hn => Nat.lt_of_not_le fun hle => hn (hN n hle)))
  have hB_big : ∀ n, n ∈ S_big → ∃ f : Fin m → A n, Function.Injective f ∧ ∀ i, f i ∈ B n := by
    intro n hn; obtain ⟨c, hc⟩ := hB_cofin n
    have hcard_le : Fintype.card (A n) ≤ J * (Finset.univ.filter (fun a : A n => a ∈ B n)).card := by
      have hsub : (Finset.univ : Finset (A n)) ⊆
          Finset.biUnion (Finset.univ : Finset (Fin J)) (fun j => (Finset.univ.filter (fun b : A n => b ∈ B n)).image (· * c j)) := by
        intro a _; obtain ⟨j, b, hb, rfl⟩ := hc a
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩⟩
      calc Fintype.card (A n) = (Finset.univ : Finset (A n)).card := rfl
        _ ≤ (Finset.biUnion Finset.univ (fun j => (Finset.univ.filter (fun b : A n => b ∈ B n)).image (· * c j))).card := Finset.card_le_card hsub
        _ ≤ ∑ j : Fin J, ((Finset.univ.filter (fun b : A n => b ∈ B n)).image (· * c j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin J, (Finset.univ.filter (fun b : A n => b ∈ B n)).card := Finset.sum_le_sum fun j _ => Finset.card_image_le
        _ = J * (Finset.univ.filter (fun a : A n => a ∈ B n)).card := by simp
    have hJ_pos : 0 < J := by
      by_contra h0; have hJ0 : J = 0 := by omega
      subst hJ0; have hpos : 0 < Fintype.card (A n) := Fintype.card_pos; have : Fintype.card (A n) ≤ 0 * _ := hcard_le; omega
    have hm_le : m ≤ (Finset.univ.filter (fun a : A n => a ∈ B n)).card := by
      have : m * J < J * (Finset.univ.filter (fun a : A n => a ∈ B n)).card := lt_of_lt_of_le hn hcard_le; nlinarith
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hm_le
    let e := Fintype.equivOfCardEq (by simp [hs_card] : Fintype.card (Fin m) = Fintype.card s)
    exact ⟨fun i => (e i).1, fun i₁ i₂ h => e.injective (Subtype.ext h), fun i => (Finset.mem_filter.mp (hs_sub (e i).2)).2⟩
  let mkElem : ∀ n, n ∈ S_big → Fin m → A n := fun n hn => Classical.choose (hB_big n hn)
  have hmk_inj : ∀ n (hn : n ∈ S_big), Function.Injective (mkElem n hn) := fun n hn => (Classical.choose_spec (hB_big n hn)).1
  have hmk_mem : ∀ n (hn : n ∈ S_big) (i : Fin m), mkElem n hn i ∈ B n := fun n hn => (Classical.choose_spec (hB_big n hn)).2
  let aSeq : Fin m → ∀ n, A n := fun i n => if hn : n ∈ S_big then mkElem n hn i else 1
  refine ⟨fun i => ultraElem (𝒰 := 𝒰) S (aSeq i), ?_, fun i => ⟨aSeq i, fun n => by
    dsimp only [aSeq]; split_ifs with hn; exact hmk_mem n hn i; exact hB_one n, rfl⟩⟩
  intro i₁ i₂ heq; by_contra hne
  let p₁ := fun n => Classical.choose (S.hρ_deg n (aSeq i₁ n))
  let q₁ := fun n => Classical.choose (Classical.choose_spec (S.hρ_deg n (aSeq i₁ n)))
  let p₂ := fun n => Classical.choose (S.hρ_deg n (aSeq i₂ n))
  let q₂ := fun n => Classical.choose (Classical.choose_spec (S.hρ_deg n (aSeq i₂ n)))
  have hp₁d : ∀ n, (p₁ n).totalDegree ≤ D_g := fun n => choose_p1_deg (S.hρ_deg n (aSeq i₁ n))
  have hq₁d : ∀ n, (q₁ n).totalDegree ≤ D_g := fun n => choose_q1_deg (S.hρ_deg n (aSeq i₁ n))
  have hp₂d : ∀ n, (p₂ n).totalDegree ≤ D_g := fun n => choose_p1_deg (S.hρ_deg n (aSeq i₂ n))
  have hq₂d : ∀ n, (q₂ n).totalDegree ≤ D_g := fun n => choose_q1_deg (S.hρ_deg n (aSeq i₂ n))
  have hq₁0 : ∀ n, q₁ n ≠ 0 := fun n => choose_q1_ne_zero (S.hρ_deg n (aSeq i₁ n))
  have hq₂0 : ∀ n, q₂ n ≠ 0 := fun n => choose_q1_ne_zero (S.hρ_deg n (aSeq i₂ n))
  have hcross : liftPolySeq 𝒰 (D_g + D_g) (fun n => p₁ n * q₂ n - p₂ n * q₁ n) = 0 := by
    have hfst := congr_arg Prod.fst heq
    change ofFrac (liftPolySeq 𝒰 D_g p₁) (liftPolySeq 𝒰 D_g q₁) = ofFrac (liftPolySeq 𝒰 D_g p₂) (liftPolySeq 𝒰 D_g q₂) at hfst
    have h1 := (ofFrac_eq_iff (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D_g q₁ hq₁d hq₁0)
      (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D_g q₂ hq₂d hq₂0)).mp hfst
    rw [liftPolySeq_sub 𝒰 (D_g + D_g) _ _ (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp₁d n) (hq₂d n)))
        (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp₂d n) (hq₁d n))),
      liftPolySeq_mul 𝒰 D_g D_g p₁ q₂ hp₁d hq₂d, liftPolySeq_mul 𝒰 D_g D_g p₂ q₁ hp₂d hq₁d, h1, sub_self]
  have hae : {n : ℕ | p₁ n * q₂ n - p₂ n * q₁ n = 0} ∈ (𝒰 : Filter ℕ) :=
    eventually_liftPolySeq_eq_zero 𝒰 _ (fun n => (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp₁d n) (hq₂d n)))
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp₂d n) (hq₁d n))))) hcross
  let r₁ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (S.hρ_deg n (aSeq i₁ n))))
  let s₁ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (S.hρ_deg n (aSeq i₁ n)))))
  let r₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (S.hρ_deg n (aSeq i₂ n))))
  let s₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (S.hρ_deg n (aSeq i₂ n)))))
  have hcross2 : liftPolySeq 𝒰 (D_g + D_g) (fun n => r₁ n * s₂ n - r₂ n * s₁ n) = 0 := by
    have hsnd := congr_arg Prod.snd heq
    change ofFrac (liftPolySeq 𝒰 D_g r₁) (liftPolySeq 𝒰 D_g s₁) = ofFrac (liftPolySeq 𝒰 D_g r₂) (liftPolySeq 𝒰 D_g s₂) at hsnd
    have hS1 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D_g s₁ (fun n => choose_q2_deg (S.hρ_deg n (aSeq i₁ n))) (fun n => choose_q2_ne_zero (S.hρ_deg n (aSeq i₁ n)))
    have hS2 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D_g s₂ (fun n => choose_q2_deg (S.hρ_deg n (aSeq i₂ n))) (fun n => choose_q2_ne_zero (S.hρ_deg n (aSeq i₂ n)))
    have h2 := (ofFrac_eq_iff hS1 hS2).mp hsnd
    rw [liftPolySeq_sub 𝒰 (D_g + D_g) _ _ (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p2_deg (S.hρ_deg n (aSeq i₁ n))) (choose_q2_deg (S.hρ_deg n (aSeq i₂ n)))))
        (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p2_deg (S.hρ_deg n (aSeq i₂ n))) (choose_q2_deg (S.hρ_deg n (aSeq i₁ n))))),
      liftPolySeq_mul 𝒰 D_g D_g r₁ s₂ (fun n => choose_p2_deg (S.hρ_deg n (aSeq i₁ n))) (fun n => choose_q2_deg (S.hρ_deg n (aSeq i₂ n))),
      liftPolySeq_mul 𝒰 D_g D_g r₂ s₁ (fun n => choose_p2_deg (S.hρ_deg n (aSeq i₂ n))) (fun n => choose_q2_deg (S.hρ_deg n (aSeq i₁ n))), h2, sub_self]
  have hae2 : {n : ℕ | r₁ n * s₂ n - r₂ n * s₁ n = 0} ∈ (𝒰 : Filter ℕ) :=
    eventually_liftPolySeq_eq_zero 𝒰 _ (fun n => (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p2_deg (S.hρ_deg n (aSeq i₁ n))) (choose_q2_deg (S.hρ_deg n (aSeq i₂ n)))))
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p2_deg (S.hρ_deg n (aSeq i₂ n))) (choose_q2_deg (S.hρ_deg n (aSeq i₁ n))))))) hcross2
  have hset : {n : ℕ | S.ρ n (aSeq i₁ n) = S.ρ n (aSeq i₂ n)} ∈ (𝒰 : Filter ℕ) :=
    𝒰.sets_of_superset (𝒰.inter_mem hae hae2) fun n ⟨hn1, hn2⟩ =>
      Prod.ext ((choose_f1 (S.hρ_deg n (aSeq i₁ n))).trans (((ofFrac_eq_iff (hq₁0 n) (hq₂0 n)).mpr (sub_eq_zero.mp hn1)).trans (choose_f1 (S.hρ_deg n (aSeq i₂ n))).symm))
        ((choose_f2 (S.hρ_deg n (aSeq i₁ n))).trans (((ofFrac_eq_iff (choose_q2_ne_zero (S.hρ_deg n (aSeq i₁ n))) (choose_q2_ne_zero (S.hρ_deg n (aSeq i₂ n)))).mpr (sub_eq_zero.mp hn2)).trans (choose_f2 (S.hρ_deg n (aSeq i₂ n))).symm))
  rcases 𝒰.nonempty_of_mem (𝒰.inter_mem hS_mem hset) with ⟨n, hn_big, hn_eq⟩
  change S.ρ n (aSeq i₁ n) = S.ρ n (aSeq i₂ n) at hn_eq
  dsimp only [aSeq] at hn_eq; simp only [hn_big, ↓reduceDIte] at hn_eq
  exact hne (hmk_inj n hn_big (S.hρ_inj n hn_eq))
inductive RegularizedCommutativeAction (k : Type*) [Field k] [CharZero k] (f : PlaneRatMap k) where
  | orbit1 (hf : jacobian f ≠ 0) (gt : Group1Type) (Φ Ψ : PlaneRatMap k)
      (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0) (hinv : IsBirationalInv Φ Ψ)
      (hf_reg : jacobian (ratComp (ratComp Ψ f hf) Φ hΦ) ≠ 0)
      (S : Set k) (hS : S.Infinite) (hS_in : ∀ t ∈ S, InGroup1 (k := k) gt t)
      (χ : k → k) (hχ_in : ∀ t ∈ S, InGroup1 (k := k) gt (χ t))
      (hequiv : ∀ t : k, ∀ ht : t ∈ S,
        ratComp (ratComp (ratComp Ψ f hf) Φ hΦ) (group1Trans gt t) (group1Trans_dom gt (hS_in t ht)) =
          ratComp (group1Trans gt (χ t)) (ratComp (ratComp Ψ f hf) Φ hΦ) hf_reg) :
      RegularizedCommutativeAction k f
  | openOrbit2 (hf : jacobian f ≠ 0) (ty : Group2Type) (Φ Ψ : PlaneRatMap k)
      (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0) (hinv : IsBirationalInv Φ Ψ)
      (hf_reg : jacobian (ratComp (ratComp Ψ f hf) Φ hΦ) ≠ 0)
      (H : Set (Fin 2 → k)) (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
      (hH_in : ∀ t ∈ H, InGroup2 (k := k) ty t) (hH_mul : ∀ s ∈ H, ∀ t ∈ H, group2Mul ty s t ∈ H)
      (χ : (Fin 2 → k) → (Fin 2 → k)) (hχ_in : ∀ t ∈ H, InGroup2 (k := k) ty (χ t))
      (hequiv : ∀ t : Fin 2 → k, ∀ ht : t ∈ H,
        ratComp (ratComp (ratComp Ψ f hf) Φ hΦ) (group2Trans ty t)
            (isGroupTranslate_dom (group2Trans_isGroupTranslate ty (hH_in t ht))) =
          ratComp (group2Trans ty (χ t)) (ratComp (ratComp Ψ f hf) Φ hΦ) hf_reg) :
      RegularizedCommutativeAction k f
theorem algebraic_dichotomy_of_regularized {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {f : PlaneRatMap k} (hf : jacobian f ≠ 0) (hreg : RegularizedCommutativeAction k f) :
    IsCurveProjection f hf ∨ IsGroupTranslateEndo f := by
  cases hreg with
  | orbit1 _ gt Φ Ψ hΦ hΨ hinv hf_reg S hS hS_in χ hχ_in hequiv =>
    exact Or.inl (isCurveProjection_of_group1Orbit hf hΦ hΨ hinv hf_reg gt S hS hS_in χ hχ_in hequiv)
  | openOrbit2 _ ty Φ Ψ hΦ hΨ hinv hf_reg H hH hH_in hH_mul χ hχ_in hequiv =>
    have hge_reg : IsGroupTranslateEndo (ratComp (ratComp Ψ f hf) Φ hΦ) :=
      open_orbit_rigidity_of_birat ty hf_reg H hH hH_in hH_mul χ hχ_in hequiv
    have hf_eq : f = ratComp (ratComp Φ (ratComp (ratComp Ψ f hf) Φ hΦ) hf_reg) Ψ hΨ :=
      birat_conj_symm hΦ hΨ hinv hf hf_reg rfl
    exact Or.inr (isGroupTranslateEndo_of_birat_conj hΨ hΦ ⟨hΨ, hΦ, hinv.2.2.2, hinv.2.2.1⟩ hf_reg hf_eq hge_reg)
private lemma descent_hh0_eq {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (n : ℕ) :
    S.h₀ = ratComp (ratComp (S.φ n) (S.h n) (S.hh_dom n)) (S.ψ n) (S.hψ_dom n) :=
  birat_conj_symm (S.hφ_dom n) (S.hψ_dom n) ⟨S.hφ_dom n, S.hψ_dom n, S.hψφ n, S.hφψ n⟩
    S.hh₀_dom (S.hh_dom n) (S.hconj n)
private lemma descent_cp_of_seq {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (n : ℕ)
    (hcp : IsCurveProjection (S.h n) (S.hh_dom_proof n)) : IsCurveProjection S.h₀ S.hh₀_dom :=
  isCurveProjection_of_birat_conj (S.hψ_dom n) (S.hφ_dom n)
    ⟨S.hψ_dom n, S.hφ_dom n, S.hφψ n, S.hψφ n⟩ (S.hh_dom n) (descent_hh0_eq S n) hcp
private lemma descent_ge_of_seq {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (n : ℕ)
    (hge : IsGroupTranslateEndo (S.h n)) : IsGroupTranslateEndo S.h₀ :=
  isGroupTranslateEndo_of_birat_conj (S.hψ_dom n) (S.hφ_dom n)
    ⟨S.hψ_dom n, S.hφ_dom n, S.hφψ n, S.hψφ n⟩ (S.hh_dom n) (descent_hh0_eq S n) hge
theorem algebraic_dichotomy_descent {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ}
    {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    (hreg : RegularizedCommutativeAction (UltraField 𝒰) (ultraH (𝒰 := 𝒰) S)) :
    IsCurveProjection S.h₀ S.hh₀_dom ∨ IsGroupTranslateEndo S.h₀ := by
  rcases algebraic_dichotomy_of_regularized (ultraH_dom S) hreg with hcp | hge
  · obtain ⟨n, hn⟩ := isCurveProjection_descent 𝒰 S.h S.hh_deg S.hh_dom_proof hcp
    exact Or.inl (descent_cp_of_seq S n hn)
  · obtain ⟨E, τ, Φ, Ψ, hτ, hΦ, hΨ, _, hΦΨ, hconj⟩ := hge
    obtain ⟨n, hn⟩ := isGroupTranslateEndo_descent 𝒰 S.h S.hh_deg S.hh_dom_proof hτ hΦ hΨ hΦΨ hconj
    exact Or.inr (descent_ge_of_seq S n hn)
end UltraAbelianAndDichotomy
section LemActionAndThRatPart3
/-- **§1.6 (`lem:action`)**: Algebraic dichotomy for bounded-degree finite group actions on `ℙ²`,
**conditional on `hreg : RegularizedCommutativeAction (UltraField 𝒰) (ultraH (𝒰 := 𝒰) S)`**.
The explicit hypothesis `hreg` isolates Cantat's regularization theorem (`\cite[\S2.2]{Cantat}`)
for the ultraproduct limit action of bounded-degree finite groups; given `hreg`, the theorem
unconditionally descends the `IsCurveProjection ∨ IsGroupTranslateEndo` dichotomy from the
ultraproduct to some finite level `n`. -/
theorem lem_action {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (𝒰 : Ultrafilter ℕ) (h𝒰_cofin : (𝒰 : Filter ℕ) ≤ Filter.cofinite)
    (J : ℕ) (B : ∀ n, Set (A n)) (hB_one : ∀ n, (1 : A n) ∈ B n)
    (hB_mul : ∀ n a b, a ∈ B n → b ∈ B n → a * b ∈ B n)
    (hB_comm : ∀ n a b, a ∈ B n → b ∈ B n → a * b = b * a)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j)
    (hreg : RegularizedCommutativeAction (UltraField 𝒰) (ultraH (𝒰 := 𝒰) S)) :
    IsCurveProjection S.h₀ S.hh₀_dom ∨ IsGroupTranslateEndo S.h₀ := by
  have _ := ultra_abelian_infinite h𝒰_cofin S hcard J B hB_one hB_cofin
  have _ := exists_abelian_finite_index (𝒰 := 𝒰) S J B hB_one hB_mul hB_comm hB_cofin
  exact algebraic_dichotomy_descent S hreg
structure ThRatPart3System (M : SurfaceLorentzModel) (δ : ℕ) (H : M.V)
    (S : CoverDynamicsSystem M δ H) (D_h D_g : ℕ)
    (A : ℕ → Type) [∀ n, Group (A n)] [∀ n, Fintype (A n)] where
  action : BoundedFiniteActionSeq D_h D_g (A := A)
  hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop
  hb_nn : ∀ n, 0 ≤ M.B (S.bSeq n) (S.bSeq n)
  hb_pos : ∀ n, 0 < M.B (S.bSeq n) (S.bSeq n)
  hb_H_pos : ∀ n, 0 < M.B (S.bSeq n) M.Hvec
  hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n
  L : ℕ → M.V
  hL_unit : ∀ n, PosUnit M (L n)
  hL_plane_bound : ∃ C_L : ℝ, 1 ≤ C_L ∧ ∀ n, M.B (S.xSeq n) (L n) ≤ C_L
  hnonfib : ¬ IsCurveProjection action.h₀ action.hh₀_dom
  hnonGroupOrbit : ¬ IsGroupTranslateEndo action.h₀
theorem th_rat_part3_of_simultaneous_markings {M : SurfaceLorentzModel} {δ : ℕ} {H : M.V}
    {S : CoverDynamicsSystem M δ H} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (sys : ThRatPart3System M δ H S D_h D_g A) (𝒰 : Ultrafilter ℕ) (h𝒰_cofin : (𝒰 : Filter ℕ) ≤ Filter.cofinite)
    (J : ℕ) (B : ∀ n, Set (A n)) (hB_one : ∀ n, (1 : A n) ∈ B n) (hB_mul : ∀ n a b, a ∈ B n → b ∈ B n → a * b ∈ B n)
    (hB_comm : ∀ n a b, a ∈ B n → b ∈ B n → a * b = b * a)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j)
    (hreg : RegularizedCommutativeAction (UltraField 𝒰) (ultraH (𝒰 := 𝒰) sys.action)) : False := by
  obtain ⟨C_L, hCL_ge1, hCL_xn⟩ := sys.hL_plane_bound
  obtain ⟨M₀, M₁, hM⟩ := CoverDynamicsSystem.simultaneous_bounded_markings
    S sys.hb_nn sys.hb_H_pos sys.hfix sys.L sys.hL_unit hCL_ge1 (fun n _ => hCL_xn n)
  have _ := hM 0 (sys.hb_pos 0)
  rcases lem_action sys.action sys.hcard 𝒰 h𝒰_cofin J B hB_one hB_mul hB_comm hB_cofin hreg with hcp | hge
  · exact sys.hnonfib hcp
  · exact sys.hnonGroupOrbit hge
def th_rat_part3_markings_of_planeClass {M : SurfaceLorentzModel} {δ : ℕ} {H : M.V}
    (S : CoverDynamicsSystem M δ H) (ε : ℝ) {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (action : BoundedFiniteActionSeq D_h D_g (A := A)) (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hb_pos : ∀ n, 0 < M.B (S.bSeq n) (S.bSeq n)) (hb_H_pos : ∀ n, 0 < M.B (S.bSeq n) M.Hvec)
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n) (L : ℕ → M.V) (hL_unit : ∀ n, PosUnit M (L n))
    (hL_xn : ∀ n, M.B (S.xSeq n) (L n) ≤ planeClassBound ε)
    (hnonfib : ¬ IsCurveProjection action.h₀ action.hh₀_dom) (hnonGroupOrbit : ¬ IsGroupTranslateEndo action.h₀) :
    ThRatPart3System M δ H S D_h D_g A :=
  { action := action, hcard := hcard, hb_nn := fun n => (hb_pos n).le, hb_pos := hb_pos,
    hb_H_pos := hb_H_pos, hfix := hfix, L := L, hL_unit := hL_unit,
    hL_plane_bound := ⟨planeClassBound ε,
      le_trans (by have h1 := Real.sqrt_le_sqrt (phase2MaxU_ge_one ε); rw [Real.sqrt_one] at h1; exact h1)
        (le_max_left _ _), hL_xn⟩,
    hnonfib := hnonfib, hnonGroupOrbit := hnonGroupOrbit }
theorem th_rat_part3 {M : SurfaceLorentzModel} {δ : ℕ} {H : M.V} {S : CoverDynamicsSystem M δ H} (ε : ℝ)
    {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (action : BoundedFiniteActionSeq D_h D_g (A := A)) (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hb_pos : ∀ n, 0 < M.B (S.bSeq n) (S.bSeq n)) (hb_H_pos : ∀ n, 0 < M.B (S.bSeq n) M.Hvec)
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n) (L : ℕ → M.V) (hL_unit : ∀ n, PosUnit M (L n))
    (hL_xn : ∀ n, M.B (S.xSeq n) (L n) ≤ planeClassBound ε)
    (hnonfib : ¬ IsCurveProjection action.h₀ action.hh₀_dom) (hnonGroupOrbit : ¬ IsGroupTranslateEndo action.h₀)
    (𝒰 : Ultrafilter ℕ) (h𝒰_cofin : (𝒰 : Filter ℕ) ≤ Filter.cofinite)
    (J : ℕ) (B : ∀ n, Set (A n)) (hB_one : ∀ n, (1 : A n) ∈ B n) (hB_mul : ∀ n a b, a ∈ B n → b ∈ B n → a * b ∈ B n)
    (hB_comm : ∀ n a b, a ∈ B n → b ∈ B n → a * b = b * a)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j)
    (hreg : RegularizedCommutativeAction (UltraField 𝒰) (ultraH (𝒰 := 𝒰) action)) : False :=
  th_rat_part3_of_simultaneous_markings
    (th_rat_part3_markings_of_planeClass S ε action hcard hb_pos hb_H_pos hfix L hL_unit hL_xn hnonfib hnonGroupOrbit)
    𝒰 h𝒰_cofin J B hB_one hB_mul hB_comm hB_cofin hreg
end LemActionAndThRatPart3
end DML.PlaneModelsCover.FiniteGroupAction
