import FiniteGroupAction

/-!
# Algebraic helpers, finite-index Zariski density, and translation invariance (§16.3)

Helper module for `FiniteGroupActionRigidity.lean` and `FiniteGroupActionAssembly.lean`:
- Monomial indexing `monoFin2` and degree-bounded polynomial evaluation (`map_mvPoly_eq_zero_iff`).
- Birational conjugacy preserves `IsCurveProjection`; `IsSurjEndo → IsGroupTranslateEndo`.
- Group-law coordinates (`InGroup2`, `group2Mul`, `group2Inv`, `group2One`, `group2Trans`,
  `group2ShiftPoly`, `group2ShiftPoly_poly`) and finite-index Zariski density
  (`finite_index_preserves_zariski_dense`).
- Zariski-density extension (`extend_planePoly_eq_zero`) and additive-translation constancy/linearity
  (`planeFunc_pderiv1_zero_of_add_inv`, `planeFunc_lin_of_add_inv`).
-/

noncomputable section

namespace DML.PlaneModelsCover.FiniteGroupAction

/-! ### Monomial indexing and polynomial vanishing -/

section PolyHelpers

/-- Monomial index set for polynomials in `k[X₀, X₁]` of total degree `≤ N`. -/
def monoFin2 (N : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun p : ℕ × ℕ => p.1 + p.2 ≤ N)).image
    (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2)

lemma sum_fin2_eq (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma mem_monoFin2_iff {N : ℕ} {m : Fin 2 →₀ ℕ} :
    m ∈ monoFin2 N ↔ m 0 + m 1 ≤ N := by
  unfold monoFin2
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨_, _⟩, hab⟩, rfl⟩
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero, zero_add]
    exact hab
  · intro hm
    refine ⟨(m 0, m 1), ⟨⟨by omega, by omega⟩, hm⟩, ?_⟩
    ext i; fin_cases i <;> simp

lemma map_mvPoly_eq_zero_iff {R k : Type*} [CommSemiring R] [CommSemiring k] {B : ℕ}
    (ev : R →+* k) (F : PlanePoly R)
    (hdeg : (MvPolynomial.map ev F).totalDegree ≤ B) :
    MvPolynomial.map ev F = 0 ↔ ∀ m ∈ monoFin2 B, ev (F.coeff m) = 0 := by
  constructor
  · intro h m _
    rw [← MvPolynomial.coeff_map, h]
    simp
  · intro h
    ext m
    rw [MvPolynomial.coeff_map]
    simp only [AddMonoidAlgebra.coeff_zero]
    by_cases hm : m ∈ monoFin2 B
    · exact h m hm
    · have hgt : B < m 0 + m 1 := by
        by_contra hle; push Not at hle; exact hm (mem_monoFin2_iff.mpr hle)
      by_contra hne
      have hne' : (MvPolynomial.map ev F).coeff m ≠ 0 := by rwa [MvPolynomial.coeff_map]
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne')
      rw [sum_fin2_eq] at hle; omega

lemma poly_eq_zero_of_zariski_dense {k : Type*} [Field k] [CharZero k]
    {S : Set (Fin 2 → k)}
    (hS : ∀ F : PlanePoly k, F ≠ 0 → ∃ v ∈ S, MvPolynomial.eval v F ≠ 0)
    {Q : PlanePoly k} (hvan : ∀ v ∈ S, MvPolynomial.eval v Q = 0) : Q = 0 := by
  by_contra hne
  obtain ⟨v, hv, hne'⟩ := hS Q hne
  exact hne' (hvan v hv)

lemma ratPullback_congr {k : Type*} [Field k] [CharZero k]
    {f₁ f₂ : PlaneRatMap k} (hf₁ : jacobian f₁ ≠ 0) (hf₂ : jacobian f₂ ≠ 0)
    (heq : f₁ = f₂) (u : PlaneFunc k) :
    ratPullback f₁ hf₁ u = ratPullback f₂ hf₂ u := by
  subst heq; rfl

/-- Every surjective endomorphism of a 2D commutative linear algebraic group is in particular
a group-translate endomorphism (with trivial translation `planeId`). -/
theorem isGroupTranslateEndo_of_isSurjEndo {k : Type*} [Field k] [CharZero k]
    {ψ : PlaneRatMap k} (hs : IsSurjEndo ψ) : IsGroupTranslateEndo ψ := by
  obtain ⟨E, Φ, Ψ, hΦ, hΨ, hψ, hΦΨ, hconj⟩ := hs
  refine ⟨E, planeId k, Φ, Ψ, isGroupTranslate_id E.ty, hΦ, hΨ, hψ, hΦΨ, ?_⟩
  rw [ratComp_planeId_right E.toRatMap E.jacobian_ne_zero]
  exact hconj

private lemma ratPullback_poly_aeval' {k : Type*} [Field k] [CharZero k]
    (φ : PlaneRatMap k) (hφ : jacobian φ ≠ 0) (u : PlaneFunc k) (R : Polynomial k) :
    Polynomial.aeval (ratPullback φ hφ u) R = ratPullback φ hφ (Polynomial.aeval u R) := by
  have hcomp : (ratPullback φ hφ).comp (algebraMap k (PlaneFunc k)) = algebraMap k (PlaneFunc k) := by
    ext c
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← toFunc_C, ratPullback_toFunc φ hφ (MvPolynomial.C c), aevalRat_C]; rfl
  calc Polynomial.aeval (ratPullback φ hφ u) R
      = Polynomial.eval₂ (algebraMap k (PlaneFunc k)) (ratPullback φ hφ u) R := rfl
    _ = Polynomial.eval₂ ((ratPullback φ hφ).comp (algebraMap k (PlaneFunc k))) (ratPullback φ hφ u) R := by
        rw [hcomp]
    _ = ratPullback φ hφ (Polynomial.eval₂ (algebraMap k (PlaneFunc k)) u R) :=
        (Polynomial.hom_eval₂ R (algebraMap k (PlaneFunc k)) (ratPullback φ hφ) u).symm
    _ = ratPullback φ hφ (Polynomial.aeval u R) := rfl

private lemma curveProj_pullback_eq {k : Type*} [Field k] [CharZero k]
    {h₁ h₂ φ α : PlaneRatMap k}
    (hφ : jacobian φ ≠ 0) (hα : jacobian α ≠ 0) (hinv : IsBirationalInv φ α)
    (hh₂ : jacobian h₂ ≠ 0) (hconj : h₁ = ratComp (ratComp α h₂ hh₂) φ hφ)
    (hh₁ : jacobian h₁ ≠ 0) (u₂ : PlaneFunc k) :
    ratPullback h₁ hh₁ (ratPullback φ hφ u₂) = ratPullback φ hφ (ratPullback h₂ hh₂ u₂) := by
  have hφα_dom : jacobian (ratComp φ α hα) ≠ 0 := jacobian_ratComp_ne_zero hα hφ
  have hh₂φ_dom : jacobian (ratComp h₂ φ hφ) ≠ 0 := jacobian_ratComp_ne_zero hφ hh₂
  have hαh₂ : jacobian (ratComp α h₂ hh₂) ≠ 0 := jacobian_ratComp_ne_zero hh₂ hα
  have hφh₁ : ratComp φ h₁ hh₁ = ratComp h₂ φ hφ := by
    have hA : ratComp φ h₁ hh₁ =
        ratComp φ (ratComp (ratComp α h₂ hh₂) φ hφ) (jacobian_ratComp_ne_zero hφ hαh₂) :=
      ratComp_congr_right hh₁ (jacobian_ratComp_ne_zero hφ hαh₂) hconj
    have hB : ratComp φ (ratComp (ratComp α h₂ hh₂) φ hφ) (jacobian_ratComp_ne_zero hφ hαh₂) =
        ratComp φ (ratComp α (ratComp h₂ φ hφ) hh₂φ_dom) (jacobian_ratComp_ne_zero hh₂φ_dom hα) :=
      ratComp_congr_right (jacobian_ratComp_ne_zero hφ hαh₂) (jacobian_ratComp_ne_zero hh₂φ_dom hα)
        (ratComp_assoc α h₂ φ hh₂ hφ)
    have hC : ratComp φ (ratComp α (ratComp h₂ φ hφ) hh₂φ_dom) (jacobian_ratComp_ne_zero hh₂φ_dom hα) =
        ratComp (ratComp φ α hα) (ratComp h₂ φ hφ) hh₂φ_dom :=
      (ratComp_assoc φ α (ratComp h₂ φ hφ) hα hh₂φ_dom).symm
    rw [hA, hB, hC, ratComp_congr_left hh₂φ_dom hinv.2.2.2,
      ratComp_planeId_right (ratComp h₂ φ hφ) hh₂φ_dom]
  calc ratPullback h₁ hh₁ (ratPullback φ hφ u₂)
      = ratPullback (ratComp φ h₁ hh₁) (jacobian_ratComp_ne_zero hh₁ hφ) u₂ :=
        ratPullback_ratComp hφ hh₁ u₂
    _ = ratPullback (ratComp h₂ φ hφ) hh₂φ_dom u₂ :=
        ratPullback_congr (jacobian_ratComp_ne_zero hh₁ hφ) hh₂φ_dom hφh₁ u₂
    _ = ratPullback φ hφ (ratPullback h₂ hh₂ u₂) :=
        (ratPullback_ratComp hh₂ hφ u₂).symm

private theorem isCurveProjection_of_birat_conj_aux {k : Type*} [Field k] [CharZero k]
    {h₁ h₂ φ α : PlaneRatMap k}
    (hφ : jacobian φ ≠ 0) (hα : jacobian α ≠ 0) (hinv : IsBirationalInv φ α)
    (hh₂ : jacobian h₂ ≠ 0) (hconj : h₁ = ratComp (ratComp α h₂ hh₂) φ hφ)
    (hcp₂ : IsCurveProjection h₂ hh₂) (hh₁ : jacobian h₁ ≠ 0) :
    IsCurveProjection h₁ hh₁ := by
  obtain ⟨u₂, P_g, Q_g, hu₂_nc, hQg, hcp_eq⟩ := hcp₂
  refine ⟨ratPullback φ hφ u₂, P_g, Q_g, ?_, hQg, ?_⟩
  · intro c hc
    apply hu₂_nc c
    apply ratPullback_injective hφ
    rw [hc, ratPullback_toFunc φ hφ, aevalRat_C, toFunc_C]
  · have h2 : ratPullback φ hφ (ratPullback h₂ hh₂ u₂) =
        ratPullback φ hφ (Polynomial.aeval u₂ P_g / Polynomial.aeval u₂ Q_g) :=
      congr_arg (fun x => ratPullback φ hφ x) hcp_eq
    have hdiv : ratPullback φ hφ (Polynomial.aeval u₂ P_g / Polynomial.aeval u₂ Q_g) =
        Polynomial.aeval (ratPullback φ hφ u₂) P_g / Polynomial.aeval (ratPullback φ hφ u₂) Q_g := by
      rw [map_div₀, ratPullback_poly_aeval', ratPullback_poly_aeval']
    exact (curveProj_pullback_eq hφ hα hinv hh₂ hconj hh₁ u₂).trans (h2.trans hdiv)

/-- Birational conjugacy preserves `IsCurveProjection`. -/
theorem isCurveProjection_of_birat_conj {k : Type*} [Field k] [CharZero k]
    {h₁ h₂ φ α : PlaneRatMap k}
    (hφ : jacobian φ ≠ 0) (hα : jacobian α ≠ 0) (hinv : IsBirationalInv φ α)
    (hh₂ : jacobian h₂ ≠ 0) (hconj : h₁ = ratComp (ratComp α h₂ hh₂) φ hφ)
    (hcp₂ : IsCurveProjection h₂ hh₂) :
    IsCurveProjection h₁ (by rw [hconj]; exact jacobian_ratComp_ne_zero hφ (jacobian_ratComp_ne_zero hh₂ hα)) :=
  isCurveProjection_of_birat_conj_aux hφ hα hinv hh₂ hconj hcp₂ _

end PolyHelpers

/-! ### Group-law coordinates, shifts, and finite-index Zariski density -/

section Group2Coords

/-- Group-law domain predicate for `ty : Group2Type`. -/
abbrev InGroup2 {k : Type*} [Field k] : Group2Type → (Fin 2 → k) → Prop
  | .Ga2, _ => True
  | .GaGm, t => t 1 ≠ 0
  | .Gm2, t => t 0 ≠ 0 ∧ t 1 ≠ 0

/-- Group operation on `T_ty(k)` in coordinates. -/
def group2Mul {k : Type*} [Field k] : Group2Type → (Fin 2 → k) → (Fin 2 → k) → (Fin 2 → k)
  | .Ga2, s, t => ![s 0 + t 0, s 1 + t 1]
  | .GaGm, s, t => ![s 0 + t 0, s 1 * t 1]
  | .Gm2, s, t => ![s 0 * t 0, s 1 * t 1]

/-- Group inverse on `T_ty(k)` in coordinates. -/
def group2Inv {k : Type*} [Field k] : Group2Type → (Fin 2 → k) → (Fin 2 → k)
  | .Ga2, t => ![-t 0, -t 1]
  | .GaGm, t => ![-t 0, (t 1)⁻¹]
  | .Gm2, t => ![(t 0)⁻¹, (t 1)⁻¹]

/-- Group identity on `T_ty(k)` in coordinates. -/
def group2One {k : Type*} [Field k] : Group2Type → (Fin 2 → k)
  | .Ga2 => ![0, 0]
  | .GaGm => ![0, 1]
  | .Gm2 => ![1, 1]

/-- Standard translation map `τ_t : T_ty ⇢ T_ty` for `t ∈ T_ty(k)`. -/
def group2Trans {k : Type*} [Field k] : Group2Type → (Fin 2 → k) → PlaneRatMap k
  | .Ga2, t => (toFunc (MvPolynomial.X 0 + MvPolynomial.C (t 0)),
                toFunc (MvPolynomial.X 1 + MvPolynomial.C (t 1)))
  | .GaGm, t => (toFunc (MvPolynomial.X 0 + MvPolynomial.C (t 0)),
                 toFunc (MvPolynomial.C (t 1) * MvPolynomial.X 1))
  | .Gm2, t => (toFunc (MvPolynomial.C (t 0) * MvPolynomial.X 0),
                toFunc (MvPolynomial.C (t 1) * MvPolynomial.X 1))

lemma group2Trans_isGroupTranslate {k : Type*} [Field k] (ty : Group2Type)
    {t : Fin 2 → k} (ht : InGroup2 (k := k) ty t) :
    IsGroupTranslate ty (group2Trans ty t) := by
  cases ty with
  | Ga2 => exact ⟨t 0, t 1, rfl⟩
  | GaGm => exact ⟨t 0, t 1, ht, rfl⟩
  | Gm2 => exact ⟨t 0, t 1, ht.1, ht.2, rfl⟩

/-- Coordinate polynomials of `group2Trans ty c` in `PlanePoly k`. -/
def group2TransPoly {k : Type*} [Field k] : Group2Type → (Fin 2 → k) → Fin 2 → PlanePoly k
  | .Ga2, c, j => if j = 0 then MvPolynomial.X 0 + MvPolynomial.C (c 0)
                  else MvPolynomial.X 1 + MvPolynomial.C (c 1)
  | .GaGm, c, j => if j = 0 then MvPolynomial.X 0 + MvPolynomial.C (c 0)
                   else MvPolynomial.C (c 1) * MvPolynomial.X 1
  | .Gm2, c, j => if j = 0 then MvPolynomial.C (c 0) * MvPolynomial.X 0
                  else MvPolynomial.C (c 1) * MvPolynomial.X 1

/-- Pullback of a polynomial along `group2Trans ty c`. -/
def group2ShiftPoly {k : Type*} [Field k] (ty : Group2Type) (c : Fin 2 → k) (F : PlanePoly k) :
    PlanePoly k :=
  MvPolynomial.aeval (group2TransPoly ty c) F

lemma eval_group2ShiftPoly {k : Type*} [Field k] (ty : Group2Type)
    (c x : Fin 2 → k) (F : PlanePoly k) :
    MvPolynomial.eval x (group2ShiftPoly ty c F) =
      MvPolynomial.eval (group2Mul ty x c) F := by
  unfold group2ShiftPoly
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    cases ty with
    | Ga2 => fin_cases j <;> simp [group2TransPoly, group2Mul, show (1 : Fin 2) ≠ 0 by decide]
    | GaGm =>
      fin_cases j
      · simp [group2TransPoly, group2Mul]
      · simp [group2TransPoly, group2Mul, show (1 : Fin 2) ≠ 0 by decide, mul_comm]
    | Gm2 =>
      fin_cases j <;> simp [group2TransPoly, group2Mul, show (1 : Fin 2) ≠ 0 by decide, mul_comm]

lemma group2Trans_eval_poly {k : Type*} [Field k] [CharZero k] (ty : Group2Type)
    (t : Fin 2 → k) (hdom : jacobian (group2Trans (k := k) ty t) ≠ 0) (P : PlanePoly k) :
    ratPullback (group2Trans ty t) hdom (toFunc P) = toFunc (group2ShiftPoly ty t P) := by
  rw [ratPullback_toFunc]
  cases ty with
  | Ga2 =>
    have hfun : group2TransPoly (k := k) .Ga2 t = fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C (t 0) else MvPolynomial.X 1 + MvPolynomial.C (t 1) := by
      ext i; fin_cases i <;> simp [group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]
    unfold group2ShiftPoly; rw [hfun]
    exact aevalRat_poly_pair (MvPolynomial.X 0 + MvPolynomial.C (t 0))
      (MvPolynomial.X 1 + MvPolynomial.C (t 1)) P
  | GaGm =>
    have hfun : group2TransPoly (k := k) .GaGm t = fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C (t 0) else MvPolynomial.C (t 1) * MvPolynomial.X 1 := by
      ext i; fin_cases i <;> simp [group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]
    unfold group2ShiftPoly; rw [hfun]
    exact aevalRat_poly_pair (MvPolynomial.X 0 + MvPolynomial.C (t 0))
      (MvPolynomial.C (t 1) * MvPolynomial.X 1) P
  | Gm2 =>
    have hfun : group2TransPoly (k := k) .Gm2 t = fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C (t 0) * MvPolynomial.X 0 else MvPolynomial.C (t 1) * MvPolynomial.X 1 := by
      ext i; fin_cases i <;> simp [group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]
    unfold group2ShiftPoly; rw [hfun]
    exact aevalRat_poly_pair (MvPolynomial.C (t 0) * MvPolynomial.X 0)
      (MvPolynomial.C (t 1) * MvPolynomial.X 1) P

lemma group2ShiftPoly_ne_zero {k : Type*} [Field k] [CharZero k] (ty : Group2Type)
    {t : Fin 2 → k} (ht : InGroup2 (k := k) ty t) {P : PlanePoly k} (hP : P ≠ 0) :
    group2ShiftPoly ty t P ≠ 0 := fun h0 => by
  have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate ty ht)
  have hne := aevalRat_ne_zero_of_jacobian_ne_zero (f := group2Trans ty t) hdom hP
  exact hne (by rw [← ratPullback_toFunc (group2Trans ty t) hdom P, group2Trans_eval_poly ty t hdom P, h0, toFunc_zero])

/-- Parametric family of shifted polynomials `t, x ↦ F(group2Mul ty x t)` in `(k[t])[x]`. -/
def group2Trans_poly {k : Type*} [Field k] :
    Group2Type → Fin 2 → PlanePoly (PlanePoly k)
  | .Ga2, j => if j = 0 then MvPolynomial.C (MvPolynomial.X 0) + MvPolynomial.X 0
               else MvPolynomial.C (MvPolynomial.X 1) + MvPolynomial.X 1
  | .GaGm, j => if j = 0 then MvPolynomial.C (MvPolynomial.X 0) + MvPolynomial.X 0
                else MvPolynomial.C (MvPolynomial.X 1) * MvPolynomial.X 1
  | .Gm2, j => if j = 0 then MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.X 0
               else MvPolynomial.C (MvPolynomial.X 1) * MvPolynomial.X 1

def group2ShiftPoly_poly {k : Type*} [Field k] (ty : Group2Type) (F : PlanePoly k) :
    PlanePoly (PlanePoly k) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C : k →+* PlanePoly (PlanePoly k))
    (group2Trans_poly (k := k) ty) F

lemma map_eval_group2ShiftPoly_poly {k : Type*} [Field k] (ty : Group2Type)
    (t : Fin 2 → k) (F : PlanePoly k) :
    MvPolynomial.map (MvPolynomial.eval t) (group2ShiftPoly_poly ty F) =
      group2ShiftPoly ty t F := by
  unfold group2ShiftPoly_poly group2ShiftPoly
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C,
        MvPolynomial.eval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    congr 1
    cases ty with
    | Ga2 =>
      fin_cases j
      · simp [group2Trans_poly, group2TransPoly, add_comm]
      · simp [group2Trans_poly, group2TransPoly, show (1 : Fin 2) ≠ 0 by decide, add_comm]
    | GaGm =>
      fin_cases j
      · simp [group2Trans_poly, group2TransPoly, add_comm]
      · simp [group2Trans_poly, group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]
    | Gm2 =>
      fin_cases j
      · simp [group2Trans_poly, group2TransPoly]
      · simp [group2Trans_poly, group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]

lemma totalDegree_group2ShiftPoly_le {k : Type*} [Field k] (ty : Group2Type)
    (t : Fin 2 → k) (F : PlanePoly k) :
    (group2ShiftPoly ty t F).totalDegree ≤ F.totalDegree := by
  unfold group2ShiftPoly
  have hg : ∀ j : Fin 2, (group2TransPoly ty t j).totalDegree ≤ 1 := by
    intro j
    cases ty with
    | Ga2 =>
      fin_cases j
      · simp only [group2TransPoly, Fin.isValue, Fin.mk_zero, ↓reduceIte]
        exact (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
      · simp only [group2TransPoly, Fin.isValue, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
    | GaGm =>
      fin_cases j
      · simp only [group2TransPoly, Fin.isValue, Fin.mk_zero, ↓reduceIte]
        exact (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
      · simp only [group2TransPoly, Fin.isValue, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
    | Gm2 =>
      fin_cases j
      · simp only [group2TransPoly, Fin.isValue, Fin.mk_zero, ↓reduceIte]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
      · simp only [group2TransPoly, Fin.isValue, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  rw [Fin.prod_univ_two]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hpow : ∀ (i : Fin 2), (group2TransPoly ty t i ^ d i).totalDegree ≤ d i := fun i => by
    have h1 : (group2TransPoly ty t i ^ d i).totalDegree ≤ d i * (group2TransPoly ty t i).totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    exact h1.trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
  have hsum := Nat.add_le_add (hpow 0) (hpow 1)
  have hdeg_d : d 0 + d 1 = d.sum (fun _ e => e) := (sum_fin2_eq d).symm
  exact hsum.trans (hdeg_d.le.trans (MvPolynomial.le_totalDegree hd))

lemma group2ShiftPoly_comp {k : Type*} [Field k] (ty : Group2Type)
    (s t : Fin 2 → k) (F : PlanePoly k) :
    group2ShiftPoly ty s (group2ShiftPoly ty t F) = group2ShiftPoly ty (group2Mul ty s t) F := by
  unfold group2ShiftPoly
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    congr 1
    cases ty with
    | Ga2 => fin_cases j <;> simp [group2TransPoly, group2Mul, show (1 : Fin 2) ≠ 0 by decide, add_assoc, map_add]
    | GaGm =>
      fin_cases j
      · simp [group2TransPoly, group2Mul, add_assoc, map_add]
      · simp [group2TransPoly, group2Mul, show (1 : Fin 2) ≠ 0 by decide, map_mul]; ring
    | Gm2 =>
      fin_cases j <;> simp [group2TransPoly, group2Mul, show (1 : Fin 2) ≠ 0 by decide, map_mul] <;> ring

/-- A finite-index subgroup of a Zariski-dense subset `H ⊆ T_ty(k)` remains Zariski-dense in `k²`. -/
theorem finite_index_preserves_zariski_dense {k : Type*} [Field k] [CharZero k]
    (ty : Group2Type) (H H₀ : Set (Fin 2 → k))
    (hH_dense : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H, MvPolynomial.eval t F ≠ 0)
    (m : ℕ) (c : Fin m → (Fin 2 → k))
    (hc_in : ∀ i, c i ∈ H ∧ InGroup2 (k := k) ty (c i))
    (hcov : ∀ t ∈ H, ∃ i : Fin m, ∃ h ∈ H₀, t = group2Mul ty h (c i)) :
    ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H₀, MvPolynomial.eval t F ≠ 0 := by
  intro F hF
  by_contra hvan; push Not at hvan
  let P : Fin m → PlanePoly k := fun i => group2ShiftPoly ty (group2Inv ty (c i)) F
  let Q : PlanePoly k := ∏ i : Fin m, P i
  have hmul_inv : ∀ i : Fin m, group2Mul (k := k) ty (c i) (group2Inv ty (c i)) = group2One ty := fun i => by
    cases ty with
    | Ga2 => ext j; fin_cases j <;> simp [group2Mul, group2Inv, group2One]
    | GaGm =>
      ext j; fin_cases j
      · simp [group2Mul, group2Inv, group2One]
      · simp [group2Mul, group2Inv, group2One, mul_inv_cancel₀ (hc_in i).2]
    | Gm2 =>
      ext j; fin_cases j
      · simp [group2Mul, group2Inv, group2One, mul_inv_cancel₀ (hc_in i).2.1]
      · simp [group2Mul, group2Inv, group2One, mul_inv_cancel₀ (hc_in i).2.2]
  have hQ0 : Q = 0 := by
    by_contra hne
    obtain ⟨t, ht, hne'⟩ := hH_dense Q hne
    apply hne'; simp only [Q, map_prod]
    obtain ⟨i, h, hh₀, hteq⟩ := hcov t ht
    have hPi0 : MvPolynomial.eval t (P i) = 0 := by
      dsimp only [P]
      rw [eval_group2ShiftPoly, hteq]
      have hassoc : group2Mul (k := k) ty (group2Mul ty h (c i)) (group2Inv ty (c i)) = h := by
        cases ty with
        | Ga2 => ext j; fin_cases j <;> simp [group2Mul, group2Inv, add_assoc]
        | GaGm =>
          ext j; fin_cases j
          · simp [group2Mul, group2Inv, add_assoc]
          · simp [group2Mul, group2Inv, mul_assoc, mul_inv_cancel₀ (hc_in i).2]
        | Gm2 =>
          ext j; fin_cases j
          · simp [group2Mul, group2Inv, mul_assoc, mul_inv_cancel₀ (hc_in i).2.1]
          · simp [group2Mul, group2Inv, mul_assoc, mul_inv_cancel₀ (hc_in i).2.2]
      rw [hassoc]; exact hvan h hh₀
    exact Finset.prod_eq_zero (Finset.mem_univ i) hPi0
  obtain ⟨i, hi0⟩ : ∃ i : Fin m, P i = 0 := by
    by_contra hall; push Not at hall
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hall i) hQ0
  have hF0 : F = 0 := by
    have hshift0 : group2ShiftPoly ty (group2One ty) F = F := by
      unfold group2ShiftPoly
      have hf : group2TransPoly (k := k) ty (group2One ty) = (MvPolynomial.X : Fin 2 → PlanePoly k) := by
        ext j; cases ty <;> (fin_cases j <;> simp [group2TransPoly, group2One, show (1 : Fin 2) ≠ 0 by decide])
      rw [hf, MvPolynomial.aeval_X_left]; rfl
    rw [← hshift0, ← hmul_inv i, ← group2ShiftPoly_comp]
    change group2ShiftPoly ty (c i) (P i) = 0
    unfold group2ShiftPoly; rw [hi0, map_zero]
  exact hF hF0

end Group2Coords

/-! ### Zariski-density extension and additive translation linearity -/

section ZariskiAndLinearity

/-- Zariski-density extension for parametric bivariate polynomials `A ∈ (k[t])[x]`. -/
lemma extend_planePoly_eq_zero {k : Type*} [Field k] [CharZero k]
    {H H' : Set (Fin 2 → k)}
    (hH : ∀ F : PlanePoly k, F ≠ 0 → ∃ x ∈ H, MvPolynomial.eval x F ≠ 0)
    (hH' : ∀ F : PlanePoly k, F ≠ 0 → ∃ t ∈ H', MvPolynomial.eval t F ≠ 0)
    (A : PlanePoly (PlanePoly k)) (B_x : ℕ)
    (hdeg : ∀ t : Fin 2 → k, (MvPolynomial.map (MvPolynomial.eval t) A).totalDegree ≤ B_x)
    (hvan : ∀ t ∈ H', ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval t) A) = 0) :
    ∀ t : Fin 2 → k, MvPolynomial.map (MvPolynomial.eval t) A = 0 := by
  have hcoeff0 : ∀ m ∈ monoFin2 B_x, A.coeff m = 0 := fun m hm =>
    poly_eq_zero_of_zariski_dense hH' fun t ht => by
      rw [← MvPolynomial.coeff_map, poly_eq_zero_of_zariski_dense hH (hvan t ht), AddMonoidAlgebra.coeff_zero]
      rfl
  intro t
  rw [map_mvPoly_eq_zero_iff (MvPolynomial.eval t) A (hdeg t)]
  intro m hm; rw [hcoeff0 m hm, map_zero]

/-- A rational function `w = P / Q` (`Q ≠ 0`) invariant under infinitely many `X₁`-translations satisfies `∂₁ w = 0`. -/
lemma planeFunc_pderiv1_zero_of_add_inv {k : Type*} [Field k] [CharZero k]
    {P Q : PlanePoly k} (hQ : Q ≠ 0) (w : PlaneFunc k) (hw : w = toFunc P / toFunc Q)
    (S : Set k) (hS : Set.Infinite S)
    (hinv : ∀ t ∈ S,
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C t) P) /
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C t) Q) =
      toFunc P / toFunc Q) :
    pderivFunc 1 w = 0 := by
  let sw : PlanePoly k ≃ₐ[k] PlanePoly k := MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)
  have hsw_inv : ∀ t ∈ S,
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw P)) /
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw Q)) =
      toFunc (sw P) / toFunc (sw Q) := by
    intro t ht
    have hsw_aeval : ∀ R : PlanePoly k,
        toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) (sw R)) =
        toFunc (sw (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C t) R)) := fun R => by
      induction R using MvPolynomial.induction_on with
      | C c => simp [sw, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, toFunc_add, toFunc_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, map_mul, map_mul, map_mul, toFunc_mul, toFunc_mul, ha]
        congr 1; fin_cases j
        · simp [sw, show (1 : Fin 2) ≠ 0 by decide]
        · simp [sw, show (1 : Fin 2) ≠ 0 by decide]
    have hsw_pb : ∀ R : PlanePoly k, toFunc (sw R) =
        aevalRat (toFunc (MvPolynomial.X 1), toFunc (MvPolynomial.X 0)) R := fun R => by
      induction R using MvPolynomial.induction_on with
      | C c => simp [sw, toFunc_C]
      | add a b ha hb => rw [map_add, map_add, toFunc_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, map_mul, toFunc_mul, ha]
        congr 1
        fin_cases j
        · simp [sw]
        · simp [sw]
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
    rw [hsw_aeval P, hsw_aeval Q, hsw_pb, hsw_pb, hsw_pb, hsw_pb]
    change aevalRat ψ _ / aevalRat ψ _ = aevalRat ψ P / aevalRat ψ Q
    rw [← ratPullback_toFunc ψ hψ_dom, ← ratPullback_toFunc ψ hψ_dom,
        ← ratPullback_toFunc ψ hψ_dom, ← ratPullback_toFunc ψ hψ_dom,
        ← map_div₀ (ratPullback ψ hψ_dom), hinv t ht, map_div₀ (ratPullback ψ hψ_dom)]
  have hQ' : sw Q ≠ 0 := fun h0 => hQ (sw.injective (by rw [h0, map_zero]))
  have hd0 := planeFunc_pderiv0_zero_of_add_inv hQ' (toFunc (sw P) / toFunc (sw Q)) rfl S hS hsw_inv
  have hnum : MvPolynomial.pderiv 0 (sw P) * sw Q - sw P * MvPolynomial.pderiv 0 (sw Q) = 0 := by
    apply toFunc_injective
    rw [toFunc_sub, toFunc_mul, toFunc_mul, toFunc_zero, sub_eq_zero]
    have hQF : toFunc (sw Q) ≠ 0 := toFunc_ne_zero_iff.mpr hQ'
    rw [pderivFunc_div 0 _ _ hQF, pderivFunc_toFunc, pderivFunc_toFunc] at hd0
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hd0).resolve_right (pow_ne_zero 2 hQF))
  have hcomm : ∀ R : PlanePoly k, sw (MvPolynomial.pderiv 1 R) = MvPolynomial.pderiv 0 (sw R) := fun R => by
    induction R using MvPolynomial.induction_on with
    | C c => simp [sw, MvPolynomial.algebraMap_eq]
    | add a b ha hb =>
      have h1 : sw ((MvPolynomial.pderiv 1) (a + b)) = sw ((MvPolynomial.pderiv 1) a) + sw ((MvPolynomial.pderiv 1) b) := by
        rw [map_add, map_add]
      have h2 : (MvPolynomial.pderiv 0) (sw (a + b)) = (MvPolynomial.pderiv 0) (sw a + sw b) := by
        rw [map_add]
      rw [h1, h2, ha, hb, map_add]
    | mul_X a j ha =>
      have hL : sw ((MvPolynomial.pderiv 1) (a * MvPolynomial.X j)) =
          sw a * sw ((MvPolynomial.pderiv 1) (MvPolynomial.X j)) +
          sw (MvPolynomial.X j) * sw ((MvPolynomial.pderiv 1) a) := by
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
      have hR : (MvPolynomial.pderiv 0) (sw (a * MvPolynomial.X j)) =
          sw a * (MvPolynomial.pderiv 0) (sw (MvPolynomial.X j)) +
          sw (MvPolynomial.X j) * (MvPolynomial.pderiv 0) (sw a) := by
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [hL, hR, ha]
      have hX : sw ((MvPolynomial.pderiv 1) (MvPolynomial.X j)) =
          (MvPolynomial.pderiv 0) (sw (MvPolynomial.X j)) := by
        fin_cases j
        · simp [sw, show (0 : Fin 2) ≠ 1 by decide]
        · simp [sw]
      rw [hX]
  have hnum1 : MvPolynomial.pderiv 1 P * Q - P * MvPolynomial.pderiv 1 Q = 0 := by
    apply sw.injective
    rw [map_sub, map_mul, map_mul, hcomm P, hcomm Q, map_zero]; exact hnum
  rw [hw, pderivFunc_div 1 _ _ (toFunc_ne_zero_iff.mpr hQ), pderivFunc_toFunc, pderivFunc_toFunc,
      ← toFunc_mul, ← toFunc_mul, ← toFunc_sub, hnum1, toFunc_zero, zero_div]

private lemma ratPullback_ga2_div_eq {k : Type*} [Field k] [CharZero k]
    (t : Fin 2 → k) (P Q : PlanePoly k) (hdom : jacobian (group2Trans .Ga2 t) ≠ 0)
    (h1 : ratPullback (group2Trans .Ga2 t) hdom (toFunc P / toFunc Q) = toFunc P / toFunc Q) :
    toFunc (group2ShiftPoly .Ga2 t P) / toFunc (group2ShiftPoly .Ga2 t Q) = toFunc P / toFunc Q := by
  rw [map_div₀ (ratPullback (group2Trans .Ga2 t) hdom), group2Trans_eval_poly .Ga2 t hdom P,
    group2Trans_eval_poly .Ga2 t hdom Q] at h1
  exact h1

/-- Any rational function `f : PlaneFunc k` satisfying `ratPullback τ_{(t, 0)} f = f + C (c₀ t)`
for an infinite set of `t` and `ratPullback τ_{(0, s)} f = f + C (c₁ s)` for an infinite set of `s`
is linear `a X₀ + b X₁ + d`. -/
lemma planeFunc_lin_of_add_inv {k : Type*} [Field k] [CharZero k] (f : PlaneFunc k)
    (S₀ S₁ : Set k) (hS₀ : Set.Infinite S₀) (hS₁ : Set.Infinite S₁)
    (c₀ c₁ : k → k)
    (hinv₀ : ∀ t ∈ S₀,
      ratPullback (group2Trans .Ga2 ![t, 0])
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 trivial)) f =
      f + toFunc (MvPolynomial.C (c₀ t)))
    (hinv₁ : ∀ s ∈ S₁,
      ratPullback (group2Trans .Ga2 ![0, s])
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 trivial)) f =
      f + toFunc (MvPolynomial.C (c₁ s))) :
    ∃ a b d : k, f = toFunc (MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C d) := by
  have hd_inv : ∀ (i j : Fin 2) (c_fn : k → k) (t : Fin 2 → k),
      ratPullback (group2Trans .Ga2 t)
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)) f =
      f + toFunc (MvPolynomial.C (c_fn (if j = 0 then t 0 else t 1))) →
      ratPullback (group2Trans .Ga2 t)
        (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)) (pderivFunc i f) =
      pderivFunc i f := fun i j c_fn t hinv => by
    have hdom := isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := t) trivial)
    have h1 := congr_arg (pderivFunc i) hinv
    rw [pderivFunc_add, pderivFunc_const, add_zero] at h1
    conv_rhs => rw [← h1]
    refine Eq.trans ?_ (pderivFunc_ratPullback i (group2Trans .Ga2 t) hdom f).symm
    fin_cases j
    · dsimp only [group2Trans]
      fin_cases i
      · change ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 0 f) =
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 0 f) * pderivFunc 0 (toFunc (MvPolynomial.X 0 + MvPolynomial.C (t 0))) +
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 1 f) * pderivFunc 0 (toFunc (MvPolynomial.X 1 + MvPolynomial.C (t 1)))
        rw [pderivFunc_X_add_C, pderivFunc_X_add_C]
        simp
      · change ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 1 f) =
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 0 f) * pderivFunc 1 (toFunc (MvPolynomial.X 0 + MvPolynomial.C (t 0))) +
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 1 f) * pderivFunc 1 (toFunc (MvPolynomial.X 1 + MvPolynomial.C (t 1)))
        rw [pderivFunc_X_add_C, pderivFunc_X_add_C]
        simp
    · dsimp only [group2Trans]
      fin_cases i
      · change ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 0 f) =
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 0 f) * pderivFunc 0 (toFunc (MvPolynomial.X 0 + MvPolynomial.C (t 0))) +
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 1 f) * pderivFunc 0 (toFunc (MvPolynomial.X 1 + MvPolynomial.C (t 1)))
        rw [pderivFunc_X_add_C, pderivFunc_X_add_C]
        simp
      · change ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 1 f) =
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 0 f) * pderivFunc 1 (toFunc (MvPolynomial.X 0 + MvPolynomial.C (t 0))) +
          ratPullback (group2Trans .Ga2 t) hdom (pderivFunc 1 f) * pderivFunc 1 (toFunc (MvPolynomial.X 1 + MvPolynomial.C (t 1)))
        rw [pderivFunc_X_add_C, pderivFunc_X_add_C]
        simp
  have htr0 : ∀ (t : k) (R : PlanePoly k),
      group2ShiftPoly .Ga2 ![t, 0] R =
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) R := fun t R => by
    unfold group2ShiftPoly
    have hfun : group2TransPoly .Ga2 ![t, 0] = fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i := by
      ext i; fin_cases i <;> simp [group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]
    rw [hfun]
  have htr1 : ∀ (s : k) (R : PlanePoly k),
      group2ShiftPoly .Ga2 ![0, s] R =
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C s) R := fun s R => by
    unfold group2ShiftPoly
    have hfun : group2TransPoly .Ga2 ![0, s] = fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C s := by
      ext i; fin_cases i <;> simp [group2TransPoly, show (1 : Fin 2) ≠ 0 by decide]
    rw [hfun]
  have hd_const : ∀ j : Fin 2, ∃ a : k, pderivFunc j f = toFunc (MvPolynomial.C a) := by
    intro j
    fin_cases j
    · obtain ⟨P, Q, hQ, hg_eq, _⟩ := exists_relPrime_frac (pderivFunc 0 f)
      have hd0 : pderivFunc 0 (pderivFunc 0 f) = 0 :=
        planeFunc_pderiv0_zero_of_add_inv hQ (pderivFunc 0 f) hg_eq S₀ hS₀ fun t ht => by
          rw [← htr0 t P, ← htr0 t Q]
          have hinv0 := hd_inv 0 0 c₀ ![t, 0] (by simpa using hinv₀ t ht)
          rw [hg_eq] at hinv0
          exact ratPullback_ga2_div_eq ![t, 0] P Q
            (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := ![t, 0]) trivial)) hinv0
      have hd1 : pderivFunc 1 (pderivFunc 0 f) = 0 :=
        planeFunc_pderiv1_zero_of_add_inv hQ (pderivFunc 0 f) hg_eq S₁ hS₁ fun s hs => by
          rw [← htr1 s P, ← htr1 s Q]
          have hinv1 := hd_inv 0 1 c₁ ![0, s] (by simpa using hinv₁ s hs)
          rw [hg_eq] at hinv1
          exact ratPullback_ga2_div_eq ![0, s] P Q
            (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := ![0, s]) trivial)) hinv1
      exact planeFunc_eq_C_of_pderiv_zero hd0 hd1
    · obtain ⟨P, Q, hQ, hg_eq, _⟩ := exists_relPrime_frac (pderivFunc 1 f)
      have hd0 : pderivFunc 0 (pderivFunc 1 f) = 0 :=
        planeFunc_pderiv0_zero_of_add_inv hQ (pderivFunc 1 f) hg_eq S₀ hS₀ fun t ht => by
          rw [← htr0 t P, ← htr0 t Q]
          have hinv0 := hd_inv 1 0 c₀ ![t, 0] (by simpa using hinv₀ t ht)
          rw [hg_eq] at hinv0
          exact ratPullback_ga2_div_eq ![t, 0] P Q
            (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := ![t, 0]) trivial)) hinv0
      have hd1 : pderivFunc 1 (pderivFunc 1 f) = 0 :=
        planeFunc_pderiv1_zero_of_add_inv hQ (pderivFunc 1 f) hg_eq S₁ hS₁ fun s hs => by
          rw [← htr1 s P, ← htr1 s Q]
          have hinv1 := hd_inv 1 1 c₁ ![0, s] (by simpa using hinv₁ s hs)
          rw [hg_eq] at hinv1
          exact ratPullback_ga2_div_eq ![0, s] P Q
            (isGroupTranslate_dom (group2Trans_isGroupTranslate .Ga2 (t := ![0, s]) trivial)) hinv1
      exact planeFunc_eq_C_of_pderiv_zero hd0 hd1
  obtain ⟨a, ha⟩ := hd_const 0
  obtain ⟨b, hb⟩ := hd_const 1
  have hd_diff : ∀ i : Fin 2, pderivFunc i (f - toFunc (MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1)) = 0 := by
    intro i
    rw [pderivFunc_sub, pderivFunc_lin2]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, ha, sub_self]
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hb, sub_self]
  obtain ⟨d, hd⟩ := planeFunc_eq_C_of_pderiv_zero (hd_diff 0) (hd_diff 1)
  refine ⟨a, b, d, ?_⟩
  have heq := sub_eq_iff_eq_add.mp hd
  rw [heq, toFunc_add, toFunc_add, add_comm (toFunc (MvPolynomial.C d)), ← toFunc_add]

end ZariskiAndLinearity

end DML.PlaneModelsCover.FiniteGroupAction

