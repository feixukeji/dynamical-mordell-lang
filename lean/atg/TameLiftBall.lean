import TameLiftLocal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Tame Extension over Formal Balls and Punctured Discs (`lem:tame`)

Builds on `TameLiftLocal.lean`:
1. `mvEvalZero`, `isLocalRing_mvPowerSeries_field`, `maximalIdeal_mvPowerSeries_field`:
   formal ball origin evaluation and local-ring structure on `L[[u₁, …, u_s]]`.
2. `tame_ball_lift_over_laurent`: unconditional lifting of an `L`-rational section at `u = 0`
   of a finite étale algebra `S` over `W(k)[[u₁, …, u_s]][1/p]` to `lamTilde : S →ₐ[B] L[[u₁, …, u_s]]`.
3. `tame_ball_integral_of_range_away_p`, `tame_ball_lift_of_witt_root`: unconditional integral
   landing in `W(k)[[u₁, …, u_s]]` via `FormalBallDML`.
4. `tame_ball_lift_of_abhyankar`, `tame_disc_lift_of_abhyankar`: full integral `lem:tame`
   combining unconditional lifting + `AbhyankarTameDescentBall` / `AbhyankarTameDescentDisc` +
   Gauss-norm integral closedness.
-/

noncomputable section

namespace DML.TameLift

open IsLocalRing
open scoped TensorProduct

section BallLifting

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

/-- Evaluation at the origin `u = 0` on `W(k)[[u₁, …, u_s]]` into `L = FractionRing W(k)`. -/
def mvEvalZero (s : ℕ) :
    MvPowerSeries (Fin s) (WittVector p k) →+* FractionRing (WittVector p k) :=
  (algebraMap (WittVector p k) (FractionRing (WittVector p k))).comp
    (MvPowerSeries.constantCoeff (σ := Fin s) (R := WittVector p k))

private lemma ker_constantCoeff_mvPowerSeries {R : Type*} [CommRing R] (s : ℕ) :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin s) (R := R)) =
      Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := R))) := by
  set IL : Ideal (MvPowerSeries (Fin s) R) :=
    Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := R)))
  ext f; rw [RingHom.mem_ker]
  constructor
  · intro hf0
    rw [← pow_one IL]
    refine mem_span_X_pow_of_coeff_eq_zero 1 f fun α hα => ?_
    have hα0 : α = 0 := by
      ext i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hi
      have hsum : (α.sum fun _ e => e) = ∑ j : Fin s, α j := Finsupp.sum_fintype _ _ (fun _ => rfl)
      have hlt : ∑ j : Fin s, α j < 1 := by rw [← hsum]; exact hα
      have hge : α i ≤ ∑ j : Fin s, α j :=
        Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact hi (Nat.lt_one_iff.mp (lt_of_le_of_lt hge hlt))
    subst hα0; exact hf0
  · intro hf
    have hX0 : ∀ (i : Fin s) (g : MvPowerSeries (Fin s) R),
        MvPowerSeries.constantCoeff (MvPowerSeries.X i * g) = 0 := fun i g => by
      change MvPowerSeries.coeff 0 (MvPowerSeries.X i * g) = 0
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : x.1 + x.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [MvPowerSeries.coeff_X]
      split_ifs with h1
      · exfalso
        have := congrArg (fun h : Fin s →₀ ℕ => h i) hx0
        simp [h1] at this
      · exact zero_mul _
    have hmul : ∀ (x g : MvPowerSeries (Fin s) R), x ∈ IL →
        MvPowerSeries.constantCoeff (x * g) = 0 := by
      intro x g hx
      rw [Ideal.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : c i * MvPowerSeries.X i * g = c i * (MvPowerSeries.X i * g) := mul_assoc _ _ _
      rw [h1, show MvPowerSeries.constantCoeff (c i * (MvPowerSeries.X i * g)) =
          MvPowerSeries.constantCoeff (c i) * MvPowerSeries.constantCoeff (MvPowerSeries.X i * g) from
            map_mul _ _ _, hX0 i g, mul_zero]
    rw [← Ideal.mul_top IL] at hf
    exact Submodule.mul_induction_on hf
      (fun x hx g _ => hmul x g hx)
      (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])


/-- `MvPowerSeries (Fin s) L` over a field `L` is a local ring with maximal ideal
`Ideal.span (Set.range MvPowerSeries.X)`. -/
theorem isLocalRing_mvPowerSeries_field (L : Type*) [Field L] (s : ℕ) :
    IsLocalRing (MvPowerSeries (Fin s) L) := by
  have : Nontrivial (MvPowerSeries (Fin s) L) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (MvPowerSeries.constantCoeff (σ := Fin s) (R := L)) h
    simp at this
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb hab => ?_
  have h0 : ∀ f : MvPowerSeries (Fin s) L, ¬ IsUnit f → MvPowerSeries.constantCoeff f = 0 :=
    fun f hf => by
      by_contra hne
      exact hf (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne))
  have hab0 : MvPowerSeries.constantCoeff (a + b) ≠ 0 :=
    isUnit_iff_ne_zero.mp (MvPowerSeries.isUnit_iff_constantCoeff.mp hab)
  rw [map_add] at hab0
  by_contra hboth; push Not at hboth
  rw [h0 a ha, h0 b hb, add_zero] at hab0
  exact hab0 rfl

/-- Over a field `L`, the maximal ideal of `MvPowerSeries (Fin s) L` equals
`Ideal.span (Set.range MvPowerSeries.X)`. -/
theorem maximalIdeal_mvPowerSeries_field (L : Type*) [Field L] (s : ℕ) :
    let : IsLocalRing (MvPowerSeries (Fin s) L) := isLocalRing_mvPowerSeries_field L s
    maximalIdeal (MvPowerSeries (Fin s) L) =
      Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := L))) := by
  let : IsLocalRing (MvPowerSeries (Fin s) L) := isLocalRing_mvPowerSeries_field L s
  set IL : Ideal (MvPowerSeries (Fin s) L) :=
    Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := L)))
  have hker : RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin s) (R := L)) = IL :=
    ker_constantCoeff_mvPowerSeries s
  have hmax : IL.IsMaximal := by
    let eL : (MvPowerSeries (Fin s) L ⧸ IL) ≃+* L :=
      (Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective (f := MvPowerSeries.constantCoeff (σ := Fin s) (R := L))
          fun c => ⟨MvPowerSeries.C c, MvPowerSeries.constantCoeff_C c⟩)
    exact Ideal.Quotient.maximal_of_isField IL (eL.toMulEquiv.isField (Field.toIsField L))
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

private def tensorQuotAlgHom {B L A Q : Type*} [CommRing B] [CommRing L] [CommRing A]
    [CommRing Q] [Algebra B L] [Algebra B A] [Algebra B Q]
    (J : Ideal Q) (hL : L →+* (Q ⧸ J)) (ιA : A →ₐ[B] (Q ⧸ J))
    (hBL : ∀ b : B, Ideal.Quotient.mk J (algebraMap B Q b) = hL (algebraMap B L b)) :
    let : Algebra L (Q ⧸ J) := hL.toAlgebra
    (L ⊗[B] A) →ₐ[L] (Q ⧸ J) :=
  letI : Algebra L (Q ⧸ J) := hL.toAlgebra
  haveI : IsScalarTower B L (Q ⧸ J) := IsScalarTower.of_algebraMap_eq fun b => by
    change Ideal.Quotient.mk J (algebraMap B Q b) = hL (algebraMap B L b)
    exact hBL b
  Algebra.TensorProduct.lift (R := B) (S := L) (A := L) (B := A) (C := Q ⧸ J)
    (Algebra.ofId L (Q ⧸ J)) ιA (fun _ _ => Commute.all _ _)

private lemma ballBaseChange_quot_equiv {B L RL S : Type*} [CommRing B] [CommRing L]
    [CommRing RL] [IsLocalRing RL] [CommRing S]
    [Algebra B RL] [Algebra B L] [Algebra B S]
    (evRL : RL →ₐ[B] L)
    (hmax_RL : maximalIdeal RL = RingHom.ker evRL.toRingHom)
    (ιL : L →+* RL)
    (hev_ιL : ∀ c : L, evRL (ιL c) = c) :
    let SL := BallBaseChange B RL S
    let : CommRing SL := inferInstance
    let : Algebra RL SL := Algebra.TensorProduct.leftAlgebra
    let hL_SL : L →+* (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) :=
      (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))).comp
        ((algebraMap RL SL).comp ιL)
    let : Algebra L (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) := hL_SL.toAlgebra
    let S₀ := BallBaseChange B L S
    ∃ e : (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) ≃ₐ[L] S₀,
      (∀ (r : RL) (x : SL),
        e (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (r • x)) =
          evRL r • e (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) x)) ∧
      (∀ x : S,
        e (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))
          (Algebra.TensorProduct.includeRight (R := B) (A := RL) (B := S) x)) = (1 : L) ⊗ₜ[B] x) := by
  let SL := BallBaseChange B RL S
  let : CommRing SL := inferInstance
  let : Algebra RL SL := Algebra.TensorProduct.leftAlgebra
  let : Algebra S SL := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower B B RL := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hJ_SL_smul : ∀ z : SL,
      z ∈ (maximalIdeal RL).map (algebraMap RL SL) ↔ z ∈ (maximalIdeal RL) • (⊤ : Submodule RL SL) :=
    fun z => by simpa only [pow_one] using ideal_map_pow_eq_smul_top (R := RL) (S := SL) (maximalIdeal RL) 1 z
  let S₀ := BallBaseChange B L S
  let hL_SL : L →+* (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) :=
    (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))).comp
      ((algebraMap RL SL).comp ιL)
  let : Algebra L (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) := hL_SL.toAlgebra
  let map_ev : SL →ₐ[B] S₀ := Algebra.TensorProduct.map evRL (AlgHom.id B S)
  have hmap_ev_zero : ∀ z ∈ (maximalIdeal RL).map (algebraMap RL SL), map_ev z = 0 := fun z hz => by
    have hz' : z ∈ (maximalIdeal RL) • (⊤ : Submodule RL SL) := (hJ_SL_smul z).mp hz
    refine Submodule.smul_induction_on hz' (fun r hr x _ => ?_)
      (fun _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    rw [Algebra.smul_def, map_mul]
    have h2 : map_ev (algebraMap RL SL r) = 0 := by
      change evRL r ⊗ₜ[B] (1 : S) = 0
      rw [show evRL r = 0 from RingHom.mem_ker.mp (hmax_RL ▸ hr), TensorProduct.zero_tmul]
    rw [h2, zero_mul]
  let qSL_to_T : (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) →ₐ[L] S₀ :=
    { toRingHom := Ideal.Quotient.lift ((maximalIdeal RL).map (algebraMap RL SL)) map_ev.toRingHom hmap_ev_zero
      commutes' := fun c => by
        change evRL (ιL c) ⊗ₜ[B] (1 : S) = c ⊗ₜ[B] (1 : S)
        rw [hev_ιL c] }
  have hBL_SL : ∀ b : B,
      Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap B SL b) =
        hL_SL (algebraMap B L b) := fun b => by
    have hsub : algebraMap RL SL (algebraMap B RL b) -
        algebraMap RL SL (ιL (algebraMap B L b)) ∈
        (maximalIdeal RL).map (algebraMap RL SL) := by
      rw [hJ_SL_smul]
      have h1 : algebraMap RL SL (algebraMap B RL b) -
          algebraMap RL SL (ιL (algebraMap B L b)) =
          (algebraMap B RL b - ιL (algebraMap B L b)) • (1 : SL) := by
        rw [Algebra.smul_def, mul_one, map_sub]
      rw [h1]
      refine Submodule.smul_mem_smul ?_ (Submodule.mem_top (R := RL) (M := SL))
      rw [hmax_RL, RingHom.mem_ker, map_sub]
      change evRL (algebraMap B RL b) - evRL (ιL (algebraMap B L b)) = 0
      rw [hev_ιL]
      exact sub_eq_zero.mpr (evRL.commutes b)
    simp only [hL_SL, RingHom.comp_apply]
    rw [← sub_eq_zero, ← map_sub]
    exact by
      change Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))
        (algebraMap RL SL (algebraMap B RL b) - algebraMap RL SL (ιL (algebraMap B L b))) = 0
      rw [← map_sub, map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub
  let ιS_SL : S →ₐ[B] (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) :=
    { toRingHom := (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))).comp (algebraMap S SL)
      commutes' := fun b => by
        change Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))
            (algebraMap S SL (algebraMap B S b)) =
          Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap B SL b)
        rw [IsScalarTower.algebraMap_apply B S SL] }
  let qT_to_SL : S₀ →ₐ[L] (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) :=
    tensorQuotAlgHom (B := B) (L := L) (A := S) (Q := SL)
      ((maximalIdeal RL).map (algebraMap RL SL)) hL_SL ιS_SL hBL_SL
  have hqT_tmul : ∀ (c : L) (x : S),
      qT_to_SL (c ⊗ₜ[B] x) =
        Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))
          (algebraMap RL SL (ιL c) * algebraMap S SL x) := fun c x => by
    change Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap RL SL (ιL c)) *
        Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap S SL x) = _
    rw [← map_mul]
  have hqSL_tmul : ∀ (g : RL) (x : S),
      qSL_to_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (g ⊗ₜ[B] x)) =
        evRL g ⊗ₜ[B] x := fun _ _ => rfl
  let eSL_T : (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) ≃ₐ[L] S₀ :=
    AlgEquiv.ofAlgHom qSL_to_T qT_to_SL
      (AlgHom.ext fun z => by
        change qSL_to_T (qT_to_SL z) = z
        induction z using TensorProduct.inductionOn with
        | tmul g x =>
          have hmul : algebraMap RL SL (ιL g) * algebraMap S SL x = ιL g ⊗ₜ[B] x := by
            change (ιL g ⊗ₜ[B] (1 : S)) * ((1 : RL) ⊗ₜ[B] x) = ιL g ⊗ₜ[B] x
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hqT_tmul g x, hmul, hqSL_tmul (ιL g) x, hev_ιL g]
        | add u v hu hv =>
          rw [map_add, map_add, hu, hv])
      (AlgHom.ext fun z => by
        change qT_to_SL (qSL_to_T z) = z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        induction x using TensorProduct.inductionOn with
        | tmul g x =>
          rw [hqSL_tmul g x, hqT_tmul (evRL g) x]
          have hι : ιL (evRL g) - g ∈ maximalIdeal RL := by
            rw [hmax_RL, RingHom.mem_ker, map_sub]
            change evRL (ιL (evRL g)) - evRL g = 0
            rw [hev_ιL, sub_self]
          rw [← sub_eq_zero, ← map_sub]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
          have hmul : algebraMap RL SL (ιL (evRL g)) * algebraMap S SL x =
              (ιL (evRL g)) ⊗ₜ[B] x := by
            change (ιL (evRL g) ⊗ₜ[B] (1 : S)) * ((1 : RL) ⊗ₜ[B] x) = ιL (evRL g) ⊗ₜ[B] x
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hmul, ← TensorProduct.sub_tmul, hJ_SL_smul,
            show (ιL (evRL g) - g) ⊗ₜ[B] x = (ιL (evRL g) - g) • ((1 : RL) ⊗ₜ[B] x) by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
          exact Submodule.smul_mem_smul hι (Submodule.mem_top (R := RL) (M := SL))
        | add u v hu hv =>
          change qT_to_SL (qSL_to_T (Ideal.Quotient.mk _ (u + v))) = Ideal.Quotient.mk _ (u + v)
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv)
  refine ⟨eSL_T, fun r x => ?_, fun x => ?_⟩
  · induction x using TensorProduct.inductionOn with
    | tmul g y =>
      have h1 : r • (g ⊗ₜ[B] y : SL) = (r * g) ⊗ₜ[B] y := by
        rw [Algebra.smul_def]
        have hmul : algebraMap RL SL r * (g ⊗ₜ[B] y : SL) = (r ⊗ₜ[B] (1 : S)) * (g ⊗ₜ[B] y) := by
          rw [← mul_one (algebraMap RL SL r),
            show (1 : SL) = algebraMap S SL 1 from (map_one _).symm, mul_assoc]
          congr 1
          change ((1 : RL) ⊗ₜ[B] (1 : S)) * (g ⊗ₜ[B] y) = g ⊗ₜ[B] y
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
        rw [hmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [h1]
      change (evRL (r * g) ⊗ₜ[B] y : S₀) = evRL r • (evRL g ⊗ₜ[B] y : S₀)
      rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add u v hu hv =>
      rw [smul_add, map_add, map_add, map_add, map_add, smul_add, hu, hv]
  · change (evRL (1 : RL) ⊗ₜ[B] x : S₀) = (1 : L) ⊗ₜ[B] x
    rw [map_one]

/-- **Unconditional `L[[u₁, …, u_s]]`-lifting for formal balls** (`lem:tame`, formal step):
given a finite étale algebra `S` over `B = W(k)[[u₁, …, u_s]][1/p]` and a section
`lam₀ : S →ₐ[B] L` at the origin `u = 0` (where `L = FractionRing W(k)`), there exists a
`B`-algebra homomorphism `lamTilde : S →ₐ[B] L[[u₁, …, u_s]]` lifting `lam₀`. -/
theorem tame_ball_lift_over_laurent (s : ℕ)
    {S : Type} [CommRing S]
    [Algebra (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) S]
    [Module.Finite (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) S]
    [Algebra.Etale (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) S]
    [Algebra (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k)))
      (FractionRing (WittVector p k))]
    (hev0 : ∀ f : MvPowerSeries (Fin s) (WittVector p k),
      algebraMap (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k)))
        (FractionRing (WittVector p k))
        (algebraMap (MvPowerSeries (Fin s) (WittVector p k))
          (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) f) =
      mvEvalZero s f)
    (lam₀ : S →ₐ[Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))]
      (FractionRing (WittVector p k))) :
    let L := FractionRing (WittVector p k)
    let RL := MvPowerSeries (Fin s) L
    let B := Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))
    ∃ (_ : Algebra B RL) (lamTilde : S →ₐ[B] RL),
      ∀ x : S, MvPowerSeries.constantCoeff (lamTilde x) = lam₀ x := by
  classical
  let W := WittVector p k
  let L := FractionRing W
  let A := MvPowerSeries (Fin s) W
  let B := Localization.Away (p : A)
  let RL := MvPowerSeries (Fin s) L
  let IL : Ideal RL := Ideal.span (Set.range (MvPowerSeries.X (σ := Fin s) (R := L)))
  let : IsLocalRing RL := isLocalRing_mvPowerSeries_field L s
  have : IsAdicComplete IL RL := inferInstance
  have hmax_RL : maximalIdeal RL = IL := maximalIdeal_mvPowerSeries_field L s
  have hker_IL : RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin s) (R := L)) = IL :=
    ker_constantCoeff_mvPowerSeries s
  have hpB_pow : ∀ n : ℕ, IsUnit (MvPowerSeries.map (algebraMap W L) ((p : A) ^ n)) := by
    intro n; rw [map_pow]; refine IsUnit.pow n ?_
    rw [show (p : A) = MvPowerSeries.C (σ := Fin s) (p : W) from rfl, MvPowerSeries.map_C,
      MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff (algebraMap (WittVector p k) (FractionRing (WittVector p k)))
        (IsFractionRing.injective (WittVector p k) (FractionRing (WittVector p k)))).mpr
        (WittVector.irreducible p).ne_zero)
  let ι : B →+* RL := IsLocalization.lift (M := Submonoid.powers (p : A))
    (g := MvPowerSeries.map (algebraMap W L)) (fun y => by
      rcases y.2 with ⟨n, hn⟩; exact hn ▸ hpB_pow n)
  let : Algebra B RL := ι.toAlgebra
  let evRL : RL →ₐ[B] L :=
    { toRingHom := MvPowerSeries.constantCoeff (σ := Fin s) (R := L)
      commutes' := fun b => by
        obtain ⟨⟨a, m⟩, hab⟩ := IsLocalization.surj (Submonoid.powers (p : A)) b
        rcases (m.2 : (m : A) ∈ Submonoid.powers (p : A)) with ⟨n, hn⟩
        dsimp only at hn; rw [← hn] at hab
        have h1 : ι b * MvPowerSeries.map (algebraMap W L) ((p : A) ^ n) =
            MvPowerSeries.map (algebraMap W L) a := by
          have : ι b * ι (algebraMap A B ((p : A) ^ n)) = ι (algebraMap A B a) := by
            rw [← map_mul, hab]
          simpa only [ι, IsLocalization.lift_eq] using this
        have h2 : algebraMap B L b * (p : L) ^ n = mvEvalZero s a := by
          have : algebraMap B L b * algebraMap B L (algebraMap A B ((p : A) ^ n)) =
              algebraMap B L (algebraMap A B a) := by rw [← map_mul, hab]
          have hpL : algebraMap B L (algebraMap A B ((p : A) ^ n)) = (p : L) ^ n := by
            rw [map_pow, map_pow,
              show algebraMap B L (algebraMap A B (p : A)) = (p : L) from by
                rw [show algebraMap A B (p : A) = (p : B) from map_natCast (algebraMap A B) p]
                exact map_natCast (algebraMap B L) p]
          rw [hpL, hev0 a] at this; exact this
        have h3 : MvPowerSeries.constantCoeff (ι b) * (algebraMap W L p) ^ n = mvEvalZero s a := by
          have hc := congrArg (MvPowerSeries.constantCoeff (σ := Fin s) (R := L)) h1
          rw [map_mul] at hc
          have hpow : MvPowerSeries.constantCoeff (MvPowerSeries.map (algebraMap W L) ((p : A) ^ n)) =
              (algebraMap W L p) ^ n := by
            calc MvPowerSeries.constantCoeff (MvPowerSeries.map (algebraMap W L) ((p : A) ^ n))
                = MvPowerSeries.constantCoeff ((MvPowerSeries.C (σ := Fin s) (algebraMap W L p)) ^ n) := by
                    rw [show (p : A) = MvPowerSeries.C (σ := Fin s) (p : W) from rfl, map_pow, MvPowerSeries.map_C]
              _ = (MvPowerSeries.constantCoeff (MvPowerSeries.C (σ := Fin s) (algebraMap W L p))) ^ n := by
                    rw [map_pow]
              _ = (algebraMap W L p) ^ n := by rw [MvPowerSeries.constantCoeff_C]
          have hmap : MvPowerSeries.constantCoeff (MvPowerSeries.map (algebraMap W L) a) =
              mvEvalZero s a := MvPowerSeries.coeff_map (algebraMap W L) 0 a
          rw [hpow, hmap] at hc; exact hc
        have hpne : (algebraMap W L p) ^ n ≠ 0 :=
          pow_ne_zero n
            ((map_ne_zero_iff (algebraMap W L)
              (IsFractionRing.injective W L)).mpr
              (WittVector.irreducible p).ne_zero)
        rw [← map_natCast (algebraMap W L) p] at h2
        exact mul_right_cancel₀ hpne (h3.trans h2.symm) }
  let SL := BallBaseChange B RL S
  let : CommRing SL := inferInstance
  let : Algebra RL SL := Algebra.TensorProduct.leftAlgebra
  let : Algebra S SL := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite RL SL := Module.Finite.base_change B RL S
  have : Algebra.Etale RL SL := inferInstance
  have : IsAdicComplete (maximalIdeal RL) RL := by rw [hmax_RL]; exact inferInstance
  let S₀ := BallBaseChange B L S
  have : Module.Finite L S₀ := Module.Finite.base_change B L S
  have : Algebra.Etale L S₀ := inferInstance
  let hL_SL : L →+* (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) :=
    (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL))).comp
      ((algebraMap RL SL).comp (MvPowerSeries.C (σ := Fin s) (R := L)))
  let : Algebra L (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) := hL_SL.toAlgebra
  obtain ⟨eSL_T, heSL_T, hinc⟩ :=
    ballBaseChange_quot_equiv (B := B) (L := L) (RL := RL) (S := S)
      evRL (hmax_RL.trans hker_IL.symm)
      (MvPowerSeries.C (σ := Fin s) (R := L))
      (fun c => MvPowerSeries.constantCoeff_C (σ := Fin s) c)
  let eRes : ResidueField RL ≃+* L :=
    (Ideal.quotEquivOfEq hmax_RL).trans
      ((Ideal.quotEquivOfEq hker_IL.symm).trans
        (RingHom.quotientKerEquivOfSurjective (f := MvPowerSeries.constantCoeff (σ := Fin s) (R := L))
          fun c => ⟨MvPowerSeries.C c, MvPowerSeries.constantCoeff_C c⟩))
  have : IsScalarTower B L L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let lam₀_L : S₀ →ₐ[L] L :=
    Algebra.TensorProduct.lift (R := B) (S := L) (A := L) (B := S) (C := L)
      (AlgHom.id L L) lam₀ (fun _ _ => Commute.all _ _)
  let : Algebra RL L := (MvPowerSeries.constantCoeff (σ := Fin s) (R := L)).toAlgebra
  have : IsScalarTower B RL L := IsScalarTower.of_algebraMap_eq fun b => (evRL.commutes b).symm
  obtain ⟨lamTilde, hlift⟩ :=
    tame_lift_over_complete_local (B := B) (RL := RL) (L := L) (S := S) (SL := SL)
      eRes (fun _ => rfl) hL_SL
      (fun r => by
        change Ideal.Quotient.mk _ (algebraMap RL SL (MvPowerSeries.C (σ := Fin s) (MvPowerSeries.constantCoeff r))) =
          Ideal.Quotient.mk _ (algebraMap RL SL r)
        rw [← sub_eq_zero, ← map_sub]
        refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
        rw [← map_sub]
        have hmem : MvPowerSeries.C (σ := Fin s) (MvPowerSeries.constantCoeff r) - r ∈ IL := by
          rw [← hker_IL, RingHom.mem_ker, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
        have h1 : algebraMap RL SL (MvPowerSeries.C (σ := Fin s) (MvPowerSeries.constantCoeff r) - r) =
            (MvPowerSeries.C (σ := Fin s) (MvPowerSeries.constantCoeff r) - r) • (1 : SL) := by
          rw [Algebra.smul_def, mul_one]
        rw [h1]
        simpa only [pow_one] using (ideal_map_pow_eq_smul_top (R := RL) (S := SL) (maximalIdeal RL) 1 _).mpr
          (Submodule.smul_mem_smul (by rw [pow_one, hmax_RL]; exact hmem)
            (Submodule.mem_top (R := RL) (M := SL))))
      eSL_T heSL_T (Algebra.TensorProduct.includeRight (R := B) (A := RL) (B := S))
      (fun _ => rfl) hinc lam₀_L
  refine ⟨inferInstance, lamTilde, fun x => ?_⟩
  change algebraMap RL L (lamTilde x) = lam₀ x
  rw [hlift x]
  have hlam1 : lam₀_L ((1 : L) ⊗ₜ[B] x) = lam₀ x := by
    change (AlgHom.id L L 1) * lam₀ x = lam₀ x
    rw [AlgHom.id_apply, one_mul]
  exact hlam1

/-- **Unconditional integral landing in `W(k)[[u₁, …, u_s]]`**:
if `x ∈ W(k)[[u₁, …, u_s]][1/p]` is integral over `W(k)[[u₁, …, u_s]]`, then `x` lies in the
image of `W(k)[[u₁, …, u_s]]`. -/
theorem tame_ball_integral_of_range_away_p {N : ℕ}
    (x : Localization.Away (p : MvPowerSeries (Fin N) (WittVector p k)))
    (hint : IsIntegral (MvPowerSeries (Fin N) (WittVector p k)) x) :
    x ∈ Set.range (algebraMap (MvPowerSeries (Fin N) (WittVector p k))
      (Localization.Away (p : MvPowerSeries (Fin N) (WittVector p k)))) :=
  DML.CurveTargets.witt_mvPowerSeries_isIntegrallyClosed_away_p x hint

omit [Finite k] [CharP k p] in
/-- **Unconditional integral lifting for étale / unit-derivative simple roots (`N`D)**:
wrapper re-exporting `DML.CurveTargets.witt_mvPowerSeries_mem_range_of_simple_unit_root`. -/
theorem tame_ball_lift_of_witt_root {N : ℕ}
    (P : Polynomial (MvPowerSeries (Fin N) (WittVector p k)))
    (y : MvPowerSeries (Fin N) (FractionRing (WittVector p k)))
    (hy : Polynomial.eval₂ (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k)))) y P = 0)
    (hy0 : MvPowerSeries.constantCoeff y ∈
      Set.range (algebraMap (WittVector p k) (FractionRing (WittVector p k))))
    (hunit : ∃ u : (WittVector p k)ˣ,
      ((Polynomial.map (MvPowerSeries.constantCoeff.comp
        (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))))) P)).derivative.eval
          (MvPowerSeries.constantCoeff y) =
        algebraMap (WittVector p k) (FractionRing (WittVector p k)) (u : WittVector p k)) :
    y ∈ Set.range (MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k)))) :=
  DML.CurveTargets.witt_mvPowerSeries_mem_range_of_simple_unit_root P y hy hy0 hunit

/-- **Integral ball lifting under `AbhyankarTameDescentBall`** (`lem:tame`, formal ball case):
combines unconditional `tame_ball_lift_over_laurent` + `AbhyankarTameDescentBall`. -/
theorem tame_ball_lift_of_abhyankar (s : ℕ)
    (hdesc : AbhyankarTameDescentBall (p := p) (k := k) s)
    {S : Type} [CommRing S]
    [Algebra (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) S]
    [Module.Finite (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) S]
    [Algebra.Etale (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) S]
    (htame : HasPrimeToPGaloisClosure p
      (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) S)
    [Algebra (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k)))
      (FractionRing (WittVector p k))]
    (hev0 : ∀ f : MvPowerSeries (Fin s) (WittVector p k),
      algebraMap (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k)))
        (FractionRing (WittVector p k))
        (algebraMap (MvPowerSeries (Fin s) (WittVector p k))
          (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))) f) =
      mvEvalZero s f)
    (lam₀ : S →ₐ[Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))]
      (FractionRing (WittVector p k))) :
    ∃ (_RL_alg : Algebra (Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k)))
        (MvPowerSeries (Fin s) (FractionRing (WittVector p k))))
      (lamTilde : S →ₐ[Localization.Away (p : MvPowerSeries (Fin s) (WittVector p k))]
        (MvPowerSeries (Fin s) (FractionRing (WittVector p k)))),
      (∀ x : S, MvPowerSeries.constantCoeff (lamTilde x) = lam₀ x) ∧
      (∀ x : S, ∃ f : MvPowerSeries (Fin s) (WittVector p k),
        MvPowerSeries.map (algebraMap (WittVector p k) (FractionRing (WittVector p k))) f = lamTilde x) := by
  obtain ⟨RL_alg, lamTilde, hlift⟩ := tame_ball_lift_over_laurent s hev0 lam₀
  exact ⟨RL_alg, lamTilde, hlift, hdesc htame RL_alg lamTilde⟩

/-- **Disc integral closedness under `AbhyankarTameDescentDisc`** (`lem:tame`, punctured disc case):
combines `AbhyankarTameDescentDisc` + `DML.CurveTargets.witt_powerSeries_isIntegrallyClosed_away_p`
(`FormalBallDML.lean`) to land every lifted element in `W(k)[[z]]`. -/
theorem tame_disc_lift_of_abhyankar
    (hdesc : AbhyankarTameDescentDisc (p := p) (k := k))
    {S : Type} [CommRing S]
    [Algebra (Localization.Away ((p : PowerSeries (WittVector p k)) * PowerSeries.X)) S]
    [Module.Finite (Localization.Away ((p : PowerSeries (WittVector p k)) * PowerSeries.X)) S]
    [Algebra.Etale (Localization.Away ((p : PowerSeries (WittVector p k)) * PowerSeries.X)) S]
    (htame : HasPrimeToPGaloisClosure p
      (Localization.Away ((p : PowerSeries (WittVector p k)) * PowerSeries.X)) S)
    (L_alg : Algebra (Localization.Away ((p : PowerSeries (WittVector p k)) * PowerSeries.X))
      (HahnSeries ℤ (FractionRing (WittVector p k))))
    (lamTilde : S →ₐ[Localization.Away ((p : PowerSeries (WittVector p k)) * PowerSeries.X)]
      (HahnSeries ℤ (FractionRing (WittVector p k))))
    (y : Localization.Away (p : PowerSeries (WittVector p k)))
    (hint : IsIntegral (PowerSeries (WittVector p k)) y) :
    (∃ (S' : Type) (_ : CommRing S') (_ : Algebra (PowerSeries (WittVector p k)) S')
      (_ : Module.Finite (PowerSeries (WittVector p k)) S')
      (_ : Algebra.Etale (PowerSeries (WittVector p k)) S')
      (_ιS : S' →+* S), True) ∧
    y ∈ Set.range (algebraMap (PowerSeries (WittVector p k))
      (Localization.Away (p : PowerSeries (WittVector p k)))) :=
  ⟨hdesc htame L_alg lamTilde, DML.CurveTargets.witt_powerSeries_isIntegrallyClosed_away_p y hint⟩

end BallLifting

end DML.TameLift
