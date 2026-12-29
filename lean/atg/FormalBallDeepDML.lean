import FormalBallDML
import FormalBallDML2
import FormalBallEvalDML
import TameLiftCore
import TameLiftDML
import TameLiftLocal
import TameLiftBall
import CurveChainReductionDML
import PCFSurfaceDML

/-!
# Unconditional Formal-Ball `Deep`-Transfer, 1D-Disc-Eval DML, AP-Exclusion, and Curve-Chain Pipeline

100% unconditional analytic/formal/geometric engines for Theorem 1.7 (`\label{th:L}`, §4 of `main.tex`):
1. `deep_of_formal_ball_lifts`: unconditional `Deep`-transfer for `N`-dimensional formal balls over
   `WittVector p k` via `WittVector.lift` (`main.tex` ll. 941–942, 988–997).
2. `disc_eval_dml_scheme`: unconditional 1D formal disc evaluation at `z = p` → `Visits`
   (`main.tex` ll. 1054–1058).
3. `no_infinite_ap_on_proper_closed_of_dense`: no infinite arithmetic progression `p * n + m`
   (`0 < p`) on a dense orbit with `Often f x Y` lies in a proper closed subset `Y ⊂ X`
   (`main.tex` ll. 1014–1017).
4. `curve_chain_deg_nonincreasing_and_const`: degree monotonicity and eventual constancy along any
   `NormalizedChain π f` under polarization (`main.tex` ll. 1041–1046).
-/

noncomputable section

namespace DML.CurveTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace Filter
open IsLocalRing
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML DML.PCF DML.Stalk DML.Ramification DML.Numeric
private theorem comap_maximalIdeal_eq {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (ψ : R →+* S) [IsLocalHom ψ] :
    (maximalIdeal S).comap ψ = maximalIdeal R := by
  apply le_antisymm
  · intro r hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal] at hr
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu; exact hr (hu.map ψ)
  · intro r hr
    rw [IsLocalRing.mem_maximalIdeal] at hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    intro hu; exact hr (isUnit_of_map_unit ψ r hu)

/-! ### Part 1: Unconditional Formal-Ball, 1D-Disc-Eval, and `Deep`-Transfer DML Engines -/

section FormalDMLContradictions

private lemma finite_quotient_span_p_pow {p : ℕ} {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Finite (ResidueField R)]
    (hp_max : Ideal.span {(p : R)} = maximalIdeal R) (l : ℕ) :
    Finite (R ⧸ Ideal.span {(p : R)} ^ l) := by
  classical
  let Ip : Ideal R := Ideal.span {(p : R)}
  have hmax_fin : Finite (R ⧸ Ip) := by
    have hres_ker : RingHom.ker (IsLocalRing.residue R) = Ip := by
      ext r
      change IsLocalRing.residue R r = 0 ↔ r ∈ Ip
      have hmem : r ∈ Ip ↔ r ∈ maximalIdeal R := by dsimp only [Ip]; rw [hp_max]
      rw [hmem]
      exact IsLocalRing.residue_eq_zero_iff (R := R) (x := r)
    exact Finite.of_equiv (ResidueField R)
      ((Ideal.quotEquivOfEq hres_ker.symm).trans
        (RingHom.quotientKerEquivOfSurjective IsLocalRing.residue_surjective)).symm
  induction l with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]; simp⟩
    exact Finite.of_subsingleton
  | succ l ih =>
    have hle : Ip ^ (l + 1) ≤ Ip ^ l := Ideal.pow_le_pow_right (Nat.le_succ l)
    let q : R ⧸ Ip ^ (l + 1) →+* R ⧸ Ip ^ l := Ideal.Quotient.factor hle
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (Ip ^ l)
    have hS_span : Ideal.span (Set.range (Subtype.val : S → R)) = Ip ^ l := by
      simpa [Set.range_comp] using hS
    let φ : (S → (R ⧸ Ip)) → (R ⧸ Ip ^ (l + 1)) := fun f =>
      Ideal.Quotient.mk (Ip ^ (l + 1))
        (∑ s : S, Classical.choose (Ideal.Quotient.mk_surjective (f s)) * s.1)
    have hker : ∀ a : R ⧸ Ip ^ (l + 1), q a = 0 → a ∈ Set.range φ := by
      intro a ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have ha' : Ideal.Quotient.mk (Ip ^ l) r = 0 := ha
      have hr : r ∈ Ip ^ l := Ideal.Quotient.eq_zero_iff_mem.mp ha'
      rw [← hS_span, Submodule.mem_span_range_iff_exists_fun] at hr
      obtain ⟨c, hc⟩ := hr
      let f : S → (R ⧸ Ip) := fun s => Ideal.Quotient.mk Ip (c s)
      refine ⟨f, ?_⟩
      dsimp only [φ]
      have hmk_eq : Ideal.Quotient.mk (Ip ^ (l + 1))
          (∑ s : S, Classical.choose (Ideal.Quotient.mk_surjective (f s)) * s.1) =
          Ideal.Quotient.mk (Ip ^ (l + 1)) (∑ s : S, c s * s.1) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, map_mul]
        have hspec := Classical.choose_spec (Ideal.Quotient.mk_surjective (I := Ip) (b := f s))
        have hsub : Classical.choose (Ideal.Quotient.mk_surjective (I := Ip) (b := f s)) - c s ∈ Ip := by
          rw [Ideal.Quotient.eq] at hspec; exact hspec
        have hmem : Classical.choose (Ideal.Quotient.mk_surjective (I := Ip) (b := f s)) * s.1 -
            c s * s.1 ∈ Ip ^ (l + 1) := by
          rw [← sub_mul, mul_comm, pow_succ]
          have hs_mem : (s.1 : R) ∈ Ip ^ l := hS ▸ Submodule.subset_span s.2
          exact Submodule.mul_mem_mul hs_mem hsub
        exact (Ideal.Quotient.eq (I := Ip ^ (l + 1))).mpr hmem
      rw [hmk_eq, Ideal.Quotient.eq]
      have hc' : ∑ s : S, c s * s.1 = r := by
        simpa [smul_eq_mul] using hc
      rw [hc', sub_self]
      exact (Ip ^ (l + 1)).zero_mem
    have hker_fin : Finite {a : R ⧸ Ip ^ (l + 1) // q a = 0} :=
      Finite.of_injective (fun a => Classical.choose (hker a.1 a.2))
        (fun a b hab => Subtype.ext (by
          dsimp only at hab
          rw [← Classical.choose_spec (hker a.1 a.2), ← Classical.choose_spec (hker b.1 b.2), hab]))
    have hfib : ∀ b : R ⧸ Ip ^ l, Finite {a : R ⧸ Ip ^ (l + 1) // q a = b} := fun b => by
      by_cases hb : b ∈ Set.range q
      · obtain ⟨b₀, hb₀⟩ := hb
        exact Finite.of_injective
          (fun a : {a : R ⧸ Ip ^ (l + 1) // q a = b} =>
            (⟨a.1 - b₀, by rw [map_sub, a.2, hb₀, sub_self]⟩ : {c : R ⧸ Ip ^ (l + 1) // q c = 0}))
          (fun a₁ a₂ h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
      · have : IsEmpty {a : R ⧸ Ip ^ (l + 1) // q a = b} := ⟨fun ⟨a, ha⟩ => hb ⟨a, ha⟩⟩
        exact inferInstance
    let eSig : (Σ b : R ⧸ Ip ^ l, {a : R ⧸ Ip ^ (l + 1) // q a = b}) ≃ (R ⧸ Ip ^ (l + 1)) :=
      { toFun := fun p => p.2.1
        invFun := fun a => ⟨q a, ⟨a, rfl⟩⟩
        left_inv := fun ⟨b, ⟨a, ha⟩⟩ => by subst ha; rfl
        right_inv := fun _ => rfl }
    exact Finite.of_equiv (Σ b : R ⧸ Ip ^ l, {a : R ⧸ Ip ^ (l + 1) // q a = b}) eSig

private def witt_quotient_equiv_truncated {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] (l : ℕ) :
    (WittVector p k ⧸ Ideal.span {(p : WittVector p k)} ^ l) ≃+* TruncatedWittVector p l k :=
  have : PerfectRing k p := inferInstance
  have hker : RingHom.ker (WittVector.truncate (p := p) (n := l) (R := k)) =
      Ideal.span {(p : WittVector p k)} ^ l := by
    ext x
    rw [WittVector.mem_ker_truncate, Ideal.span_singleton_pow,
      WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
  RingEquiv.ofBijective
    (Ideal.Quotient.lift (Ideal.span {(p : WittVector p k)} ^ l)
      (WittVector.truncate (p := p) (n := l) (R := k))
      (fun x hx => by rw [← RingHom.mem_ker, hker]; exact hx))
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (by
        ext q
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, ← RingHom.mem_ker, hker]
        exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(p : WittVector p k)} ^ l)).symm),
      fun y => by
        obtain ⟨w, hw⟩ := WittVector.truncate_surjective (p := p) (n := l) (R := k) y
        exact ⟨Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ l) w,
          (Ideal.Quotient.lift_mk _ _ _).trans hw⟩⟩

private lemma truncate_witt_quotient_equiv_truncated {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] (l : ℕ)
    (q : WittVector p k ⧸ Ideal.span {(p : WittVector p k)} ^ (l + 1)) :
    TruncatedWittVector.truncate (Nat.le_succ l) (witt_quotient_equiv_truncated (l + 1) q) =
      witt_quotient_equiv_truncated l (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l)) q) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hle : Ideal.span {(p : WittVector p k)} ^ (l + 1) ≤ Ideal.span {(p : WittVector p k)} ^ l :=
    Ideal.pow_le_pow_right (Nat.le_succ l)
  have hfactor :
      Ideal.Quotient.factor hle
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ (l + 1)) w) =
      Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ l) w := by
    rw [Ideal.Quotient.factor_mk]
  rw [hfactor]
  have h1 : witt_quotient_equiv_truncated (l + 1)
      (Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ (l + 1)) w) =
      WittVector.truncate (p := p) (n := l + 1) (R := k) w := rfl
  have h2 : witt_quotient_equiv_truncated l
      (Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ l) w) =
      WittVector.truncate (p := p) (n := l) (R := k) w := rfl
  rw [h1, h2]
  ext i
  change TruncatedWittVector.coeff i
      (WittVector.truncateFun l (TruncatedWittVector.mk p (fun j : Fin (l + 1) =>
        (WittVector.truncate (p := p) (n := l + 1) (R := k) w).coeff j)).out) =
    TruncatedWittVector.coeff i (WittVector.truncate (p := p) (n := l) (R := k) w)
  rw [WittVector.coeff_truncateFun, TruncatedWittVector.coeff_out _ ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
    TruncatedWittVector.coeff_mk, WittVector.coeff_truncate]
  exact (WittVector.coeff_truncate w i).symm

private lemma formal_ball_quotient_equiv {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] {N : ℕ}
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
    (hp_max : Ideal.span {(p : R)} = maximalIdeal R)
    (Φ : R →+* R) (hΦ_p : Φ p = p)
    (lam₀ : R →+* MvPowerSeries (Fin N) (WittVector p k))
    (hlamp : lam₀ p = MvPowerSeries.C (p : WittVector p k))
    (hdiv_l : ∀ (l : ℕ) (s : R),
      (∀ α : Fin N →₀ ℕ, (p : WittVector p k) ^ l ∣ MvPowerSeries.coeff α (lam₀ s)) →
      (p : R) ^ l ∣ s)
    (lam : ℕ → (R →+* MvPowerSeries (Fin N) (WittVector p k)))
    (hlam0 : lam 0 = lam₀)
    (hlift : ∀ j : ℕ, (lam (j + 1)).comp Φ = lam j)
    {d : ℕ} (_hd : 1 ≤ d) :
    let Ip : Ideal R := Ideal.span {(p : R)}
    ∃ e : ∀ m : ℕ, (R ⧸ Ip ^ m) ≃+* (R ⧸ Ip ^ m),
      (∀ (l : ℕ) (r : R), e l (Ideal.Quotient.mk (Ip ^ l) ((Φ ^ d) r)) = Ideal.Quotient.mk (Ip ^ l) r) ∧
      (∀ (l : ℕ) (a : R ⧸ Ip ^ (l + 1)), Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l))
        (e (l + 1) a) =
        e l (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l)) a)) := by
  classical
  let W := WittVector p k
  let Ip : Ideal R := Ideal.span {(p : R)}
  have hp_mem : (p : R) ∈ maximalIdeal R := hp_max ▸ Ideal.subset_span (Set.mem_singleton _)
  have hΦd_p : ∀ m : ℕ, (Φ ^ m) p = p := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (Φ ^ m) (Φ p) = p
      rw [hΦ_p, ih]
  have hlam_add : ∀ a b : ℕ, (lam (a + b)).comp (Φ ^ b) = lam a := fun a b => by
    induction b with
    | zero => ext r; rfl
    | succ b ih =>
      have h1 : (lam (a + (b + 1))).comp (Φ ^ (b + 1)) =
          ((lam (a + b + 1)).comp Φ).comp (Φ ^ b) := by
        rw [show a + (b + 1) = a + b + 1 by omega,
          show Φ ^ (b + 1) = Φ.comp (Φ ^ b) from pow_succ' _ _, RingHom.comp_assoc]
      rw [h1, hlift (a + b), ih]
  let lamd := lam d
  have hcompd : lamd.comp (Φ ^ d) = lam₀ := by
    dsimp only [lamd]; rw [← hlam0]; simpa using hlam_add 0 d
  have hlamdp : lamd (p : R) = MvPowerSeries.C (p : W) := by
    have h1 : lamd ((Φ ^ d) (p : R)) = lam₀ (p : R) :=
      congrFun (congrArg DFunLike.coe hcompd) (p : R)
    rw [hΦd_p d, hlamp] at h1
    exact h1
  let f_q : ∀ m : ℕ, R ⧸ Ip ^ m →+* R ⧸ Ip ^ m := fun m =>
    Ideal.quotientMap (Ip ^ m) (Φ ^ d) (by
      intro r hr
      rw [Ideal.span_singleton_pow] at hr ⊢
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
      refine Ideal.mem_span_singleton.mpr ⟨(Φ ^ d) s, ?_⟩
      rw [map_mul, map_pow, hΦd_p d])
  have hf_inj : ∀ m : ℕ, Function.Injective (f_q m) := fun m => by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h0 : Ideal.Quotient.mk (Ip ^ m) ((Φ ^ d) r) = 0 := by simpa [f_q] using ha
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow] at h0 ⊢
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp h0
    have hlam_pm : lam₀ ((p : R) ^ m) = MvPowerSeries.C ((p : W) ^ m) :=
      calc lam₀ ((p : R) ^ m)
          = lam₀ p ^ m := map_pow lam₀ (p : R) m
        _ = MvPowerSeries.C (p : W) ^ m := congrArg (· ^ m) hlamp
        _ = MvPowerSeries.C ((p : W) ^ m) := (map_pow MvPowerSeries.C (p : W) m).symm
    have hlam_r : lam₀ r = MvPowerSeries.C ((p : W) ^ m) * lamd s := by
      have h1 : lamd ((Φ ^ d) r) = lam₀ r := congrFun (congrArg DFunLike.coe hcompd) r
      have h1pm : lamd ((p : R) ^ m) = lam₀ ((p : R) ^ m) :=
        (congrArg lamd ((map_pow (Φ ^ d) (p : R) m).trans
          (congrArg (· ^ m) (hΦd_p d))).symm).trans
          (congrFun (congrArg DFunLike.coe hcompd) ((p : R) ^ m))
      calc lam₀ r = lamd ((Φ ^ d) r) := h1.symm
        _ = lamd ((p : R) ^ m * s) := congrArg lamd hs
        _ = lamd ((p : R) ^ m) * lamd s := map_mul lamd _ _
        _ = lam₀ ((p : R) ^ m) * lamd s := congrArg (· * lamd s) h1pm
        _ = MvPowerSeries.C ((p : W) ^ m) * lamd s := congrArg (· * lamd s) hlam_pm
    have hcoeff : ∀ α : Fin N →₀ ℕ, (p : W) ^ m ∣ MvPowerSeries.coeff α (lam₀ r) := fun α => by
      rw [hlam_r, MvPowerSeries.coeff_C_mul]
      exact dvd_mul_right _ _
    obtain ⟨r', hr'⟩ := hdiv_l m r hcoeff
    exact Ideal.mem_span_singleton.mpr ⟨r', by rw [hr', mul_comm]⟩
  have hfin : ∀ m : ℕ, Finite (R ⧸ Ip ^ m) := fun m => finite_quotient_span_p_pow hp_max m
  let e : ∀ m : ℕ, (R ⧸ Ip ^ m) ≃+* (R ⧸ Ip ^ m) := fun m =>
    (RingEquiv.ofBijective (f_q m) ((Finite.injective_iff_bijective).mp (hf_inj m))).symm
  refine ⟨e, fun l r => ?_, fun l a => ?_⟩
  · exact (e l).apply_symm_apply (Ideal.Quotient.mk (Ip ^ l) r)
  · have hfactor_mk : ∀ (m : ℕ) (r : R),
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
          (Ideal.Quotient.mk (Ip ^ (m + 1)) r) = Ideal.Quotient.mk (Ip ^ m) r := fun _ _ => rfl
    have hqmap_mk : ∀ (m : ℕ) (r : R),
        f_q m (Ideal.Quotient.mk (Ip ^ m) r) = Ideal.Quotient.mk (Ip ^ m) ((Φ ^ d) r) :=
      fun _ _ => rfl
    have hcomm_f : ∀ (m : ℕ) (r : R),
        f_q m (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
          (Ideal.Quotient.mk (Ip ^ (m + 1)) r)) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
          (f_q (m + 1) (Ideal.Quotient.mk (Ip ^ (m + 1)) r)) := fun m r => by
      rw [hfactor_mk m r, hqmap_mk m r, hqmap_mk (m + 1) r, hfactor_mk m ((Φ ^ d) r)]
    have hf_comm : f_q l (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l)) (e (l + 1) a)) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l))
          (f_q (l + 1) (e (l + 1) a)) := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e (l + 1) a)
      rw [← hr]
      exact hcomm_f l r
    apply hf_inj l
    rw [hf_comm, show f_q (l + 1) (e (l + 1) a) = a from (e (l + 1)).symm_apply_apply a]
    exact ((e l).symm_apply_apply (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l)) a)).symm

/-- **Unconditional `Deep`-transfer for formal balls (`main.tex` ll. 941–942, 988–997)**:
given a local Noetherian ring `R` with finite residue field, `Ideal.span {p} = maximalIdeal R`,
`Φ : R →+* R` preserving `p`, and an `N`-dimensional formal ball `lam : ℕ → (R →+* MvPowerSeries (Fin N) W(k))`
with `lam 0 = lam₀`, compatible local lifts `(lam (j + 1)).comp Φ = lam j`, and `lam₀` reflecting
`p^l`-divisibility, **EVERY** local ring homomorphism `x : R →+* W(k)` satisfies `DML.Stalk.Deep Φ x`. -/
theorem deep_of_formal_ball_lifts {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] {N : ℕ}
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
    (hp_max : Ideal.span {(p : R)} = maximalIdeal R)
    (Φ : R →+* R) (hΦ_p : Φ p = p)
    (lam₀ : R →+* MvPowerSeries (Fin N) (WittVector p k)) [IsLocalHom lam₀]
    (hlamp : lam₀ p = MvPowerSeries.C (p : WittVector p k))
    (hdiv_l : ∀ (l : ℕ) (s : R),
      (∀ α : Fin N →₀ ℕ, (p : WittVector p k) ^ l ∣ MvPowerSeries.coeff α (lam₀ s)) →
      (p : R) ^ l ∣ s)
    (lam : ℕ → (R →+* MvPowerSeries (Fin N) (WittVector p k)))
    (hlam0 : lam 0 = lam₀)
    (hlift : ∀ j : ℕ, (lam (j + 1)).comp Φ = lam j)
    (x : R →+* WittVector p k) [IsLocalHom x] :
    DML.Stalk.Deep Φ x := by
  classical
  let W := WittVector p k
  let Ip : Ideal R := Ideal.span {(p : R)}
  let Ipw : Ideal W := Ideal.span {(p : W)}
  have hp_mem : (p : R) ∈ maximalIdeal R := hp_max ▸ Ideal.subset_span (Set.mem_singleton _)
  intro d
  have hΦ_bij := formal_ball_quotient_equiv hp_max Φ hΦ_p lam₀ hlamp hdiv_l lam hlam0 hlift (d := d)
  have hx_ip : ∀ l : ℕ, Ip ^ l ≤ (Ipw ^ l).comap x := fun l => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_comap]
    change x ((p : R) ^ l) ∈ Ideal.span {(p : W) ^ l}
    rw [map_pow, ← Ideal.span_singleton_pow]
    have hxp : x p ∈ Ipw := by
      show x p ∈ Ideal.span {(p : W)}
      exact Ideal.subset_span (by simp)
    exact Ideal.pow_mem_pow hxp l
  let xq : ∀ l : ℕ, R ⧸ Ip ^ l →+* W ⧸ Ipw ^ l := fun l =>
    Ideal.quotientMap (Ipw ^ l) x (hx_ip l)
  let yq : ∀ l : ℕ, R ⧸ Ip ^ l →+* W ⧸ Ipw ^ l := fun l =>
    if hd : d = 0 then xq l
    else (xq l).comp (Classical.choose (hΦ_bij (Nat.pos_of_ne_zero hd)) l).toRingHom
  have hyq_comp : ∀ l (r : R),
      yq l (Ideal.Quotient.mk (Ip ^ l) ((Φ ^ d) r)) = Ideal.Quotient.mk (Ipw ^ l) (x r) := fun l r => by
    dsimp only [yq]
    split_ifs with hd
    · subst hd; simp [xq]
    · change xq l (Classical.choose (hΦ_bij (Nat.pos_of_ne_zero hd)) l
        (Ideal.Quotient.mk (Ip ^ l) ((Φ ^ d) r))) = _
      rw [(Classical.choose_spec (hΦ_bij (Nat.pos_of_ne_zero hd))).1 l r]
      rfl
  let g : ∀ l : ℕ, R →+* TruncatedWittVector p l k := fun l =>
    (witt_quotient_equiv_truncated l).toRingHom.comp (yq l |>.comp (Ideal.Quotient.mk (Ip ^ l)))
  have hg_step : ∀ (l : ℕ) (r : R),
      TruncatedWittVector.truncate (Nat.le_succ l) (g (l + 1) r) = g l r := fun l r => by
    change TruncatedWittVector.truncate (Nat.le_succ l)
        (witt_quotient_equiv_truncated (l + 1) (yq (l + 1) (Ideal.Quotient.mk (Ip ^ (l + 1)) r))) =
      (witt_quotient_equiv_truncated l) (yq l (Ideal.Quotient.mk (Ip ^ l) r))
    rw [truncate_witt_quotient_equiv_truncated]
    congr 1
    have hxq_comm : ∀ z : R ⧸ Ip ^ (l + 1),
        xq l (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Ip ^ (l + 1) ≤ Ip ^ l) z) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Ipw ^ (l + 1) ≤ Ipw ^ l)
          (xq (l + 1) z) := fun z => by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
      change xq l (Ideal.Quotient.mk (Ip ^ l) u) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Ipw ^ (l + 1) ≤ Ipw ^ l)
          (Ideal.Quotient.mk (Ipw ^ (l + 1)) (x u))
      rw [Ideal.Quotient.factor_mk]
      rfl
    dsimp only [yq]
    split_ifs with hd
    · subst hd
      exact hxq_comm (Ideal.Quotient.mk (Ip ^ (l + 1)) r)
    · change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Ipw ^ (l + 1) ≤ Ipw ^ l)
          (xq (l + 1) (Classical.choose (hΦ_bij (Nat.pos_of_ne_zero hd)) (l + 1)
            (Ideal.Quotient.mk (Ip ^ (l + 1)) r))) =
        xq l (Classical.choose (hΦ_bij (Nat.pos_of_ne_zero hd)) l
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l))
            (Ideal.Quotient.mk (Ip ^ (l + 1)) r)))
      rw [← hxq_comm]
      exact congrArg (xq l) ((Classical.choose_spec (hΦ_bij (Nat.pos_of_ne_zero hd))).2 l
        (Ideal.Quotient.mk (Ip ^ (l + 1)) r))
  have hg_compat : ∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂),
      (TruncatedWittVector.truncate hk).comp (g k₂) = g k₁ := by
    intro k₁ k₂ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      ext r
      rw [RingHom.comp_apply, TruncatedWittVector.coeff_truncate]
      rfl
    | succ m ih =>
      ext r
      rw [RingHom.comp_apply]
      have h1 : TruncatedWittVector.truncate (p := p) (R := k) (show k₁ ≤ k₁ + (m + 1) by omega) =
          (TruncatedWittVector.truncate (show k₁ ≤ k₁ + m by omega)).comp
            (TruncatedWittVector.truncate (Nat.le_succ (k₁ + m))) :=
        (TruncatedWittVector.truncate_comp (p := p) (R := k) _ _).symm
      have hstep : TruncatedWittVector.truncate (p := p) (R := k)
          (show k₁ ≤ k₁ + (m + 1) by omega) (g (k₁ + (m + 1)) r) = g k₁ r := by
        have hih := congrFun (congrArg DFunLike.coe (ih (by omega))) r
        rw [RingHom.comp_apply] at hih
        have hst : TruncatedWittVector.truncate (p := p) (R := k)
            (Nat.le_succ (k₁ + m)) (g (k₁ + (m + 1)) r) = g (k₁ + m) r := hg_step (k₁ + m) r
        have h1r := congrFun (congrArg DFunLike.coe h1) (g (k₁ + (m + 1)) r)
        rw [RingHom.comp_apply] at h1r
        exact h1r.trans ((congrArg _ hst).trans hih)
      rw [hstep]
  let y : R →+* W := WittVector.lift g hg_compat
  refine ⟨y, ⟨fun r hr => ?_⟩, ?_⟩
  · by_contra hnot
    have hr_mem : r ∈ Ip := by
      show r ∈ Ideal.span {(p : R)}
      rw [hp_max]; exact (IsLocalRing.mem_maximalIdeal _).mpr hnot
    have hmk0 : Ideal.Quotient.mk (Ip ^ 1) r = 0 := by
      rw [pow_one, Ideal.Quotient.eq_zero_iff_mem]; exact hr_mem
    have hg1 : g 1 r = 0 := by
      change (witt_quotient_equiv_truncated 1) (yq 1 (Ideal.Quotient.mk (Ip ^ 1) r)) = 0
      rw [hmk0, map_zero, map_zero]
    have htr1 : WittVector.truncate 1 (y r) = 0 := by
      rw [WittVector.truncate_lift]; exact hg1
    have hc0 : (y r).coeff 0 = 0 := by
      have h1 := congrArg (fun v : TruncatedWittVector p 1 k => v.coeff ⟨0, Nat.zero_lt_one⟩) htr1
      simpa [WittVector.coeff_truncate] using h1
    have hcc_ne : WittVector.constantCoeff (y r) ≠ 0 := by
      obtain ⟨u, hu⟩ := hr
      have h1 : WittVector.constantCoeff (y r) = WittVector.constantCoeff (u : W) :=
        congrArg WittVector.constantCoeff hu.symm
      change (y r).coeff 0 = (u : W).coeff 0 at h1
      intro h0
      have hu0 : (u⁻¹ : Wˣ).val.coeff 0 * (u : W).coeff 0 = 1 := by
        have hmul : (u⁻¹ : Wˣ).val * (u : W) = 1 := Units.inv_mul u
        change WittVector.constantCoeff (u⁻¹ : Wˣ).val * WittVector.constantCoeff (u : W) = 1
        rw [← map_mul, Units.inv_mul, map_one]
      rw [← h1] at hu0
      change (y r).coeff 0 = 0 at h0
      rw [h0, mul_zero] at hu0
      exact zero_ne_one hu0
    exact hcc_ne hc0
  · apply RingHom.ext
    intro r
    change y ((Φ ^ d) r) = x r
    ext i
    have htr : WittVector.truncate (i + 1) (y ((Φ ^ d) r)) = WittVector.truncate (i + 1) (x r) := by
      have hlift_y : WittVector.truncate (i + 1) (y ((Φ ^ d) r)) = g (i + 1) ((Φ ^ d) r) :=
        WittVector.truncate_liftFun (p := p) (R := k) (f := g) (n := i + 1)
          hg_compat ((Φ ^ d) r)
      rw [hlift_y]
      change (witt_quotient_equiv_truncated (i + 1))
          (yq (i + 1) (Ideal.Quotient.mk (Ip ^ (i + 1)) ((Φ ^ d) r))) =
        (witt_quotient_equiv_truncated (i + 1)) (Ideal.Quotient.mk (Ipw ^ (i + 1)) (x r))
      congr 1
      exact hyq_comp (i + 1) r
    exact congrArg (fun v : TruncatedWittVector p (i + 1) k => v.coeff ⟨i, Nat.lt_succ_self i⟩) htr

/-- **Unconditional 1D formal disc evaluation at `z = p` → `Visits` (`main.tex` ll. 1054–1058)**:
evaluating a 1D formal disc `lam₀` with compatible local lifts `lam_j ∘ Φ^j = lam₀` at `z = p`
in the `(p)`-adic topology on `W(k)` yields a `W(k)`-point `y₀` with arbitrarily deep
`W(k)`-preimages centered at `z` and `evM (lam₀ g) ≠ 0`, which visits EVERY closed target `T`. -/
theorem disc_eval_dml_scheme {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
    (hp : 2 < p) {X : Scheme.{0}} [IsLocallyNoetherian X] {z : X}
    (F : X ⟶ X) (Φ : X.Os z →+* X.Os z) [IsLocalHom Φ]
    (hΦ : Sp.map Φ ≫ germ z = germ z ≫ F)
    (lam₀ : X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)) [IsLocalHom lam₀]
    (lamj : ℕ → (X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)))
    (hlamj_loc : ∀ j : ℕ, 1 ≤ j → IsLocalHom (lamj j))
    (hlift : ∀ j : ℕ, 1 ≤ j → (lamj j).comp (Φ ^ j) = lam₀)
    (g : X.Os z) (h b : ℕ) (u : MvPowerSeries (Fin 1) (WittVector p k)) (hu : IsUnit u)
    (himg : lam₀ g = (MvPowerSeries.C (p : WittVector p k)) ^ h * (MvPowerSeries.X 0) ^ b * u) :
    let W := WittVector p k
    ∃ (evM : MvPowerSeries (Fin 1) W →+* W),
      (∀ r : W, evM (MvPowerSeries.C r) = r) ∧
      evM (MvPowerSeries.X 0) = (p : W) ∧
      evM (lam₀ g) = (p : W) ^ (h + b) * evM u ∧
      evM (lam₀ g) ≠ 0 ∧
      let y₀ : Sp W ⟶ X := Sp.map (evM.comp lam₀) ≫ germ z
      let η : PrimeSpectrum W := ⟨⊥, Ideal.isPrime_bot⟩
      (∀ j : ℕ, 1 ≤ j → ∃ yj : Sp W ⟶ X, yj (closedPoint W) = z ∧ yj ≫ morphismIterate F j = y₀) ∧
      (∀ T : Set X, IsClosed T → Visits F (y₀ η) T) := by
  intro W
  obtain ⟨evM, hevC, hevX, hpre, hev_g, hne⟩ :=
    disc_eval_deep_witt_point_witt F Φ hΦ lam₀ lamj hlamj_loc hlift g h b u hu himg
  refine ⟨evM, hevC, hevX, hev_g, hne, hpre, ?_⟩
  dsimp only
  intro T hT
  let x₀ : X.Os z →+* W := evM.comp lam₀
  have hcenter : ∀ (ψ : X.Os z →+* W), IsLocalHom ψ →
      (Sp.map ψ ≫ germ z) (closedPoint W) = z := fun ψ _ => by
    change germ z (Sp.map ψ (closedPoint W)) = z
    have hcl : Sp.map ψ (closedPoint W) = closedPoint (X.Os z) :=
      PrimeSpectrum.ext (comap_maximalIdeal_eq ψ)
    rw [hcl, germ_closed]
  have : IsLocalHom evM := isLocalHom_disc_eval_at_p evM hevC (by
    rw [hevX, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)]
    exact Ideal.subset_span (Set.mem_singleton (p : W)))
  have hx₀_loc : IsLocalHom x₀ := RingHom.isLocalHom_comp _ _
  have hfix : F ((Sp.map x₀ ≫ germ z) (closedPoint W)) = (Sp.map x₀ ≫ germ z) (closedPoint W) := by
    obtain ⟨y1, hy1_cl, hy1_comp⟩ := hpre 1 le_rfl
    have h1 : morphismIterate F 1 = F := rfl
    rw [h1] at hy1_comp
    have hy1_cl' : y1 (closedPoint W) = z := hy1_cl
    have hy1_comp' : y1 ≫ F = Sp.map x₀ ≫ germ z := hy1_comp
    have happ : (y1 ≫ F) (closedPoint W) = (Sp.map x₀ ≫ germ z) (closedPoint W) :=
      congrArg (fun m : Sp W ⟶ X => m (closedPoint W)) hy1_comp'
    have hcomp_pt : (y1 ≫ F) (closedPoint W) = F (y1 (closedPoint W)) :=
      Scheme.Hom.comp_apply y1 F (closedPoint W)
    have hFz : F z = z :=
      (((congrArg F hy1_cl').symm.trans hcomp_pt.symm).trans happ).trans (hcenter x₀ hx₀_loc)
    rw [hcenter x₀ hx₀_loc, hFz]
  have hback : DML.Stalk.HasPredecessors F (Sp.map x₀ ≫ germ z) := fun d => by
    cases d with
    | zero => exact ⟨Sp.map x₀ ≫ germ z, rfl, by simp [morphismIterate]⟩
    | succ j =>
      obtain ⟨yj, hyj_cl, hyj_comp⟩ := hpre (j + 1) (Nat.succ_pos j)
      refine ⟨yj, ?_, hyj_comp⟩
      rw [hyj_cl]
      exact (hcenter x₀ hx₀_loc).symm
  have : Finite (ResidueField W) := by
    let πW : W →+* k := WittVector.constantCoeff
    have : IsLocalHom πW := ⟨fun a ha => WittVector.isUnit_of_coeff_zero_ne_zero a ha.ne_zero⟩
    exact Finite.of_injective _ (ResidueField.lift πW).injective
  exact DML.Stalk.return_dml hp (d := 1)
    (by rw [pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
          (WittVector.irreducible p)])
    (DML.witt_separates p k) F (Sp.map x₀ ≫ germ z) hfix hback ⟨⊥, Ideal.isPrime_bot⟩ rfl T hT

end FormalDMLContradictions

/-! ### Part 2: Unconditional Orbit-Density, AP-Exclusion, and Curve-Chain Degree Propagation -/

section CurveChainPipeline

private theorem closure_image_eq_of_isClosedMap' {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {g : α → β} (hcont : Continuous g) (hg : IsClosedMap g) (s : Set α) :
    closure (g '' s) = g '' closure s :=
  Set.Subset.antisymm
    (closure_minimal (Set.image_mono subset_closure) (hg _ isClosed_closure))
    (Set.image_subset_iff.mpr (closure_minimal (Set.image_subset_iff.mp subset_closure)
      (isClosed_closure.preimage hcont)))

private theorem finite_union_proper_closed_ne_univ {X : Scheme.{0}} [IrreducibleSpace X]
    (F : Finset ℕ) (T : ℕ → Set X) (hcl : ∀ s ∈ F, IsClosed (T s))
    (hne : ∀ s ∈ F, T s ≠ univ) :
    (⋃ s ∈ F, T s) ≠ univ := by
  have hirr : IsIrreducible (univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have hne_open : ∀ (G : Finset ℕ) (U : ℕ → Set X), (∀ s ∈ G, IsOpen (U s)) →
      (∀ s ∈ G, (U s : Set X).Nonempty) → (⋂ s ∈ G, U s).Nonempty := by
    intro G
    classical
    induction G using Finset.induction_on with
    | empty =>
      intro U _ _
      obtain ⟨z, _⟩ := hirr.1
      exact ⟨z, by simp⟩
    | @insert a G ha ih =>
      intro U hopen hne'
      have h1 : (univ ∩ U a).Nonempty := by
        obtain ⟨z, hz⟩ := hne' a (Finset.mem_insert_self a G)
        exact ⟨z, mem_univ z, hz⟩
      have h2 := ih U (fun s hs => hopen s (Finset.mem_insert_of_mem hs))
        (fun s hs => hne' s (Finset.mem_insert_of_mem hs))
      have hG_open : IsOpen (⋂ s ∈ G, U s) := by
        by_cases hG : G.Nonempty
        · exact isOpen_biInter_finset fun s hs => hopen s (Finset.mem_insert_of_mem hs)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hG]; simp [isOpen_univ]
      have h2' : (univ ∩ ⋂ s ∈ G, U s).Nonempty := by
        obtain ⟨z, hz⟩ := h2
        exact ⟨z, mem_univ z, hz⟩
      obtain ⟨z, _, hza, hzG⟩ := hirr.2 (U a) (⋂ s ∈ G, U s) (hopen a (Finset.mem_insert_self a G))
        hG_open h1 h2'
      exact ⟨z, mem_iInter₂.mpr fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact hza
        · exact mem_iInter₂.mp hzG s hs'⟩
  intro huniv
  obtain ⟨z, hz⟩ := hne_open F (fun s => (T s)ᶜ)
    (fun s hs => (hcl s hs).isOpen_compl)
    (fun s hs => Set.nonempty_compl.mpr (hne s hs))
  obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp (huniv.symm ▸ mem_univ z)
  exact (mem_iInter₂.mp hz s hs) hzs

/-- A dense forward orbit of a proper dominant endomorphism of an integral Noetherian scheme
cannot have an infinite arithmetic progression `p * n + m` (`0 < p`) inside a proper closed subset
`Y ⊂ X` when `Y` is visited infinitely often (`main.tex` ll. 1014–1017). -/
theorem no_infinite_ap_on_proper_closed_of_dense {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ X) [IsProper f] [IsDominant f] {x : X}
    (hdense : closure (Set.range (fun k : ℕ => (⇑f)^[k] x)) = univ)
    {Y : Set X} (hY : IsClosed Y) (hY_ne : Y ≠ univ) (hoften : Often f x Y) :
    ¬ PeriodicTail (fun n : ℕ => (⇑f)^[n] x ∈ Y) := by
  rintro ⟨p, hp, hev⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  obtain ⟨r, hr_ge, hr_mem⟩ := frequently_atTop.mp hoften N₀
  have hap_in_Y : ∀ q : ℕ, (⇑f)^[r + q * p] x ∈ Y := fun q => by
    induction q with
    | zero => simpa using hr_mem
    | succ q ih =>
      have hge : N₀ ≤ r + q * p := by omega
      have hstep := (hN₀ (r + q * p) hge).mpr ih
      have hidx : r + (q + 1) * p = r + q * p + p := by ring
      rwa [hidx]
  have hpt : ∀ (a : ℕ) (u : X), (morphismIterate f a) u = (⇑f)^[a] u := fun a => by
    induction a with
    | zero => intro u; rfl
    | succ a iha =>
      intro u
      change (morphismIterate f a ≫ f) u = (⇑f)^[a + 1] u
      rw [Scheme.Hom.comp_apply, iha, Function.iterate_succ_apply']
  let W : Set X := closure (Set.range (fun q : ℕ => (⇑f)^[r + q * p] x))
  have hW_closed : IsClosed W := isClosed_closure
  have hW_sub : W ⊆ Y := closure_minimal (Set.range_subset_iff.mpr hap_in_Y) hY
  have hW_ne : W ≠ univ := fun huniv => hY_ne (Subset.antisymm (subset_univ _) (huniv ▸ hW_sub))
  have hfpW_sub : (⇑f)^[p] '' W ⊆ W := by
    obtain ⟨hprop_p, _, _⟩ := iterate_isProper_and_isDominant f p
    have hfn : (⇑f)^[p] = (⇑(morphismIterate f p)) := by funext z; exact (hpt p z).symm
    rw [hfn]
    have hcl := closure_image_eq_of_isClosedMap' (morphismIterate f p).continuous
      (morphismIterate f p).isClosedMap (Set.range (fun q : ℕ => (⇑f)^[r + q * p] x))
    change (⇑(morphismIterate f p)) '' W ⊆ W
    rw [← hcl]
    apply closure_minimal _ hW_closed
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine subset_closure ⟨q + 1, ?_⟩
    dsimp only
    rw [hpt p, ← Function.iterate_add_apply]
    congr 1; ring
  let B : Set X := ⋃ s ∈ Finset.range p, (morphismIterate f s) '' W
  have hB_closed : IsClosed B :=
    (Finset.range p).finite_toSet.isClosed_biUnion fun s _ => by
      obtain ⟨hprop_s, _, _⟩ := iterate_isProper_and_isDominant f s
      exact (morphismIterate f s).isClosedMap _ hW_closed
  have hB_sub_proper : ∀ s ∈ Finset.range p, (morphismIterate f s) '' W ≠ univ := fun s hs hs_univ => by
    have hslt : s < p := Finset.mem_range.mp hs
    have hcomp : (⇑f)^[p - s] '' ((morphismIterate f s) '' W) = (⇑f)^[p] '' W := by
      rw [← Set.image_comp]
      have hfn : (⇑f)^[p - s] ∘ (⇑(morphismIterate f s)) = (⇑f)^[p] := by
        funext z
        change (⇑f)^[p - s] ((morphismIterate f s) z) = (⇑f)^[p] z
        rw [hpt s z, ← Function.iterate_add_apply, Nat.sub_add_cancel hslt.le]
      rw [hfn]
    have hsurj_ps : Function.Surjective (⇑f)^[p - s] := by
      obtain ⟨_, _, hsurj_ps'⟩ := iterate_isProper_and_isDominant f (p - s)
      exact fun z =>
        let ⟨w, hw⟩ := hsurj_ps'.surj z
        ⟨w, (hpt (p - s) w).symm.trans hw⟩
    have hW_sub_univ : univ ⊆ W := by
      have h1 : univ = (⇑f)^[p - s] '' univ := (Set.image_univ_of_surjective hsurj_ps).symm
      rw [h1, ← hs_univ, hcomp]
      exact hfpW_sub
    exact hW_ne (Subset.antisymm (subset_univ _) hW_sub_univ)
  have hB_ne : B ≠ univ :=
    finite_union_proper_closed_ne_univ (Finset.range p) (fun s => (morphismIterate f s) '' W)
      (fun s _ => by
        obtain ⟨hprop_s, _, _⟩ := iterate_isProper_and_isDominant f s
        exact (morphismIterate f s).isClosedMap _ hW_closed) hB_sub_proper
  have hB_inv : ∀ z : X, z ∈ B → ∀ k : ℕ, (⇑f)^[k] z ∈ B := by
    intro z hz k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨s, hs, hzk⟩ := mem_iUnion₂.mp ih
      obtain ⟨w, hw, hsw⟩ := hzk
      have hslt : s < p := Finset.mem_range.mp hs
      by_cases hlast : s + 1 < p
      · refine mem_iUnion₂.mpr ⟨s + 1, Finset.mem_range.mpr hlast,
          show f ((⇑f)^[k] z) ∈ (morphismIterate f (s + 1)) '' W from ⟨w, hw, ?_⟩⟩
        change (morphismIterate f s ≫ f) w = f ((⇑f)^[k] z)
        rw [Scheme.Hom.comp_apply, hsw]
      · have hs_eq : s + 1 = p := by omega
        have hfpw : (⇑f)^[p] w ∈ W := hfpW_sub (mem_image_of_mem (⇑f)^[p] hw)
        refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hp,
          show f ((⇑f)^[k] z) ∈ (morphismIterate f 0) '' W from ⟨(⇑f)^[p] w, hfpw, ?_⟩⟩
        change (⇑f)^[p] w = f ((⇑f)^[k] z)
        rw [← hsw, hpt s w, ← Function.iterate_succ_apply' f s w, Nat.succ_eq_add_one, hs_eq]
  exact dense_orbit_disjoint_forward_invariant f hdense hB_closed hB_ne hB_inv r
    (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hp,
      show (⇑f)^[r] x ∈ (morphismIterate f 0) '' W from ⟨(⇑f)^[r] x, subset_closure ⟨0, by simp⟩, rfl⟩⟩)

/-- Along any `NormalizedChain π f` for a polarized endomorphism `(f, H, d)`, if
`coverDegree (c.step i) ≤ d` for all `i` then `c.deg H` is monotonically nonincreasing, and if
`coverDegree (c.step i) = d` eventually then `c.deg H` is eventually constant
(`main.tex` ll. 1041–1046). -/
theorem curve_chain_deg_nonincreasing_and_const {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hp : (f.lineMap H).Isomorphic (H ^ d)) (c : NormalizedChain π f) :
    ((∀ i : ℕ, coverDegree (c.step i) ≤ d) → ∀ i : ℕ, c.deg H (i + 1) ≤ c.deg H i) ∧
    ((∀ᶠ i in atTop, coverDegree (c.step i) = d) →
      ∃ N₀ : ℕ, ∀ i : ℕ, N₀ ≤ i → c.deg H i = c.deg H N₀) :=
  ⟨chain_deg_mono_of_coverDegree_le c hf ha hd hp,
    chain_deg_eventually_const_of_coverDegree_eq c hf ha hd hp⟩

end CurveChainPipeline


end DML.CurveTargets
