import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.RationalRoot
import OAI.Algebra.LocalRing.HenselianLifting
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
import OAI.NumberTheory.PadicHodge.PeriodInvariants.FiniteProductTrace

/-!
# Tame Monodromy, 2D Zariski–Nagata Purity, and Henselian Finite Étale Splitting

Pure commutative-algebra core of `lem:tame` (absolute Abhyankar lemma):
1. `prime_not_dvd_tree_aut`: monodromy of a bounded-branching inverse tree has order prime to `p`.
2. `etale_of_unramified_height_one_dim_two` & `etale_of_unramified_height_one_local_dim_two`:
   2-dimensional Zariski–Nagata purity for a finite normal domain over a regular domain of
   Krull dimension `≤ 2` unramified at all height-1 primes.
3. `fet_equiv_residue`: finite étale algebras over a complete Noetherian local ring whose special
   fiber splits are isomorphic to `Fin n → R`.
-/

noncomputable section

namespace DML.Tame

open IsLocalRing
open scoped TensorProduct

/-! ### Part 1: Prime-to-`p` order of bounded-branching inverse-tree automorphism groups -/

/-- A prime `p` does not divide `m!` when `m < p`. -/
theorem prime_not_dvd_factorial_of_lt {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero =>
    rw [Nat.factorial_zero]
    exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have hle := Nat.le_of_dvd (Nat.succ_pos m) h1
      omega
    · exact ih (Nat.lt_of_succ_lt hm) h2

/-- A prime `p` does not divide the order of `Perm α` when `Nat.card α < p`. -/
theorem prime_not_dvd_card_perm {p : ℕ} {α : Type*} [Finite α]
    (hp : p.Prime) (hcard : Nat.card α < p) :
    ¬ p ∣ Nat.card (Equiv.Perm α) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact prime_not_dvd_factorial_of_lt hp hcard

/-- A prime `p` does not divide the order of a finite product of symmetric groups
with each factor of size at most `δ < p`. -/
theorem prime_not_dvd_card_pi_perm {p δ : ℕ} {ι : Type*} [Finite ι]
    (α : ι → Type*) [∀ i, Finite (α i)]
    (hp : p.Prime) (hδ : δ < p) (hle : ∀ i, Nat.card (α i) ≤ δ) :
    ¬ p ∣ Nat.card (∀ i, Equiv.Perm (α i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  intro hdvd
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  obtain ⟨i, _, hi⟩ := hdvd
  have hi' : p ∣ (Nat.card (α i)).factorial := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_perm]
    exact hi
  exact prime_not_dvd_factorial_of_lt hp (lt_of_le_of_lt (hle i) hδ) hi'

/-- **Theorem 1 (`prime_not_dvd_tree_aut`)**:
Let a finite group `G` act faithfully on a type `α` commuting with a map `f : α → α`.
Suppose there is a finite `G`-invariant filtration `S : ℕ → Finset α` covering `α`
with `S 0 = ∅`, `S k ⊆ S (k + 1)` for `k ≤ n`, such that for each `k < n` and `x ∈ S (k + 1)`,
`f x ∈ S k`, and the fiber of `f` over `x ∈ S k` in `S (k + 1) \ S k` has cardinality `≤ δ < p`
(with `p` prime). Then `¬ p ∣ Nat.card G`. -/
theorem prime_not_dvd_tree_aut {G : Type*} [Group G] [Finite G]
    {α : Type*} [DecidableEq α] (f : α → α)
    [MulAction G α] [FaithfulSMul G α]
    (hcomm : ∀ (g : G) (x : α), f (g • x) = g • f x)
    {p δ n : ℕ} (hp : p.Prime) (hδ : δ < p)
    (S : ℕ → Finset α) (hS0 : S 0 = ∅) (hmono : ∀ k ≤ n, S k ⊆ S (k + 1))
    (hinv : ∀ k ≤ n, ∀ (g : G), ∀ x ∈ S k, g • x ∈ S k)
    (hcov : ∀ x : α, x ∈ S n)
    (hstep : ∀ k < n, ∀ x ∈ S (k + 1), f x ∈ S k)
    (hfib : ∀ k < n, ∀ x ∈ S k,
      ((S (k + 1) \ S k).filter (fun y => f y = x)).card ≤ δ) :
    ¬ p ∣ Nat.card G := by
  classical
  let H : ℕ → Subgroup G := fun k =>
    { carrier := {g : G | ∀ x ∈ S k, g • x = x}
      one_mem' := fun x _ => one_smul G x
      mul_mem' := fun {g₁ g₂} h₁ h₂ x hx => by
        rw [mul_smul, h₂ x hx, h₁ x hx]
      inv_mem' := fun {g} hg x hx => by
        have h := hg x hx
        calc g⁻¹ • x = g⁻¹ • (g • x) := congrArg (g⁻¹ • ·) h.symm
          _ = x := inv_smul_smul g x }
  have hH0_card : Nat.card (G ⧸ H 0) = 1 := by
    have htop : H 0 = ⊤ := by ext g; simp [H, hS0]
    have : Subsingleton (G ⧸ H 0) := ⟨fun a b => by
      induction a using QuotientGroup.induction_on with | H a =>
      induction b using QuotientGroup.induction_on with | H b =>
      exact QuotientGroup.eq.mpr (by rw [htop]; trivial)⟩
    exact Nat.card_unique
  have hHle : ∀ k ≤ n, H (k + 1) ≤ H k := fun k hk g hg x hx =>
    hg x (hmono k hk hx)
  let Layer (k : ℕ) : Type _ := {y : α // y ∈ S (k + 1) \ S k}
  let Fiber (k : ℕ) (x : S k) : Type _ := {y : Layer k // f y.1 = x.1}
  have hmain : ∀ k ≤ n, ¬ p ∣ Nat.card (G ⧸ H k) := by
    intro k hk
    induction k with
    | zero =>
      rw [hH0_card]
      exact hp.not_dvd_one
    | succ k ih =>
      have hkn : k < n := hk
      have hih : ¬ p ∣ Nat.card (G ⧸ H k) := ih (Nat.le_of_lt hkn)
      let actLayer (g : H k) : Equiv.Perm (Layer k) :=
        { toFun := fun y =>
            ⟨g.1 • y.1, Finset.mem_sdiff.mpr
              ⟨hinv (k + 1) hk g.1 y.1 (Finset.mem_sdiff.mp y.2).1, fun hy => by
                have hmem : g.1⁻¹ • (g.1 • y.1) ∈ S k :=
                  hinv k (Nat.le_of_lt hkn) g.1⁻¹ (g.1 • y.1) hy
                rw [inv_smul_smul] at hmem
                exact (Finset.mem_sdiff.mp y.2).2 hmem⟩⟩
          invFun := fun y =>
            ⟨g.1⁻¹ • y.1, Finset.mem_sdiff.mpr
              ⟨hinv (k + 1) hk g.1⁻¹ y.1 (Finset.mem_sdiff.mp y.2).1, fun hy => by
                have hmem : g.1 • (g.1⁻¹ • y.1) ∈ S k :=
                  hinv k (Nat.le_of_lt hkn) g.1 (g.1⁻¹ • y.1) hy
                rw [smul_inv_smul] at hmem
                exact (Finset.mem_sdiff.mp y.2).2 hmem⟩⟩
          left_inv := fun y => Subtype.ext (inv_smul_smul g.1 y.1)
          right_inv := fun y => Subtype.ext (smul_inv_smul g.1 y.1) }
      let actFiber (g : H k) (x : S k) : Equiv.Perm (Fiber k x) :=
        { toFun := fun y =>
            ⟨actLayer g y.1, by
              change f (g.1 • y.1.1) = x.1
              rw [hcomm g.1 y.1.1, y.2, g.2 x.1 x.2]⟩
          invFun := fun y =>
            ⟨(actLayer g).symm y.1, by
              change f (g.1⁻¹ • y.1.1) = x.1
              have h1 : g.1 • f (g.1⁻¹ • y.1.1) = x.1 := by
                rw [← hcomm g.1 (g.1⁻¹ • y.1.1), smul_inv_smul]
                exact y.2
              calc f (g.1⁻¹ • y.1.1)
                  = g.1⁻¹ • (g.1 • f (g.1⁻¹ • y.1.1)) := (inv_smul_smul g.1 _).symm
                _ = g.1⁻¹ • x.1 := congrArg (g.1⁻¹ • ·) h1
                _ = g.1⁻¹ • (g.1 • x.1) := by rw [g.2 x.1 x.2]
                _ = x.1 := inv_smul_smul g.1 x.1⟩
          left_inv := fun y => Subtype.ext ((actLayer g).symm_apply_apply y.1)
          right_inv := fun y => Subtype.ext ((actLayer g).apply_symm_apply y.1) }
      let ρ : H k →* (∀ x : S k, Equiv.Perm (Fiber k x)) :=
        { toFun := fun g x => actFiber g x
          map_one' := by
            funext x
            apply Equiv.ext
            intro y
            apply Subtype.ext
            apply Subtype.ext
            exact one_smul G y.1.1
          map_mul' := fun g₁ g₂ => by
            funext x
            apply Equiv.ext
            intro y
            apply Subtype.ext
            apply Subtype.ext
            exact mul_smul g₁.1 g₂.1 y.1.1 }
      have hker_eq : ρ.ker = (H (k + 1)).subgroupOf (H k) := by
        ext g
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        constructor
        · intro hg y hy
          by_cases hyk : y ∈ S k
          · exact g.2 y hyk
          · have hyL : y ∈ S (k + 1) \ S k := Finset.mem_sdiff.mpr ⟨hy, hyk⟩
            have hfy : f y ∈ S k := hstep k hkn y hy
            have hfix := congrFun hg ⟨f y, hfy⟩
            have hval := congrArg (fun e : Equiv.Perm (Fiber k ⟨f y, hfy⟩) =>
              (e ⟨⟨y, hyL⟩, rfl⟩).1.1) hfix
            simpa [ρ, actFiber, actLayer] using hval
        · intro hg
          funext x
          apply Equiv.ext
          intro y
          apply Subtype.ext
          apply Subtype.ext
          exact hg y.1.1 (Finset.mem_sdiff.mp y.1.2).1
      have hcard_fiber : ∀ k' < n, ∀ x : S k', Nat.card (Fiber k' x) ≤ δ := by
        intro k' hk' x
        let e : Fiber k' x ≃ {y : α // y ∈ (S (k' + 1) \ S k').filter (fun y => f y = x.1)} :=
          { toFun := fun y => ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2, y.2⟩⟩
            invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
        exact hfib k' hk' x.1 x.2
      have htarget : ¬ p ∣ Nat.card (∀ x : S k, Equiv.Perm (Fiber k x)) := by
        let _ : Finite (S k) := Finset.finite_toSet (S k)
        let _ : ∀ x : S k, Finite (Fiber k x) := fun x =>
          Finite.of_injective
            (fun y : Fiber k x => (⟨y.1.1, (Finset.mem_sdiff.mp y.1.2).1⟩ : {z : α // z ∈ S (k + 1)}))
            (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
        exact prime_not_dvd_card_pi_perm (fun x : S k => Fiber k x) hp hδ (hcard_fiber k hkn)
      have hcard_quot : Nat.card (G ⧸ H (k + 1)) = Nat.card (G ⧸ H k) * Nat.card ρ.range := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H (k + 1))
        have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H k)
        have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker
        have hker_card : Nat.card ρ.ker = Nat.card (H (k + 1)) := by
          let e1 : ρ.ker ≃ (H (k + 1)).subgroupOf (H k) :=
            Equiv.subtypeEquivRight (fun g => by
              change ρ g = 1 ↔ g ∈ (H (k + 1)).subgroupOf (H k)
              rw [← MonoidHom.mem_ker, hker_eq])
          let e2 : (H (k + 1)).subgroupOf (H k) ≃ H (k + 1) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hHle k (Nat.le_of_lt hkn) y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Nat.card_congr (e1.trans e2)
        have hrange : Nat.card (H k ⧸ ρ.ker) = Nat.card ρ.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
        rw [hker_card, hrange] at h3
        have hpos : 0 < Nat.card (H (k + 1)) := Nat.card_pos
        have heq : Nat.card (G ⧸ H (k + 1)) * Nat.card (H (k + 1)) =
            (Nat.card (G ⧸ H k) * Nat.card ρ.range) * Nat.card (H (k + 1)) := by
          calc Nat.card (G ⧸ H (k + 1)) * Nat.card (H (k + 1))
              = Nat.card G := h1.symm
            _ = Nat.card (G ⧸ H k) * Nat.card (H k) := h2
            _ = Nat.card (G ⧸ H k) * (Nat.card ρ.range * Nat.card (H (k + 1))) :=
                congrArg _ h3
            _ = (Nat.card (G ⧸ H k) * Nat.card ρ.range) * Nat.card (H (k + 1)) := (mul_assoc ..).symm
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      rw [hcard_quot]
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1' | h2'
      · exact hih h1'
      · exact htarget (dvd_trans h2' (Subgroup.card_subgroup_dvd_card ρ.range))
  have hHn : Nat.card (G ⧸ H n) = Nat.card G := by
    have hbot : H n = ⊥ := by
      ext g
      simp only [H, Subgroup.mem_mk, Subgroup.mem_bot]
      exact ⟨fun h => MulAction.toPerm_injective (Equiv.ext fun x => by
        simpa [MulAction.toPerm_apply] using h x (hcov x)),
        fun h x _ => by rw [h]; exact one_smul G x⟩
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H n)
    rw [hbot, Subgroup.card_bot, mul_one] at h1
    rw [hbot]
    exact h1.symm
  rw [← hHn]
  exact hmain n le_rfl

/-! ### Part 2: Zariski–Nagata purity (`etale_of_unramified_height_one`) -/

section Purity

/-- Algebraic Hartogs' lemma for a Noetherian local integrally closed domain of Krull dimension `> 1`. -/
theorem hartogs_of_isIntegrallyClosed
    (C : Type*) [CommRing C] [IsDomain C] [IsNoetherianRing C] [IsLocalRing C]
    [IsIntegrallyClosed C] (hd : (1 : WithBot ℕ∞) < ringKrullDim C)
    (z : FractionRing C)
    (hz : ∀ a ∈ maximalIdeal C, ∃ b : C, algebraMap C (FractionRing C) b = a • z) :
    ∃ x : C, algebraMap C (FractionRing C) x = z := by
  let f := algebraMap C (FractionRing C)
  have hinj : Function.Injective f := IsFractionRing.injective C (FractionRing C)
  let m := maximalIdeal C
  let N : Submodule C (FractionRing C) :=
    Submodule.map (Algebra.linearMap C (FractionRing C)) m
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine isIntegral_of_smul_mem_submodule N ?_
    ((show Submodule.FG m from m.fg_of_isNoetherianRing).map _) z ?_
  · intro hbot
    have hm : m = ⊥ := (Submodule.map_injective_of_injective
      (f := Algebra.linearMap C (FractionRing C)) hinj) (hbot.trans (Submodule.map_bot _).symm)
    rw [ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr hm)] at hd
    exact hd.not_ge zero_le_one
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := hz a ha
    rw [Algebra.smul_def, mul_comm] at hb
    refine ⟨b, ?_, hb⟩
    intro u
    have he : m = Ideal.span {a} := by
      refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)
      intro x hx
      obtain ⟨y, hy⟩ := hz x hx
      rw [Algebra.smul_def, mul_comm] at hy
      apply ((Ideal.span {a}).unit_mul_mem_iff_mem u).mp
      exact Ideal.mem_span_singleton'.mpr ⟨y, hinj (by
        simp only [f, map_mul, hb, hy]; exact mul_right_comm ..)⟩
    rw [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_one, WithBot.coe_lt_coe] at hd
    have : m.IsPrincipal := ⟨a, he⟩
    exact hd.not_ge (m.height_le_one_of_isPrincipal_of_mem_minimalPrimes m ⟨⟨inferInstance, le_rfl⟩,
      fun _ h _ => h.2⟩)

/-- In a Noetherian local integrally closed domain `C` with `1 < ringKrullDim C`,
for any `π ∈ maximalIdeal C \ {0}`, no `b ∉ Ideal.span {π}` can satisfy
`∀ a ∈ maximalIdeal C, a * b ∈ Ideal.span {π}`. -/
theorem not_forall_maximalIdeal_mul_mem_span
    (C : Type*) [CommRing C] [IsDomain C] [IsNoetherianRing C] [IsLocalRing C]
    [IsIntegrallyClosed C] (hd : (1 : WithBot ℕ∞) < ringKrullDim C)
    {π : C} (hπ0 : π ≠ 0) {b : C} (hb : b ∉ Ideal.span {π})
    (hmul : ∀ a ∈ maximalIdeal C, a * b ∈ Ideal.span {π}) : False := by
  let f := algebraMap C (FractionRing C)
  have hinj : Function.Injective f := IsFractionRing.injective C (FractionRing C)
  have hπf : f π ≠ 0 := (map_ne_zero_iff f hinj).mpr hπ0
  have hz : ∀ a ∈ maximalIdeal C, ∃ c : C, f c = a • (f b / f π) := by
    intro a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hmul a ha)
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, ← mul_div_assoc]
    change f c = f a * f b / f π
    rw [← map_mul, hc, map_mul, eq_div_iff hπf]
    ring
  obtain ⟨x, hx⟩ := hartogs_of_isIntegrallyClosed C hd (f b / f π) hz
  apply hb
  exact Ideal.mem_span_singleton'.mpr ⟨x, hinj (by rw [map_mul, hx, div_mul_cancel₀ _ hπf])⟩

/-- If `R` is a Noetherian integrally closed domain integral over a regular local ring
`(A, m_A)` of dimension `≥ 2`, `π ∈ m_A \ {0}`, and `∀ a ∈ m_A, a • b ∈ π R`, then `b ∈ π R`. -/
theorem mem_span_of_forall_maximalIdeal_mul_mem
    {A R : Type*} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing R] [Algebra A R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra.IsIntegral A R] [FaithfulSMul A R]
    (hd : (2 : WithBot ℕ∞) ≤ ringKrullDim A)
    {π : A} (hπ0 : π ≠ 0)
    {b : R} (hmul : ∀ a ∈ maximalIdeal A, algebraMap A R a * b ∈ Ideal.span {algebraMap A R π}) :
    b ∈ Ideal.span {algebraMap A R π} := by
  by_contra hb
  let πR := algebraMap A R π
  have hπR0 : πR ≠ 0 := fun h =>
    hπ0 (FaithfulSMul.algebraMap_injective A R (h.trans (map_zero _).symm))
  let Rbar := R ⧸ Ideal.span {πR}
  let qR : R →+* Rbar := Ideal.Quotient.mk (Ideal.span {πR})
  have hbbar : qR b ≠ 0 := fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hm_le : (maximalIdeal A).map (algebraMap A Rbar) ≤ (⊥ : Submodule Rbar Rbar).colon {qR b} := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    refine Submodule.mem_colon_singleton.mpr ?_
    simp only [Submodule.mem_bot, Algebra.smul_def]
    change qR (algebraMap A R a) * qR b = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmul a ha)
  let F : Set (Ideal Rbar) :=
    {I | ∃ y : Rbar, y ≠ 0 ∧ (maximalIdeal A).map (algebraMap A Rbar) ≤
      (⊥ : Submodule Rbar Rbar).colon {y} ∧ I = (⊥ : Submodule Rbar Rbar).colon {y}}
  have hFne : F.Nonempty := ⟨(⊥ : Submodule Rbar Rbar).colon {qR b}, qR b, hbbar, hm_le, rfl⟩
  obtain ⟨P, ⟨y, hy0, hPy, rfl⟩, hPmax⟩ := (wellFounded_gt (α := Ideal Rbar)).has_min F hFne
  have hPmax' : ∀ I ∈ F, ¬ (⊥ : Submodule Rbar Rbar).colon {y} < I := fun I hI hlt =>
    hPmax I hI hlt
  have hPprime : ((⊥ : Submodule Rbar Rbar).colon {y}).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : Rbar) ∈ (⊥ : Submodule Rbar Rbar).colon {y} := htop ▸ Submodule.mem_top
      exact hy0 (by simpa [Submodule.mem_colon_singleton] using h1)
    · intro u v huv
      by_contra hnot
      push Not at hnot
      obtain ⟨hnu, hnv⟩ := hnot
      have hvy : v • y ≠ 0 := fun h0 =>
        hnv (Submodule.mem_colon_singleton.mpr (by simpa [Algebra.smul_def] using h0))
      have hle : (⊥ : Submodule Rbar Rbar).colon {y} ≤ (⊥ : Submodule Rbar Rbar).colon {v • y} := by
        intro w hw
        refine Submodule.mem_colon_singleton.mpr ?_
        change w * (v * y) = 0
        rw [← mul_assoc, mul_comm w v, mul_assoc]
        have hwy : w * y = 0 := by simpa [Algebra.smul_def] using Submodule.mem_colon_singleton.mp hw
        rw [hwy, mul_zero]
      have hFvy : (⊥ : Submodule Rbar Rbar).colon {v • y} ∈ F :=
        ⟨v • y, hvy, hPy.trans hle, rfl⟩
      have hge : (⊥ : Submodule Rbar Rbar).colon {v • y} ≤ (⊥ : Submodule Rbar Rbar).colon {y} := by
        by_contra hnotle
        exact hPmax' _ hFvy (lt_of_le_of_ne hle (fun heq => hnotle (by rw [heq])))
      have heq : (⊥ : Submodule Rbar Rbar).colon {y} = (⊥ : Submodule Rbar Rbar).colon {v • y} :=
        le_antisymm hle hge
      have hu : u ∈ (⊥ : Submodule Rbar Rbar).colon {y} := by
        rw [heq]
        refine Submodule.mem_colon_singleton.mpr ?_
        change u * (v * y) = 0
        rw [← mul_assoc]
        simpa [Algebra.smul_def] using huv
      exact hnu hu
  have hPassoc : (⊥ : Submodule Rbar Rbar).colon {y} ∈ associatedPrimes Rbar Rbar := by
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    exact ⟨hPprime, y, rfl⟩
  -- Localize `R` at `Q = P.comap qR` and contradict `not_forall_maximalIdeal_mul_mem_span`.
  obtain ⟨b₀, hb₀_eq⟩ := Ideal.Quotient.mk_surjective y
  have hcol_eq : (⊥ : Submodule Rbar Rbar).colon {y} = (⊥ : Submodule Rbar Rbar).colon {qR b₀} := by
    rw [hb₀_eq]
  rw [hcol_eq] at hPprime hPassoc hPy
  let Q : Ideal R := ((⊥ : Submodule Rbar Rbar).colon {qR b₀}).comap qR
  have hQp : Q.IsPrime := hPprime.comap qR
  have hmemQ : ∀ r : R, r ∈ Q ↔ r * b₀ ∈ Ideal.span {πR} := by
    intro r
    simp only [Q, Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot,
      Algebra.smul_def]
    rw [Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hU : Q.under A = maximalIdeal A := by
    have hleU : maximalIdeal A ≤ Q.under A := by
      intro a ha
      have hmem : algebraMap A Rbar a * qR b₀ = 0 := by
        simpa [Submodule.mem_colon_singleton, Algebra.smul_def] using
          hPy (Ideal.mem_map_of_mem (algebraMap A Rbar) ha)
      have hmul0 : algebraMap A Rbar a * qR b₀ = qR (algebraMap A R a * b₀) := by
        change qR (algebraMap A R a) * qR b₀ = qR (algebraMap A R a * b₀)
        rw [map_mul]
      have hq0 : qR (algebraMap A R a * b₀) = 0 := hmul0 ▸ hmem
      exact (hmemQ (algebraMap A R a)).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
    have hneU : Q.under A ≠ ⊤ := fun htop =>
      hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q
        (show (1 : R) ∈ Q from by
          have h1 : (1 : A) ∈ Q.under A := htop ▸ Submodule.mem_top
          simpa [Ideal.under_def] using h1) isUnit_one)
    exact ((maximalIdeal.isMaximal A).eq_of_le hneU hleU).symm
  have hQmax : Q.IsMaximal := by
    let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
    let eU : (A ⧸ maximalIdeal A) ≃+* (A ⧸ Q.under A) :=
      Ideal.quotientEquiv (maximalIdeal A) (Q.under A) (RingEquiv.refl A) (by simp [hU])
    let φ : (A ⧸ maximalIdeal A) →+* (R ⧸ Q) :=
      (Ideal.quotientMap Q (algebraMap A R) (fun _ ha => ha)).comp eU.toRingHom
    have : IsDomain (R ⧸ Q) := Ideal.Quotient.isDomain Q
    let _ : Algebra (A ⧸ maximalIdeal A) (R ⧸ Q) := φ.toAlgebra
    have hint_quot : ∀ y : R ⧸ Q, IsIntegral (A ⧸ maximalIdeal A) y := by
      intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨p, hp, hpr⟩ := Algebra.IsIntegral.isIntegral (R := A) r
      refine ⟨p.map (Ideal.Quotient.mk (maximalIdeal A)), hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : φ.comp (Ideal.Quotient.mk (maximalIdeal A)) =
          (Ideal.Quotient.mk Q).comp (algebraMap A R) := by ext a; rfl
      change Polynomial.eval₂ (φ.comp (Ideal.Quotient.mk (maximalIdeal A)))
        (Ideal.Quotient.mk Q r) p = 0
      rw [hcomp, ← Polynomial.hom_eval₂ p (algebraMap A R) (Ideal.Quotient.mk Q) r, hpr, map_zero]
    have : Algebra.IsIntegral (A ⧸ maximalIdeal A) (R ⧸ Q) := ⟨hint_quot⟩
    have hfield : IsField (R ⧸ Q) :=
      (Algebra.IsIntegral.isField_iff_isField (RingHom.injective φ)
        (R := A ⧸ maximalIdeal A) (S := R ⧸ Q)).mp (Field.toIsField (A ⧸ maximalIdeal A))
    refine ⟨hQp.ne_top, fun M hQM => ?_⟩
    by_contra hne
    have hne_sub : ¬ (M : Set R) ⊆ (Q : Set R) := fun h => hQM.not_ge h
    obtain ⟨x, hxM, hxQ⟩ := Set.not_subset.mp hne_sub
    let xbar : R ⧸ Q := Ideal.Quotient.mk Q x
    have hxbar0 : xbar ≠ 0 := fun h0 => hxQ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨ybar, hybar⟩ := hfield.mul_inv_cancel hxbar0
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ybar
    have hxy : (1 : R) - x * y ∈ Q := by
      have : Ideal.Quotient.mk Q (1 - x * y) = 0 := by
        rw [map_sub, map_one, map_mul, hy, ← hybar, sub_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have h1M : (1 : R) ∈ M := by
      have hsub : (1 : R) = x * y + (1 - x * y) := by ring
      rw [hsub]
      exact M.add_mem (M.mul_mem_right y hxM) (hQM.le hxy)
    exact hne (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
  let RQ := Localization.AtPrime Q
  have : Q.IsMaximal := hQmax
  have : IsLocalization Q.primeCompl RQ := inferInstance
  have : IsNoetherianRing RQ := inferInstance
  have : IsDomain RQ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors RQ Q.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed RQ :=
    isIntegrallyClosed_of_isLocalization (S := RQ) Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have hQht : (maximalIdeal A).height ≤ Q.height := by
    have : Q.LiesOver (maximalIdeal A) := ⟨hU.symm⟩
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) Q]
    exact le_add_of_nonneg_right bot_le
  have hRQdim : (1 : WithBot ℕ∞) < ringKrullDim RQ := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q RQ]
    calc (1 : WithBot ℕ∞) < (2 : WithBot ℕ∞) := by norm_num
      _ ≤ ringKrullDim A := hd
      _ = (maximalIdeal A).height := (maximalIdeal_height_eq_ringKrullDim (R := A)).symm
      _ ≤ Q.height := WithBot.coe_le_coe.mpr hQht
  have hRQ_inj : Function.Injective (algebraMap R RQ) :=
    IsLocalization.injective RQ Q.primeCompl_le_nonZeroDivisors
  have hπRQ0 : algebraMap R RQ πR ≠ 0 := (map_ne_zero_iff _ hRQ_inj).mpr hπR0
  have hb₀Q : algebraMap R RQ b₀ ∉ Ideal.span {algebraMap R RQ πR} := by
    intro hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨⟨r, sQ⟩, hrs⟩ := IsLocalization.mk'_surjective Q.primeCompl c
    dsimp only at hrs
    have hcb : algebraMap R RQ (sQ.1 * b₀) = algebraMap R RQ (πR * r) := by
      calc algebraMap R RQ (sQ.1 * b₀)
          = algebraMap R RQ sQ.1 * algebraMap R RQ b₀ := map_mul _ _ _
        _ = algebraMap R RQ sQ.1 * (algebraMap R RQ πR * c) := by rw [hc]
        _ = algebraMap R RQ πR * (c * algebraMap R RQ sQ.1) := by ring
        _ = algebraMap R RQ πR * algebraMap R RQ r := by rw [← hrs, IsLocalization.mk'_spec]
        _ = algebraMap R RQ (πR * r) := (map_mul _ _ _).symm
    have hsQb : sQ.1 * b₀ ∈ Ideal.span {πR} :=
      Ideal.mem_span_singleton.mpr ⟨r, hRQ_inj hcb⟩
    exact sQ.2 ((hmemQ sQ.1).mpr hsQb)
  have hRQ_mul : ∀ a ∈ maximalIdeal RQ,
      a * algebraMap R RQ b₀ ∈ Ideal.span {algebraMap R RQ πR} := by
    intro a ha
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at ha
    obtain ⟨⟨r, sQ⟩, hrs⟩ := IsLocalization.mk'_surjective Q.primeCompl a
    dsimp only at hrs
    have hmk : a * algebraMap R RQ sQ.1 = algebraMap R RQ r := by
      rw [← hrs]
      exact IsLocalization.mk'_spec RQ r sQ
    have hrQ : r ∈ Q := by
      have h1 : algebraMap R RQ r ∈ maximalIdeal RQ := by
        rw [← hmk, ← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mul_mem_right _ _ ha
      by_contra hrnotQ
      have hu : IsUnit (algebraMap R RQ r) :=
        IsLocalization.map_units RQ ⟨r, show r ∈ Q.primeCompl from hrnotQ⟩
      exact (maximalIdeal.isMaximal RQ).ne_top
        (Ideal.eq_top_of_isUnit_mem (maximalIdeal RQ) h1 hu)
    have hrb : r * b₀ ∈ Ideal.span {πR} := (hmemQ r).mp hrQ
    have hrbQ : algebraMap R RQ r * algebraMap R RQ b₀ ∈ Ideal.span {algebraMap R RQ πR} := by
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hrb
      refine Ideal.mem_span_singleton.mpr ⟨algebraMap R RQ d, ?_⟩
      rw [← map_mul, ← map_mul, hd]
    have hmul : algebraMap R RQ sQ.1 * (a * algebraMap R RQ b₀) ∈
        Ideal.span {algebraMap R RQ πR} := by
      have heq : algebraMap R RQ sQ.1 * (a * algebraMap R RQ b₀) =
          algebraMap R RQ r * algebraMap R RQ b₀ := by rw [← hmk]; ring
      rw [heq]
      exact hrbQ
    have hu : IsUnit (algebraMap R RQ sQ.1) := IsLocalization.map_units RQ sQ
    exact ((Ideal.span {algebraMap R RQ πR}).unit_mul_mem_iff_mem hu).mp hmul
  exact not_forall_maximalIdeal_mul_mem_span RQ hRQdim hπRQ0 hb₀Q hRQ_mul

/-- Serre's `(S_2)` consequence for a Noetherian local integrally closed domain `C` of dim `> 1`:
if `w ∈ FractionRing C` satisfies `∀ a ∈ maximalIdeal C, ∃ k, a ^ k • w ∈ C`, then `w ∈ C`. -/
theorem mem_of_le_radical_colon_of_isIntegrallyClosed
    (C : Type*) [CommRing C] [IsDomain C] [IsNoetherianRing C] [IsLocalRing C]
    [IsIntegrallyClosed C] (hd : (1 : WithBot ℕ∞) < ringKrullDim C)
    (w : FractionRing C)
    (hrad : ∀ a ∈ maximalIdeal C, ∃ k : ℕ, a ^ k • w ∈
      LinearMap.range (Algebra.linearMap C (FractionRing C))) :
    w ∈ LinearMap.range (Algebra.linearMap C (FractionRing C)) := by
  let m := maximalIdeal C
  let J : Ideal C :=
    (LinearMap.range (Algebra.linearMap C (FractionRing C))).comap
      (LinearMap.toSpanSingleton C (FractionRing C) w)
  have hm_fg : m.FG := m.fg_of_isNoetherianRing
  have hm_rad : ∀ a ∈ m, a ∈ J.radical := by
    intro a ha
    obtain ⟨k, hk⟩ := hrad a ha
    exact ⟨k, hk⟩
  have hex : ∃ N : ℕ, ∀ x ∈ m ^ N, x • w ∈ LinearMap.range (Algebra.linearMap C (FractionRing C)) := by
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hm_rad hm_fg
    exact ⟨n, hn⟩
  classical
  let N := Nat.find hex
  have hN_spec : ∀ x ∈ m ^ N, x • w ∈ LinearMap.range (Algebra.linearMap C (FractionRing C)) :=
    Nat.find_spec hex
  by_cases hN0 : N = 0
  · rw [hN0, pow_zero, Ideal.one_eq_top] at hN_spec
    have h1 := hN_spec 1 Submodule.mem_top
    simp only [one_smul] at h1
    exact h1
  · by_cases hN1 : N = 1
    · rw [hN1, pow_one] at hN_spec
      exact hartogs_of_isIntegrallyClosed C hd w (fun a ha => hN_spec a ha)
    · have hN2 : 2 ≤ N := by omega
      have hmin := Nat.find_min hex (show N - 1 < N by omega)
      push Not at hmin
      obtain ⟨a, ha_mem, ha_not⟩ := hmin
      let w' : FractionRing C := a • w
      have hw' : w' ∈ LinearMap.range (Algebra.linearMap C (FractionRing C)) := by
        refine hartogs_of_isIntegrallyClosed C hd w' (fun x hx => ?_)
        have hxa : x * a ∈ m ^ N := by
          have h1 : x ∈ m ^ 1 := by rw [pow_one]; exact hx
          have h2 : a ∈ m ^ (N - 1) := ha_mem
          have h3 : x * a ∈ m ^ 1 * m ^ (N - 1) := Ideal.mul_mem_mul h1 h2
          rw [← pow_add, show 1 + (N - 1) = N by omega] at h3
          exact h3
        simpa [w', mul_smul] using hN_spec (x * a) hxa
      exact False.elim (ha_not hw')

/-- No-`s`-torsion lemma: if `R` is a Noetherian integrally closed domain with going-down over
a regular local ring `(A, m_A)` of dimension `≥ 2`, `π ∈ m_A \ {0}` is prime in `A`,
and `s ∈ A \ Ideal.span {π}` satisfies `s • b ∈ Ideal.span {π}` in `R`, then `b ∈ Ideal.span {π}` in `R`. -/
theorem mem_span_prime_of_smul_mem_of_normal
    {A R : Type*} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing R] [Algebra A R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra.HasGoingDown A R] [FaithfulSMul A R]
    {π s : A} (hπ : Prime π) (hs : s ∉ Ideal.span {π})
    {b : R} (hsb : algebraMap A R s * b ∈ Ideal.span {algebraMap A R π}) :
    b ∈ Ideal.span {algebraMap A R π} := by
  have hπ0 : π ≠ 0 := hπ.ne_zero
  let πR := algebraMap A R π
  have hπR0 : πR ≠ 0 := fun h =>
    hπ0 (FaithfulSMul.algebraMap_injective A R (h.trans (map_zero _).symm))
  by_contra hb
  let I : Ideal R := (Ideal.span {πR}).colon (Ideal.span {b})
  have hI_mem : ∀ r : R, r ∈ I ↔ r * b ∈ Ideal.span {πR} := fun r => by
    change r ∈ (Ideal.span {πR}).colon (Ideal.span {b}) ↔ r * b ∈ Ideal.span {πR}
    rw [Submodule.mem_colon]
    constructor
    · intro h
      simpa [Algebra.smul_def] using h b (Ideal.subset_span rfl)
    · intro h s hs
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hs
      rw [Algebra.smul_def]
      change r * (b * d) ∈ Ideal.span {πR}
      have heq : r * (b * d) = d * (r * b) := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ d h
  have hIne : I ≠ ⊤ := fun htop => by
    have h1 : (1 : R) * b ∈ Ideal.span {πR} := (hI_mem 1).mp (htop ▸ Submodule.mem_top)
    exact hb (by simpa using h1)
  obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hIne
  obtain ⟨P, hPmin, _⟩ := Ideal.exists_minimalPrimes_le hIM
  have : P.IsPrime := hPmin.1.1
  have hIP : I ≤ P := hPmin.1.2
  have hπP : algebraMap A R π ∈ P := hIP ((hI_mem πR).mpr (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩))
  have hsP : algebraMap A R s ∈ P := hIP ((hI_mem _).mpr hsb)
  have : (Ideal.span {π} : Ideal A).IsPrime := (Ideal.span_singleton_prime hπ0).mpr hπ
  have hp_under_lt : Ideal.span {π} < P.under A := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hπP) (fun heq => hs ?_)
    rw [heq]
    exact hsP
  have : P.LiesOver (P.under A) := ⟨rfl⟩
  have hht_ge : (Ideal.span {π} : Ideal A).height + 1 ≤ (P.under A).height := by
    have h1 : (Ideal.span {π} : Ideal A).height < (P.under A).height :=
      Ideal.height_strict_mono_of_isPrime hp_under_lt
    have hfin : (Ideal.span {π} : Ideal A).FiniteHeight := inferInstance
    exact (ENat.add_one_le_iff (Ideal.height_lt_top ((Ideal.span_singleton_prime hπ0).mpr hπ).ne_top).ne).mpr h1
  have hhtπ : (1 : ℕ∞) ≤ (Ideal.span {π} : Ideal A).height := by
    have hbot : (⊥ : Ideal A) < Ideal.span {π} := by
      rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
      exact hπ0
    have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have hlt : (⊥ : Ideal A).height < (Ideal.span {π}).height :=
      Ideal.height_strict_mono_of_isPrime hbot
    rw [Ideal.height_bot] at hlt
    exact Order.add_one_le_of_lt hlt
  have hP_ht : (1 : WithBot ℕ∞) < ringKrullDim (Localization.AtPrime P) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
    have hP_ge2 : (2 : WithBot ℕ∞) ≤ P.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under A) P]
      calc (2 : WithBot ℕ∞) ≤ (P.under A).height := by
            have h2 : (2 : ℕ∞) ≤ (P.under A).height :=
              calc (2 : ℕ∞) = 1 + 1 := rfl
                _ ≤ 1 + (Ideal.span {π}).height := add_le_add le_rfl hhtπ
                _ = (Ideal.span {π}).height + 1 := add_comm ..
                _ ≤ (P.under A).height := hht_ge
            exact WithBot.coe_le_coe.mpr h2
        _ ≤ (P.under A).height + (P.map (Ideal.Quotient.mk ((P.under A).map (algebraMap A R)))).height :=
            le_add_of_nonneg_right (WithBot.coe_le_coe.mpr (bot_le : (0 : ℕ∞) ≤ _))
    exact lt_of_lt_of_le (by norm_num : (1 : WithBot ℕ∞) < 2) hP_ge2
  let C := Localization.AtPrime P
  have hC_inj : Function.Injective (algebraMap R C) :=
    IsLocalization.injective C P.primeCompl_le_nonZeroDivisors
  have hπC0 : algebraMap R C πR ≠ 0 := (map_ne_zero_iff _ hC_inj).mpr hπR0
  let fC := algebraMap C (FractionRing C)
  have hfC_inj : Function.Injective fC := IsFractionRing.injective C (FractionRing C)
  have hπfC0 : fC (algebraMap R C πR) ≠ 0 := (map_ne_zero_iff _ hfC_inj).mpr hπC0
  let w : FractionRing C := fC (algebraMap R C b) / fC (algebraMap R C πR)
  let J : Ideal C :=
    (LinearMap.range (Algebra.linearMap C (FractionRing C))).comap
      (LinearMap.toSpanSingleton C (FractionRing C) w)
  have hJ_mem : ∀ c : C, c ∈ J ↔ c * algebraMap R C b ∈ Ideal.span {algebraMap R C πR} := by
    intro c
    change c • w ∈ LinearMap.range (Algebra.linearMap C (FractionRing C)) ↔ _
    rw [Algebra.smul_def, ← mul_div_assoc]
    constructor
    · rintro ⟨d, hd⟩
      change fC d = fC c * fC (algebraMap R C b) / fC (algebraMap R C πR) at hd
      have hd' : fC d * fC (algebraMap R C πR) = fC c * fC (algebraMap R C b) :=
        (eq_div_iff hπfC0).mp hd
      have hd'' : fC (d * algebraMap R C πR) = fC (c * algebraMap R C b) := by
        rw [map_mul, map_mul]; exact hd'
      exact Ideal.mem_span_singleton'.mpr ⟨d, hfC_inj hd''⟩
    · intro hmem
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
      refine ⟨d, ?_⟩
      change fC d = fC c * fC (algebraMap R C b) / fC (algebraMap R C πR)
      rw [eq_div_iff hπfC0]
      change fC d * fC (algebraMap R C πR) = fC c * fC (algebraMap R C b)
      rw [← map_mul, ← map_mul, hd, mul_comm]
  have hIC_le_J : I.map (algebraMap R C) ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change algebraMap R C r ∈ J
    rw [hJ_mem]
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp ((hI_mem r).mp hr)
    refine Ideal.mem_span_singleton.mpr ⟨algebraMap R C d, ?_⟩
    rw [← map_mul, ← map_mul, hd]
  have hQ_eq : ∀ Q : Ideal C, Q.IsPrime → I.map (algebraMap R C) ≤ Q → Q = maximalIdeal C := by
    intro Q hQp hIQ
    have hQ_le : Q.comap (algebraMap R C) ≤ P := by
      intro r hr
      by_contra hrnotP
      have hu : IsUnit (algebraMap R C r) :=
        IsLocalization.map_units C ⟨r, show r ∈ P.primeCompl from hrnotP⟩
      exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q hr hu)
    have hI_comap : I ≤ Q.comap (algebraMap R C) :=
      le_trans Ideal.le_comap_map (Ideal.comap_mono hIQ)
    have hP_le : P ≤ Q.comap (algebraMap R C) := hPmin.2 ⟨hQp.comap _, hI_comap⟩ hQ_le
    have hEq : Q.comap (algebraMap R C) = P := le_antisymm hQ_le hP_le
    apply le_antisymm
    · exact IsLocalRing.le_maximalIdeal hQp.ne_top
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap, hEq]
  have hm_rad : ∀ c ∈ maximalIdeal C, c ∈ J.radical := by
    intro c hc
    by_contra hnot
    let Sc : Submonoid C := Submonoid.powers c
    have hJne : J.map (algebraMap C (Localization Sc)) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Localization Sc) ∈ J.map (algebraMap C (Localization Sc)) :=
        htop ▸ Submodule.mem_top
      obtain ⟨⟨x, ⟨k, hk⟩⟩, hx1⟩ :=
        (IsLocalization.mem_map_algebraMap_iff Sc (Localization Sc)).mp h1
      obtain ⟨n, rfl⟩ := hk
      have hx1' : algebraMap C (Localization Sc) (c ^ n) = algebraMap C (Localization Sc) x.1 := by
        simpa [mul_one] using hx1
      have hcn_eq : c ^ n = x.1 := by
        apply IsLocalization.injective (Localization Sc)
          (Submonoid.powers_le.mpr (show c ∈ nonZeroDivisors C from
            mem_nonZeroDivisors_of_ne_zero (fun h0 => by
              subst h0
              exact hnot ⟨1, by rw [pow_one]; exact J.zero_mem⟩)))
        exact hx1'
      exact hnot ⟨n, hcn_eq ▸ x.2⟩
    obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal _ hJne
    let Q : Ideal C := M.comap (algebraMap C (Localization Sc))
    have hQp : Q.IsPrime := hMmax.isPrime.comap _
    have hJQ : J ≤ Q := le_trans Ideal.le_comap_map (Ideal.comap_mono hJM)
    have hQm : Q = maximalIdeal C := hQ_eq Q hQp (hIC_le_J.trans hJQ)
    have hcQ : c ∈ Q := hQm.symm ▸ hc
    have hcu : IsUnit (algebraMap C (Localization Sc) c) :=
      IsLocalization.map_units (Localization Sc) ⟨c, Submonoid.mem_powers c⟩
    exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M hcQ hcu)
  have : IsIntegrallyClosed C :=
    isIntegrallyClosed_of_isLocalization (S := C) P.primeCompl P.primeCompl_le_nonZeroDivisors
  have hw_mem : w ∈ LinearMap.range (Algebra.linearMap C (FractionRing C)) :=
    mem_of_le_radical_colon_of_isIntegrallyClosed C hP_ht w (fun a ha => hm_rad a ha)
  obtain ⟨d, hd⟩ := hw_mem
  change fC d = w at hd
  have hd' : fC d * fC (algebraMap R C πR) = fC (algebraMap R C b) :=
    (eq_div_iff hπfC0).mp hd
  have hdb : algebraMap R C πR * d = algebraMap R C b := by
    have h1 : fC (d * algebraMap R C πR) = fC (algebraMap R C b) := by
      rw [map_mul]; exact hd'
    have h2 := hfC_inj h1
    rw [mul_comm] at h2
    exact h2
  obtain ⟨⟨r, sP⟩, hrs⟩ := IsLocalization.surj P.primeCompl d
  dsimp only at hrs
  have hcb : algebraMap R C (sP.1 * b) = algebraMap R C (πR * r) := by
    calc algebraMap R C (sP.1 * b)
        = algebraMap R C sP.1 * algebraMap R C b := map_mul _ _ _
      _ = algebraMap R C sP.1 * (algebraMap R C πR * d) := by rw [← hdb]
      _ = algebraMap R C πR * (d * algebraMap R C sP.1) := by ring
      _ = algebraMap R C πR * algebraMap R C r := by rw [hrs]
      _ = algebraMap R C (πR * r) := (map_mul _ _ _).symm
  have hsPb : sP.1 * b ∈ Ideal.span {πR} :=
    Ideal.mem_span_singleton.mpr ⟨r, hC_inj hcb⟩
  exact sP.2 (hIP ((hI_mem sP.1).mpr hsPb))

/-- A regular local ring of Krull dimension `≤ 1` that is not a field is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_regularLocalRing_not_isField
    (D : Type*) [CommRing D] [IsDomain D] [IsRegularLocalRing D] (hdim : ringKrullDim D ≤ 1)
    (hnf : ¬ IsField D) : IsDiscreteValuationRing D := by
  obtain ⟨π, hπm, hπm2, _⟩ := IsRegularLocalRing.exists_parameter D hnf
  have hπp : Prime π := IsRegularLocalRing.prime_of_parameter D π hπm hπm2
  have hπ0 : π ≠ 0 := hπp.ne_zero
  have hq1p : (Ideal.span {π} : Ideal D).IsPrime := (Ideal.span_singleton_prime hπ0).mpr hπp
  have hq1_le_m : Ideal.span {π} ≤ maximalIdeal D :=
    (Ideal.span_singleton_le_iff_mem _).mpr hπm
  have hm_le_q1 : maximalIdeal D ≤ Ideal.span {π} := by
    by_contra hnot
    obtain ⟨a, ham, haq⟩ := Set.not_subset.mp hnot
    have hq1_lt_m : Ideal.span {π} < maximalIdeal D :=
      lt_of_le_of_ne hq1_le_m (fun heq => haq (heq ▸ ham))
    have hbot_lt_q1 : (⊥ : Ideal D) < Ideal.span {π} := by
      rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
      exact hπ0
    have : (⊥ : Ideal D).IsPrime := Ideal.isPrime_bot
    have hht1 : (⊥ : Ideal D).height < (Ideal.span {π} : Ideal D).height :=
      Ideal.height_strict_mono_of_isPrime hbot_lt_q1
    have hht2 : (Ideal.span {π} : Ideal D).height < (maximalIdeal D).height :=
      Ideal.height_strict_mono_of_isPrime hq1_lt_m
    rw [Ideal.height_bot] at hht1
    have hht_ge : (2 : ℕ∞) ≤ (maximalIdeal D).height := by
      have h1 : (1 : ℕ∞) ≤ (Ideal.span {π} : Ideal D).height := Order.add_one_le_of_lt hht1
      have h2 : (Ideal.span {π} : Ideal D).height + 1 ≤ (maximalIdeal D).height :=
        (ENat.add_one_le_iff (Ideal.height_lt_top hq1p.ne_top).ne).mpr hht2
      calc (2 : ℕ∞) = 1 + 1 := rfl
        _ ≤ 1 + (Ideal.span {π}).height := add_le_add le_rfl h1
        _ = (Ideal.span {π}).height + 1 := add_comm ..
        _ ≤ (maximalIdeal D).height := h2
    have hdim_eq : ringKrullDim D = ((maximalIdeal D).height : WithBot ℕ∞) :=
      (maximalIdeal_height_eq_ringKrullDim (R := D)).symm
    rw [hdim_eq] at hdim
    have h2le : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ((maximalIdeal D).height : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr hht_ge
    exact not_lt_of_ge hdim (lt_of_lt_of_le (by norm_num) h2le)
  have hprinc : Submodule.IsPrincipal (maximalIdeal D) := ⟨π, le_antisymm hm_le_q1 hq1_le_m⟩
  exact ((IsDiscreteValuationRing.TFAE D hnf).out 1 5).mpr hprinc

/-- For a localization `S` of a Noetherian ring `A` at `M` and a prime ideal `q₁` of `S`,
the contraction `q = q₁.comap (algebraMap A S)` has height at most `q₁.height`. -/
theorem height_comap_localization_le
    (A : Type*) [CommRing A] [IsNoetherianRing A] (M : Submonoid A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization M S]
    (q₁ : Ideal S) (hq₁ : q₁.IsPrime) :
    (q₁.comap (algebraMap A S)).height ≤ q₁.height := by
  classical
  -- If `P < p.comap _`, there is a prime `p₂ < p` in `S` with `P ≤ p₂.comap _`.
  have hstep : ∀ (p : Ideal S) [p.IsPrime] (P : Ideal A), P.IsPrime → P < p.comap (algebraMap A S) →
      ∃ p₂ : Ideal S, p₂.IsPrime ∧ p₂ < p ∧ P ≤ p₂.comap (algebraMap A S) := by
    intro p hp P hP hlt
    have : P.IsPrime := hP
    have : p.IsPrime := hp
    obtain ⟨a, ha_p, ha_P⟩ := Set.not_subset.mp (show ¬ (p.comap (algebraMap A S) : Set A) ⊆ (P : Set A) from
      fun hsub => hlt.2 hsub)
    have hP_disj : Disjoint (M : Set A) (P : Set A) := by
      rw [Set.disjoint_left]
      intro s hsM hsP
      have hu : IsUnit (algebraMap A S s) := IsLocalization.map_units S ⟨s, hsM⟩
      have hsp : algebraMap A S s ∈ p := Ideal.mem_comap.mp (hlt.le hsP)
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hsp hu)
    let S_p := Localization.AtPrime p
    let P_S : Ideal S := P.map (algebraMap A S)
    let P_Sp : Ideal S_p := P_S.map (algebraMap S S_p)
    have hP_Sp_le_m : P_Sp ≤ maximalIdeal S_p := by
      intro z hz
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      have hle1 : P_S ≤ p := Ideal.map_le_iff_le_comap.mpr hlt.le
      exact Ideal.map_mono hle1 hz
    let Sc_p : Submonoid S_p := Submonoid.powers (algebraMap A S_p a)
    have hP_Sc_ne_top : P_Sp.map (algebraMap S_p (Localization Sc_p)) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Localization Sc_p) ∈ P_Sp.map (algebraMap S_p (Localization Sc_p)) :=
        htop ▸ Submodule.mem_top
      obtain ⟨xy, hx1⟩ :=
        (IsLocalization.mem_map_algebraMap_iff Sc_p (Localization Sc_p)).mp h1
      rcases xy with ⟨⟨x, hxk⟩, ⟨y, hy_mem⟩⟩
      obtain ⟨k, hk⟩ := hy_mem
      have hy1 : y = (algebraMap A S_p a) ^ k := hk.symm
      have hxk' : algebraMap S_p (Localization Sc_p) ((algebraMap A S_p a) ^ k) =
          algebraMap S_p (Localization Sc_p) x := by
        simpa [one_mul, hy1] using hx1
      obtain ⟨c_eq, hcx⟩ := (IsLocalization.eq_iff_exists Sc_p (Localization Sc_p)).mp hxk'
      rcases c_eq with ⟨c, ⟨n, rfl⟩⟩
      have hcx' : algebraMap A S_p (a ^ n) * algebraMap A S_p (a ^ k) =
          algebraMap A S_p (a ^ n) * x := by
        simpa [Submonoid.smul_def, Algebra.smul_def, map_mul] using hcx
      obtain ⟨yz, hcy_eq⟩ :=
        (IsLocalization.mem_map_algebraMap_iff p.primeCompl S_p).mp hxk
      rcases yz with ⟨⟨y, hcy⟩, ⟨c', hc'⟩⟩
      have hcy' : x * algebraMap S S_p c' = algebraMap S S_p y := hcy_eq
      obtain ⟨⟨r₀, m₀⟩, hcm⟩ := IsLocalization.surj M c'
      dsimp only at hcm
      have hM_disj_p : Disjoint (M : Set A) (p.comap (algebraMap A S) : Set A) := by
        rw [Set.disjoint_left]
        intro s hsM hsp
        have hu : IsUnit (algebraMap A S s) := IsLocalization.map_units S ⟨s, hsM⟩
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p (Ideal.mem_comap.mp hsp) hu)
      have hr₀P : r₀ ∉ P := by
        intro hr₀
        have hmem_p : c' * algebraMap A S m₀ ∈ p := by
          rw [hcm]; exact hlt.le hr₀
        have hm₀_p : algebraMap A S m₀ ∉ p := fun hm₀ =>
          Set.disjoint_left.mp hM_disj_p m₀.2 hm₀
        exact hc' ((hp.mem_or_mem hmem_p).resolve_right hm₀_p)
      have hcy'' : x * algebraMap A S_p r₀ = algebraMap A S_p m₀ * algebraMap S S_p y := by
        have h1 : algebraMap S S_p c' * algebraMap A S_p m₀ = algebraMap A S_p r₀ := by
          have := congrArg (algebraMap S S_p) hcm
          simpa [map_mul, IsScalarTower.algebraMap_apply A S S_p m₀,
            IsScalarTower.algebraMap_apply A S S_p r₀] using this
        calc x * algebraMap A S_p r₀
            = x * (algebraMap S S_p c' * algebraMap A S_p m₀) := by rw [h1]
          _ = (x * algebraMap S S_p c') * algebraMap A S_p m₀ := by ring
          _ = algebraMap A S_p m₀ * algebraMap S S_p y := by rw [hcy']; ring
      have hy_rep : ∃ (m₁ : A) (y₁ : A), m₁ ∈ M ∧ y₁ ∈ P ∧
          algebraMap A S m₁ * y = algebraMap A S y₁ := by
        have hy_mem : y ∈ P_S := hcy
        refine Submodule.span_induction
          (p := fun z _ => ∃ (m₁ y₁ : A), m₁ ∈ M ∧ y₁ ∈ P ∧ algebraMap A S m₁ * z = algebraMap A S y₁)
          ?_ ?_ ?_ ?_ hy_mem
        · rintro _ ⟨y₁, hy₁, rfl⟩
          exact ⟨1, y₁, M.one_mem, hy₁, by rw [map_one, one_mul]⟩
        · exact ⟨1, 0, M.one_mem, P.zero_mem, by rw [map_one, one_mul, map_zero]⟩
        · rintro u₁ v₁ _ _ ⟨m₁, y₁, hm₁, hy₁, hu₁⟩ ⟨m₂, y₂, hm₂, hy₂, hv₁⟩
          refine ⟨m₁ * m₂, m₂ * y₁ + m₁ * y₂, M.mul_mem hm₁ hm₂,
            P.add_mem (P.mul_mem_left m₂ hy₁) (P.mul_mem_left m₁ hy₂), ?_⟩
          have h1 : algebraMap A S (m₁ * m₂) * (u₁ + v₁) =
              algebraMap A S m₂ * (algebraMap A S m₁ * u₁) +
              algebraMap A S m₁ * (algebraMap A S m₂ * v₁) := by rw [map_mul]; ring
          rw [h1, hu₁, hv₁, map_add, map_mul, map_mul]
        · rintro s₁ u₁ _ ⟨m₁, y₁, hm₁, hy₁, hu₁⟩
          obtain ⟨⟨r₁, m₂⟩, hsm₂⟩ := IsLocalization.surj M s₁
          dsimp only at hsm₂
          refine ⟨m₁ * m₂, r₁ * y₁, M.mul_mem hm₁ m₂.2, P.mul_mem_left r₁ hy₁, ?_⟩
          rw [Algebra.smul_def, map_mul, map_mul]
          calc algebraMap A S m₁ * algebraMap A S m₂ * (s₁ * u₁)
              = algebraMap A S m₁ * (s₁ * algebraMap A S m₂) * u₁ := by ring
            _ = algebraMap A S m₁ * algebraMap A S r₁ * u₁ := by rw [hsm₂]
            _ = algebraMap A S r₁ * (algebraMap A S m₁ * u₁) := by ring
            _ = algebraMap A S r₁ * algebraMap A S y₁ := by rw [hu₁]
      obtain ⟨m₁, y₁, hm₁, hy₁P, hy₁_eq⟩ := hy_rep
      have hSp_eq : algebraMap S S_p (algebraMap A S (r₀ * a ^ (k + n))) =
          algebraMap S S_p (algebraMap A S (a ^ n * m₀) * y) := by
        calc algebraMap S S_p (algebraMap A S (r₀ * a ^ (k + n)))
            = algebraMap A S_p r₀ * (algebraMap A S_p (a ^ n) * algebraMap A S_p (a ^ k)) := by
              rw [← IsScalarTower.algebraMap_apply A S S_p]
              simp only [map_mul, pow_add, map_pow]; ring
          _ = algebraMap A S_p (a ^ n) * (algebraMap A S_p r₀ * x) := by rw [hcx']; ring
          _ = algebraMap A S_p (a ^ n) * (algebraMap A S_p m₀ * algebraMap S S_p y) := by
              rw [mul_comm (algebraMap A S_p r₀) x, hcy'']
          _ = algebraMap S S_p (algebraMap A S (a ^ n * m₀) * y) := by
              rw [map_mul (algebraMap S S_p), ← IsScalarTower.algebraMap_apply A S S_p (a ^ n * m₀.1),
                map_mul (algebraMap A S_p), mul_assoc]
      obtain ⟨⟨d₀, hd₀⟩, hd_eq⟩ := (IsLocalization.eq_iff_exists p.primeCompl S_p).mp hSp_eq
      obtain ⟨⟨d_num, d_den⟩, hd_surj⟩ := IsLocalization.surj M d₀
      dsimp only at hd_surj
      have hd_numP : d_num ∉ P := by
        intro hdn
        have hmem_p : d₀ * algebraMap A S d_den ∈ p := by
          rw [hd_surj]; exact hlt.le hdn
        have hdd_p : algebraMap A S d_den ∉ p := fun hdd =>
          Set.disjoint_left.mp hM_disj_p d_den.2 hdd
        exact hd₀ ((hp.mem_or_mem hmem_p).resolve_right hdd_p)
      have hA_eq : algebraMap A S (d_num * r₀ * a ^ (k + n) * m₁) =
          algebraMap A S (d_num * a ^ n * m₀ * y₁) := by
        have hd_eq' : d₀ * algebraMap A S (r₀ * a ^ (k + n)) =
            d₀ * (algebraMap A S (a ^ n * m₀) * y) := by
          simpa [Submonoid.smul_def, Algebra.smul_def] using hd_eq
        have h1 : algebraMap A S (d_num * r₀ * a ^ (k + n)) =
            algebraMap A S (d_num * a ^ n * m₀) * y := by
          calc algebraMap A S (d_num * r₀ * a ^ (k + n))
              = (d₀ * algebraMap A S d_den) * algebraMap A S (r₀ * a ^ (k + n)) := by
                  rw [hd_surj]; simp only [map_mul]; ring
            _ = algebraMap A S d_den * (d₀ * algebraMap A S (r₀ * a ^ (k + n))) := by ring
            _ = algebraMap A S d_den * (d₀ * (algebraMap A S (a ^ n * m₀) * y)) := by rw [hd_eq']
            _ = (d₀ * algebraMap A S d_den) * (algebraMap A S (a ^ n * m₀) * y) := by ring
            _ = algebraMap A S (d_num * a ^ n * m₀) * y := by rw [hd_surj]; simp only [map_mul]; ring
        calc algebraMap A S (d_num * r₀ * a ^ (k + n) * m₁)
            = algebraMap A S (d_num * r₀ * a ^ (k + n)) * algebraMap A S m₁ := by rw [map_mul]
          _ = (algebraMap A S (d_num * a ^ n * m₀) * y) * algebraMap A S m₁ := by rw [h1]
          _ = algebraMap A S (d_num * a ^ n * m₀) * (algebraMap A S m₁ * y) := by ring
          _ = algebraMap A S (d_num * a ^ n * m₀) * algebraMap A S y₁ := by rw [hy₁_eq]
          _ = algebraMap A S (d_num * a ^ n * m₀ * y₁) := by rw [← map_mul]
      obtain ⟨⟨m₃, hm₃⟩, hm₃_eq⟩ := (IsLocalization.eq_iff_exists M S).mp hA_eq
      have hmemP : (m₃ * d_num * m₁) * (r₀ * a ^ (k + n)) ∈ P := by
        have h1' : m₃ * (d_num * r₀ * a ^ (k + n) * m₁) = m₃ * (d_num * a ^ n * m₀ * y₁) :=
          hm₃_eq
        have h2' : (m₃ * d_num * m₁) * (r₀ * a ^ (k + n)) = m₃ * (d_num * (a ^ n * (m₀ * y₁))) := by
          calc (m₃ * d_num * m₁) * (r₀ * a ^ (k + n))
              = m₃ * (d_num * r₀ * a ^ (k + n) * m₁) := by ring
            _ = m₃ * (d_num * a ^ n * m₀ * y₁) := h1'
            _ = m₃ * (d_num * (a ^ n * (m₀ * y₁))) := by ring
        rw [h2']
        exact P.mul_mem_left m₃ (P.mul_mem_left d_num (P.mul_mem_left (a ^ n) (P.mul_mem_left m₀ hy₁P)))
      have hdP : d_num ∉ P := hd_numP
      have hm₁P : m₁ ∉ P := fun h => Set.disjoint_left.mp hP_disj hm₁ h
      have hm₃P : m₃ ∉ P := fun h => Set.disjoint_left.mp hP_disj hm₃ h
      have ha_powP : a ^ (k + n) ∉ P := fun h => ha_P (hP.mem_of_pow_mem (k + n) h)
      exact (hP.mem_or_mem hmemP).elim
        (fun h1' => (hP.mem_or_mem h1').elim
          (fun h2' => (hP.mem_or_mem h2').elim hm₃P hdP) hm₁P)
        (fun h2' => (hP.mem_or_mem h2').elim hr₀P ha_powP)
    obtain ⟨M₀, hM₀max, hPM₀⟩ := Ideal.exists_le_maximal _ hP_Sc_ne_top
    let Q_p : Ideal S_p := M₀.comap (algebraMap S_p (Localization Sc_p))
    have hQp_prime : Q_p.IsPrime := hM₀max.isPrime.comap _
    let p₂ : Ideal S := Q_p.comap (algebraMap S S_p)
    have hp₂_prime : p₂.IsPrime := hQp_prime.comap _
    have hP_le_p₂ : P ≤ p₂.comap (algebraMap A S) := fun x hx => by
      have hx1 : algebraMap A S x ∈ P_S := Ideal.mem_map_of_mem (algebraMap A S) hx
      have hx2 : algebraMap S S_p (algebraMap A S x) ∈ P_Sp := Ideal.mem_map_of_mem (algebraMap S S_p) hx1
      exact Ideal.mem_comap.mpr (Ideal.mem_comap.mpr (hPM₀ (Ideal.mem_map_of_mem (algebraMap S_p (Localization Sc_p)) hx2)))
    have hp₂_le_p : p₂ ≤ p := by
      intro s hs
      have hM : algebraMap S_p (Localization Sc_p) (algebraMap S S_p s) ∈ M₀ := Ideal.mem_comap.mp hs
      by_contra hsp
      have huS : IsUnit (algebraMap S S_p s) :=
        IsLocalization.map_units S_p (⟨s, hsp⟩ : p.primeCompl)
      exact hM₀max.ne_top (Ideal.eq_top_of_isUnit_mem M₀ hM (huS.map _))
    have ha_not_p₂ : algebraMap A S a ∉ p₂ := fun hmem => by
      have hu : IsUnit (algebraMap S_p (Localization Sc_p) (algebraMap A S_p a)) :=
        IsLocalization.map_units (Localization Sc_p) ⟨algebraMap A S_p a, Submonoid.mem_powers _⟩
      have hM : algebraMap S_p (Localization Sc_p) (algebraMap A S_p a) ∈ M₀ := by
        rw [IsScalarTower.algebraMap_apply A S S_p]
        exact Ideal.mem_comap.mp (Ideal.mem_comap.mp hmem)
      exact hM₀max.ne_top (Ideal.eq_top_of_isUnit_mem M₀ hM hu)
    exact ⟨p₂, hp₂_prime, lt_of_le_of_ne hp₂_le_p (fun heq => ha_not_p₂ (heq ▸ ha_p)), hP_le_p₂⟩
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  -- Induction on `n : ℕ`: `p.height ≤ n → (p.comap _).height ≤ n`.
  have hle_nat : ∀ (n : ℕ) (p : Ideal S) [p.IsPrime], p.height ≤ n →
      (p.comap (algebraMap A S)).height ≤ n := by
    intro n
    induction n with
    | zero =>
      intro p _ hle
      rw [Ideal.height_le_iff]
      intro P hP hlt
      have : p.IsPrime := inferInstance
      obtain ⟨p₂, hp₂, hp₂_lt, _⟩ := hstep p P hP hlt
      have hpos : (0 : ℕ∞) < p.height :=
        lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime hp₂_lt)
      exact (not_lt_of_ge hle hpos).elim
    | succ n ih =>
      intro p _ hle
      rw [Ideal.height_le_iff]
      intro P hP hlt
      have : p.IsPrime := inferInstance
      obtain ⟨p₂, hp₂, hp₂_lt, hP_le⟩ := hstep p P hP hlt
      have hp₂_lt_succ : p₂.height < ((n + 1 : ℕ) : ℕ∞) :=
        (Ideal.height_le_iff.mp hle) p₂ hp₂ hp₂_lt
      have hp₂_le_n : p₂.height ≤ n := Order.le_of_lt_add_one hp₂_lt_succ
      have hcomap₂ : (p₂.comap (algebraMap A S)).height ≤ n := ih p₂ hp₂_le_n
      calc P.height ≤ (p₂.comap (algebraMap A S)).height := Ideal.height_mono hP_le
        _ ≤ (n : ℕ∞) := hcomap₂
        _ < ((n + 1 : ℕ) : ℕ∞) := ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
  have : q₁.IsPrime := hq₁
  by_cases htop : q₁.height = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
    have hm' : q₁.height = (m : ℕ∞) := hm.symm
    exact hm' ▸ hle_nat m q₁ (le_of_eq hm')

/-- If `B` is a finite `A`-algebra, then `Ω[A⁄B]` is a finite `A`-module (in all characteristics). -/
theorem module_finite_kaehlerDifferential
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] :
    Module.Finite A (KaehlerDifferential A B) := by
  classical
  have : Algebra.FiniteType A B := inferInstance
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  let n := s.card
  let e : Fin n ≃ {x : B // x ∈ s} := s.equivFin.symm
  let P := MvPolynomial (Fin n) A
  let f : P →ₐ[A] B := MvPolynomial.aeval (fun i : Fin n => (e i).1)
  have hf : Function.Surjective f := by
    have hrange : Set.range (fun i : Fin n => (e i).1) = (s : Set B) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    have htop : f.range = ⊤ := by
      change (MvPolynomial.aeval (fun i : Fin n => (e i).1)).range = ⊤
      rw [MvPolynomial.aeval_range, hrange, hs]
    intro y
    have hy : y ∈ f.range := by rw [htop]; trivial
    exact hy
  let : Algebra P B := f.toRingHom.toAlgebra
  have : IsScalarTower A P B := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A B a = f (MvPolynomial.C a)
    exact (f.commutes a).symm
  let b := KaehlerDifferential.mvPolynomialBasis A (Fin n)
  let φP : KaehlerDifferential A P →ₗ[P] KaehlerDifferential A B :=
    KaehlerDifferential.map A A P B
  let φ : KaehlerDifferential A P →ₗ[A] KaehlerDifferential A B := φP.restrictScalars A
  have hφD : ∀ p : P, φ (KaehlerDifferential.D A P p) = KaehlerDifferential.D A B (f p) := fun p => by
    have h1 := KaehlerDifferential.map_D (R := A) (S := A) (A := P) (B := B) p
    exact h1
  have hsurj : Function.Surjective φ := by
    intro ω
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction
      (p := fun ω _ => ω ∈ LinearMap.range φ) ?_ ?_ ?_ ?_ hω
    · rintro _ ⟨y, rfl⟩
      obtain ⟨p, rfl⟩ := hf y
      exact ⟨KaehlerDifferential.D A P p, hφD p⟩
    · exact ⟨0, map_zero _⟩
    · rintro x y _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add _ _ _⟩
    · rintro y x _ ⟨u, rfl⟩
      obtain ⟨p, rfl⟩ := hf y
      refine ⟨p • u, ?_⟩
      change φP (p • u) = f p • φP u
      rw [map_smul]
      rfl
  obtain ⟨m, pB, hpB⟩ := Module.Finite.exists_fin' A B
  let g : Fin m → B := fun j => pB (Pi.single j 1)
  have hg : ∀ y : B, ∃ c : Fin m → A, y = ∑ j : Fin m, c j • g j := fun y => by
    obtain ⟨c, rfl⟩ := hpB y
    refine ⟨c, ?_⟩
    have hc : c = ∑ j : Fin m, c j • Pi.single j (1 : A) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
  let S : Submodule A (KaehlerDifferential A B) :=
    Submodule.span A (Set.range (fun t : Fin n × Fin m => g t.2 • φ (b t.1)))
  have htop : (⊤ : Submodule A (KaehlerDifferential A B)) ≤ S := by
    intro ω _
    obtain ⟨u, rfl⟩ := hsurj ω
    rw [← b.sum_repr u, map_sum]
    refine Submodule.sum_mem S fun i _ => ?_
    have hφ_smul : φ ((b.repr u) i • b i) = f ((b.repr u) i) • φ (b i) := by
      change φP ((b.repr u) i • b i) = f ((b.repr u) i) • φP (b i)
      rw [map_smul]
      rfl
    rw [hφ_smul]
    obtain ⟨c, hc⟩ := hg (f ((b.repr u) i))
    rw [hc, Finset.sum_smul]
    refine Submodule.sum_mem S fun j _ => ?_
    rw [smul_assoc]
    exact Submodule.smul_mem S (c j) (Submodule.subset_span ⟨(i, j), rfl⟩)
  let gens : Finset (KaehlerDifferential A B) :=
    Finset.univ.image (fun t : Fin n × Fin m => g t.2 • φ (b t.1))
  refine Module.Finite.of_fg_top ⟨gens, top_unique (htop.trans ?_)⟩
  rw [Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ t)))

/-- At any prime `p` of a regular domain `A` with `p.height ≤ 1`, a finite normal domain `B`
that is formally unramified over `Localization.AtPrime p` is étale over `Localization.AtPrime p`. -/
theorem etale_atPrime_of_height_le_one
    (A B : Type*) [CommRing A] [IsRegularRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
    (p : Ideal A) (hp' : p.IsPrime) (hp : p.height ≤ 1)
    (hunram : Algebra.FormallyUnramified (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid B p.primeCompl))) :
    Algebra.Etale (Localization.AtPrime p) (Localization (Algebra.algebraMapSubmonoid B p.primeCompl)) := by
  have : p.IsPrime := hp'
  let A₁ := Localization.AtPrime p
  let B₁ := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  have : IsRegularLocalRing A₁ := IsRegularRing.isRegularLocalRing_localization p
  have : IsDomain A₁ := IsRegularLocalRing.isDomain A₁
  have : IsDomain B₁ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Algebra.algebraMapSubmonoid B p.primeCompl) B₁ (by
      intro x hx
      change x ∈ Submonoid.map (algebraMap A B) p.primeCompl at hx
      obtain ⟨r, hr, rfl⟩ := hx
      refine mem_nonZeroDivisors_of_ne_zero fun h0 => hr ?_
      have hr0 : r = 0 := FaithfulSMul.algebraMap_injective A B (h0.trans (map_zero _).symm)
      rw [hr0]
      exact p.zero_mem)
  have hdim : ringKrullDim (Localization.AtPrime p) ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
    exact WithBot.coe_le_coe.mpr hp
  have hfp : Algebra.FinitePresentation A₁ B₁ := by
    have : Algebra.FiniteType A₁ B₁ := inferInstance
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hflat : Module.Flat A₁ B₁ := by
    by_cases hf : IsField A₁
    · let : Field A₁ := hf.toField
      exact Module.Flat.of_free
    · have : IsDiscreteValuationRing A₁ :=
        isDiscreteValuationRing_of_regularLocalRing_not_isField A₁ hdim hf
      have : Module.Free A₁ B₁ := Module.free_of_finite_type_torsion_free'
      exact Module.Flat.of_free
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- If `e' j = ∑ i, T i j • e i` over a local ring `D` with `det T ∉ maximalIdeal D`
and `span D (range e) = ⊤`, then `span D (range e') = ⊤`. -/
theorem span_eq_top_of_det_not_mem_maximalIdeal
    {D M : Type*} [CommRing D] [IsLocalRing D] [AddCommGroup M] [Module D M]
    {d : ℕ} (e e' : Fin d → M) (he : Submodule.span D (Set.range e) = ⊤)
    (T : Matrix (Fin d) (Fin d) D)
    (he' : ∀ j : Fin d, e' j = ∑ i : Fin d, T i j • e i)
    (hdet : T.det ∉ maximalIdeal D) :
    Submodule.span D (Set.range e') = ⊤ := by
  have hunit_det : IsUnit T.det := by
    rwa [← IsLocalRing.notMem_maximalIdeal]
  have hunit_T : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr hunit_det
  obtain ⟨U, hU⟩ := hunit_T
  let V : Matrix (Fin d) (Fin d) D := (↑U⁻¹ : Matrix (Fin d) (Fin d) D)
  have hTV : T * V = 1 := by
    rw [← hU]
    exact Units.mul_inv U
  have hsub : Submodule.span D (Set.range e) ≤ Submodule.span D (Set.range e') := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have heq : e i = ∑ j : Fin d, V j i • e' j := by
      calc e i = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) D) k i • e k := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Matrix.one_apply_ne hki]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
        _ = ∑ k : Fin d, (∑ j : Fin d, T k j * V j i) • e k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← hTV, Matrix.mul_apply]
        _ = ∑ k : Fin d, ∑ j : Fin d, V j i • (T k j • e k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]
        _ = ∑ j : Fin d, ∑ k : Fin d, V j i • (T k j • e k) :=
            Finset.sum_comm
        _ = ∑ j : Fin d, V j i • e' j := by
            refine Finset.sum_congr rfl fun j _ => by rw [he' j, Finset.smul_sum]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact eq_top_iff.mpr (he ▸ hsub)

/-- Linear independence preservation under `e' j = b • e j + a • g j` when `t ≠ 0`,
`t • g j = ∑ i, M i j • e i`, and `det ((b * t) • I + a • M) ≠ 0`. -/
theorem linearIndependent_of_det_ne_zero
    {A B : Type*} [CommRing A] [IsDomain A] [AddCommGroup B] [Module A B]
    [Module.IsTorsionFree A B]
    {d : ℕ} (e : Fin d → B) (he : LinearIndependent A e)
    (b a t : A) (_ : t ≠ 0) (g : Fin d → B) (M : Matrix (Fin d) (Fin d) A)
    (hg : ∀ j : Fin d, t • g j = ∑ i : Fin d, M i j • e i)
    (e' : Fin d → B) (he' : ∀ j : Fin d, e' j = b • e j + a • g j)
    (hdet : (Matrix.scalar (Fin d) (b * t) + a • M).det ≠ 0) :
    LinearIndependent A e' := by
  rw [Fintype.linearIndependent_iff] at he ⊢
  intro x hx
  let N : Matrix (Fin d) (Fin d) A := Matrix.scalar (Fin d) (b * t) + a • M
  have hmul0 : N.mulVec x = 0 := by
    ext i
    have h0 : ∑ k : Fin d, (N.mulVec x k) • e k = 0 := by
      have ht0 : t • ∑ j : Fin d, x j • e' j = 0 := by rw [hx, smul_zero]
      have hlhs : t • ∑ j : Fin d, x j • e' j = ∑ k : Fin d, (N.mulVec x k) • e k := by
        rw [Finset.smul_sum]
        calc ∑ j : Fin d, t • (x j • e' j)
            = ∑ j : Fin d, ((b * t * x j) • e j + (a * x j) • (t • g j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hdist : t • (x j • (b • e j)) + t • (x j • (a • g j)) = t • (x j • e' j) := by
                  rw [← smul_add, ← smul_add, he' j]
                rw [← hdist]
                refine congrArg₂ (· + ·) ?_ ?_
                · calc t • (x j • (b • e j)) = (t * (x j * b)) • e j := by rw [← smul_smul, ← smul_smul]
                    _ = (b * t * x j) • e j := by congr 1; ring
                · calc t • (x j • (a • g j)) = (t * (x j * a)) • g j := by rw [← smul_smul, ← smul_smul]
                    _ = ((a * x j) * t) • g j := by congr 1; ring
                    _ = (a * x j) • (t • g j) := by rw [smul_smul]
          _ = ∑ j : Fin d, ((b * t * x j) • e j + ∑ k : Fin d, (a * x j * M k j) • e k) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hg j, Finset.smul_sum]
                congr 1
                refine Finset.sum_congr rfl fun k _ => smul_smul (a * x j) (M k j) (e k)
          _ = (∑ j : Fin d, (b * t * x j) • e j) +
                ∑ k : Fin d, (∑ j : Fin d, a * M k j * x j) • e k := by
                rw [Finset.sum_add_distrib]
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_smul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [show a * M k j * x j = (a * x j) * M k j by ring, ← smul_smul]
          _ = ∑ k : Fin d, (N.mulVec x k) • e k := by
                have hterm : ∀ k : Fin d,
                    (b * t * x k) • e k + (∑ j : Fin d, a * M k j * x j) • e k =
                      (N.mulVec x k) • e k := fun k => by
                  rw [← add_smul]
                  congr 1
                  have hsplit : ∀ (f : Fin d → A),
                      ∑ j : Fin d, f j = f k + ∑ j ∈ Finset.univ.erase k, f j :=
                    fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
                  simp only [N, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.scalar_apply,
                    Matrix.smul_apply, smul_eq_mul]
                  rw [hsplit (fun j => (Matrix.diagonal (fun _ : Fin d => b * t) k j + a * M k j) * x j),
                    hsplit (fun j => a * M k j * x j)]
                  simp only [Matrix.diagonal_apply_eq]
                  rw [add_mul (b * t), add_assoc (b * t * x k)]
                  congr 1
                  apply congrArg (a * M k k * x k + ·)
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
                  rw [Matrix.diagonal_apply_ne _ hne]
                  ring
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => hterm k
      rw [← hlhs]
      exact ht0
    exact he (N.mulVec x) h0 i
  intro i
  have hadj : N.adjugate.mulVec (N.mulVec x) i = N.det * x i := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  rw [hmul0, Matrix.mulVec_zero, Pi.zero_apply] at hadj
  exact (mul_eq_zero.mp hadj.symm).resolve_left hdet

/-- A monic polynomial of degree `d` over a domain `A` cannot vanish on all `b₀ ^ N * t`
for `N₀ ≤ N ≤ N₀ + d` when `b₀` is a non-unit non-zero-divisor and `t ≠ 0`. -/
theorem exists_pow_mul_eval_ne_zero_of_monic
    {A : Type*} [CommRing A] [IsDomain A] {d : ℕ} (Q : Polynomial A) (hQ : Q.Monic)
    (hdeg : Q.natDegree = d) {b₀ t : A} (hb₀ : b₀ ≠ 0) (hb₀_nu : ¬ IsUnit b₀)
    (ht : t ≠ 0) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ N ≤ N₀ + d ∧ Q.eval (b₀ ^ N * t) ≠ 0 := by
  classical
  by_contra hnone
  push Not at hnone
  let K := FractionRing A
  have hKQ_ne : Q.map (algebraMap A K) ≠ 0 := (hQ.map (algebraMap A K)).ne_zero
  have hKQ_deg : (Q.map (algebraMap A K)).natDegree ≤ d :=
    le_trans Polynomial.natDegree_map_le (le_of_eq hdeg)
  let f : Fin (d + 1) → K := fun i => algebraMap A K (b₀ ^ (N₀ + i.1) * t)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : b₀ ^ (N₀ + i.1) * t = b₀ ^ (N₀ + j.1) * t :=
      IsFractionRing.injective A K hij
    have h2 : b₀ ^ (N₀ + i.1) = b₀ ^ (N₀ + j.1) := mul_right_cancel₀ ht h1
    have haux : ∀ a b : ℕ, a < b → b₀ ^ a = b₀ ^ b → False := fun a b hlt hab => by
      have hsub : b₀ ^ b = b₀ ^ a * b₀ ^ (b - a) := by
        rw [← pow_add, show a + (b - a) = b by omega]
      rw [hsub] at hab
      have h1 : b₀ ^ (b - a) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ hb₀) (hab.symm.trans (mul_one _).symm)
      have hmul : b₀ * b₀ ^ (b - a - 1) = 1 := by
        rw [← pow_succ', show b - a - 1 + 1 = b - a by omega]
        exact h1
      exact hb₀_nu (isUnit_iff_exists_inv.mpr ⟨b₀ ^ (b - a - 1), hmul⟩)
    have h3 : (N₀ + i.1 : ℕ) = (N₀ + j.1 : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact haux (N₀ + i.1) (N₀ + j.1) hlt h2
      · exact haux (N₀ + j.1) (N₀ + i.1) hlt h2.symm
    exact Fin.ext (by omega)
  have hroot : ∀ i : Fin (d + 1), (Q.map (algebraMap A K)).IsRoot (f i) := fun i => by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    have hhom := Polynomial.hom_eval₂ Q (RingHom.id A) (algebraMap A K) (b₀ ^ (N₀ + i.1) * t)
    rw [RingHom.comp_id] at hhom
    change Polynomial.eval₂ (algebraMap A K) (algebraMap A K (b₀ ^ (N₀ + i.1) * t)) Q = 0
    rw [← hhom]
    change algebraMap A K (Q.eval (b₀ ^ (N₀ + i.1) * t)) = 0
    rw [hnone (N₀ + i.1) (by omega) (by omega), map_zero]
  have hsub : (Finset.univ.image f).val ⊆ (Q.map (algebraMap A K)).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (Polynomial.mem_roots hKQ_ne).mpr (hroot i)
  have hle1 : d + 1 ≤ (Q.map (algebraMap A K)).roots.toFinset.card := by
    have hcard1 : (Finset.univ.image f).card = d + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hsub' : Finset.univ.image f ⊆ (Q.map (algebraMap A K)).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset]
      exact hsub (Finset.mem_val.mpr hx)
    rw [← hcard1]
    exact Finset.card_le_card hsub'
  have hle2 : (Q.map (algebraMap A K)).roots.toFinset.card ≤ d :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hKQ_deg)
  omega

/-- If a single `u : S` annihilates every element of `Q`, then `LocalizedModule S Q` is subsingleton. -/
theorem subsingleton_localizedModule_of_exists_smul_zero
    {A Q : Type*} [CommRing A] [AddCommGroup Q] [Module A Q]
    (S : Submonoid A) (u : S) (hu : ∀ q : Q, u.1 • q = 0) :
    Subsingleton (LocalizedModule S Q) := by
  refine ⟨fun z₁ z₂ => ?_⟩
  have hz : ∀ z : LocalizedModule S Q, z = 0 := fun z => by
    induction z using LocalizedModule.induction_on with
    | h q s =>
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
      refine ⟨u, ?_⟩
      simp [Submonoid.smul_def, hu q]
  rw [hz z₁, hz z₂]

/-- Determinant of a block-diagonal matrix indexed by a sigma type `Σ i, κ i` equals the product
of the determinants of its diagonal blocks. -/
theorem det_blockDiagonal_sigma
    {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (M : Matrix (Σ i : ι, κ i) (Σ i : ι, κ i) K)
    (hM : ∀ (i j : ι) (k : κ i) (l : κ j), i ≠ j → M ⟨i, k⟩ ⟨j, l⟩ = 0) :
    M.det = ∏ i : ι, (Matrix.of fun k l : κ i => M ⟨i, k⟩ ⟨i, l⟩).det := by
  classical
  suffices h : ∀ (n : ℕ) (κ : Fin n → Type _) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
      (N : Matrix (Σ i : Fin n, κ i) (Σ i : Fin n, κ i) K),
      (∀ (i j : Fin n) (k : κ i) (l : κ j), i ≠ j → N ⟨i, k⟩ ⟨j, l⟩ = 0) →
      N.det = ∏ i : Fin n, (Matrix.of fun k l : κ i => N ⟨i, k⟩ ⟨i, l⟩).det by
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let e_ : (Σ j : Fin (Fintype.card ι), κ (e.symm j)) ≃ (Σ i : ι, κ i) :=
      Equiv.sigmaCongr e.symm (fun _ => Equiv.refl _)
    rw [← Equiv.prod_comp e.symm, ← Matrix.det_submatrix_equiv_self e_ M]
    exact h (Fintype.card ι) (fun j => κ (e.symm j)) (M.submatrix e_ e_)
      (fun i j k l hij => hM (e.symm i) (e.symm j) k l (fun heq => hij (e.symm.injective heq)))
  intro n
  induction n with
  | zero =>
    intro κ _ _ N _
    have : IsEmpty (Σ i : Fin 0, κ i) := ⟨fun ⟨i, _⟩ => Fin.elim0 i⟩
    simp [Matrix.det_isEmpty]
  | succ m ih =>
    intro κ _ _ N hN
    rw [Fin.prod_univ_succ]
    let e : (Σ i : Fin m, κ i.succ) ⊕ κ 0 ≃ Σ i : Fin (m + 1), κ i :=
      { toFun := fun x => match x with
          | Sum.inl ⟨i, k⟩ => ⟨i.succ, k⟩
          | Sum.inr k => ⟨0, k⟩
        invFun := fun x => match x with
          | ⟨⟨0, _⟩, k⟩ => Sum.inr k
          | ⟨⟨j + 1, hj⟩, k⟩ => Sum.inl ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, k⟩
        left_inv := fun x => by cases x with | inl p => rfl | inr k => rfl
        right_inv := fun x => by
          rcases x with ⟨⟨j, hj⟩, k⟩
          cases j with
          | zero => rfl
          | succ j => rfl }
    rw [← Matrix.det_submatrix_equiv_self e N]
    let A : Matrix (Σ i : Fin m, κ i.succ) (Σ i : Fin m, κ i.succ) K :=
      Matrix.of fun u v => N ⟨u.1.succ, u.2⟩ ⟨v.1.succ, v.2⟩
    let B : Matrix (Σ i : Fin m, κ i.succ) (κ 0) K :=
      Matrix.of fun u v => N ⟨u.1.succ, u.2⟩ ⟨0, v⟩
    let D : Matrix (κ 0) (κ 0) K :=
      Matrix.of fun u v => N ⟨0, u⟩ ⟨0, v⟩
    have hblocks : N.submatrix e e = Matrix.fromBlocks A B 0 D := by
      ext x y
      cases x with
      | inl u =>
        cases y with
        | inl v => rfl
        | inr v => rfl
      | inr u =>
        cases y with
        | inl v => exact hN 0 v.1.succ u v.2 (Fin.succ_ne_zero v.1).symm
        | inr v => rfl
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁,
      ih (fun i : Fin m => κ i.succ) A (fun i j k l hij => hN i.succ j.succ k l (Fin.succ_injective _ |>.ne hij)),
      mul_comm]
    rfl

/-- The discriminant of a finite product of algebras with respect to a product basis equals the
product of the discriminants of the factors. -/
theorem discr_pi_eq_prod
    (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ i, CommRing (E i)] [∀ i, Algebra K (E i)]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Module.Basis (κ i) K (E i)) :
    Algebra.discr K (Pi.basis b) = ∏ i : ι, Algebra.discr K (b i) := by
  classical
  rw [Algebra.discr_def, det_blockDiagonal_sigma]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Algebra.discr_def]
    congr 1
    ext k l
    simp only [Matrix.of_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have hmul : (Pi.basis b ⟨i, k⟩ : ∀ j, E j) * Pi.basis b ⟨i, l⟩ =
        Pi.single i (b i k * b i l) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [Pi.basis_apply, Pi.single_eq_same]
      · simp [Pi.basis_apply, Pi.single_eq_of_ne hj]
    rw [hmul, OAI.NumberTheory.PadicHodge.PeriodInvariants.FiniteProductTrace.of_basis K E b]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro i j k l hij
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have hmul : (Pi.basis b ⟨i, k⟩ : ∀ j, E j) * Pi.basis b ⟨j, l⟩ = 0 := by
      ext m
      by_cases hmi : m = i
      · subst hmi; simp [Pi.basis_apply, Pi.single_eq_of_ne hij]
      · simp [Pi.basis_apply, Pi.single_eq_of_ne hmi]
    rw [hmul, map_zero]

/-- Under a `K`-algebra isomorphism `e : L ≃ₐ[K] ∀ i, E i` over a field `K`, the discriminant of a
basis `b` of `L` equals `u ^ 2 * ∏ i, Algebra.discr K (Module.finBasis K (E i))` for a nonzero
`u : K` (the change-of-basis determinant). -/
theorem discr_eq_sq_mul_prod_of_algEquiv_pi
    (K : Type*) [Field K] {L : Type*} [CommRing L] [Algebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ i, CommRing (E i)] [∀ i, Algebra K (E i)]
    [∀ i, Module.Finite K (E i)] [∀ i, Module.Free K (E i)]
    (e : L ≃ₐ[K] ∀ i : ι, E i) :
    ∃ u : K, u ≠ 0 ∧
      Algebra.discr K b = u ^ 2 * ∏ i : ι, Algebra.discr K (Module.finBasis K (E i)) := by
  classical
  let b' := Pi.basis fun i : ι => Module.finBasis K (E i)
  let n := Fintype.card (Σ i : ι, Fin (Module.finrank K (E i)))
  have hcard : Fintype.card (Fin d) = Fintype.card (Σ i : ι, Fin (Module.finrank K (E i))) := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 := Module.finrank_eq_card_basis b'
    have h3 := LinearEquiv.finrank_eq e.toLinearEquiv
    rw [← h1, h3, h2]
  have hd_eq : d = n := by simpa [n] using hcard
  let σ : Fin d ≃ Fin n := finCongr hd_eq
  let b'_fin : Module.Basis (Fin d) K (∀ i : ι, E i) :=
    b'.reindex (σ.trans (Fintype.equivFin _).symm).symm
  let M : Matrix (Fin d) (Fin d) K := fun i j => b'_fin.repr (e (b j)) i
  have hrepr : ∀ j : Fin d, e (b j) = ∑ i : Fin d, M i j • b'_fin i := fun j => by
    simpa [M, b'_fin] using (b'_fin.sum_repr (e (b j))).symm
  have hMdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin d, c j • e (b j) = 0 := by
      calc ∑ j : Fin d, c j • e (b j)
          = ∑ j : Fin d, c j • ∑ i : Fin d, M i j • b'_fin i := by
              refine Finset.sum_congr rfl fun j _ => by rw [hrepr j]
        _ = ∑ j : Fin d, ∑ i : Fin d, (c j * M i j) • b'_fin i := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
        _ = ∑ i : Fin d, ∑ j : Fin d, (M i j * c j) • b'_fin i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [mul_comm]
        _ = ∑ i : Fin d, (∑ j : Fin d, M i j * c j) • b'_fin i := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
        _ = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hi : M.mulVec c i = 0 := congrFun hc i
              simp only [Matrix.mulVec, dotProduct] at hi
              rw [hi, zero_smul]
    have hsum' : e (∑ j : Fin d, c j • b j) = 0 := by
      simpa [map_sum, map_smul] using hsum
    have hsum0 : ∑ j : Fin d, c j • b j = 0 := e.injective (hsum'.trans (map_zero e).symm)
    have hc0 : ∀ j, c j = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hsum0
    exact hc_ne (funext hc0)
  have htr : Algebra.traceMatrix K (e ∘ b) = M.transpose * Algebra.traceMatrix K b'_fin * M := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Function.comp_apply]
    have hmul : e (b i) * e (b j) =
        ∑ l : Fin d, ∑ k : Fin d, (M k i * M l j) • (b'_fin k * b'_fin l) := by
      rw [hrepr i, hrepr j, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_smul_comm]
    rw [hmul, map_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hdiscr_b' : Algebra.discr K b'_fin = Algebra.discr K b' := by
    rw [Algebra.discr_def, Algebra.discr_def]
    rw [← Matrix.det_submatrix_equiv_self (σ.trans (Fintype.equivFin _).symm)
      (Algebra.traceMatrix K b')]
    congr 1
    ext i j
    simp [b'_fin]
  refine ⟨M.det, hMdet, ?_⟩
  rw [Algebra.discr_eq_discr_of_algEquiv b e, Algebra.discr_def, htr, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, ← Algebra.discr_def, hdiscr_b', discr_pi_eq_prod]
  ring

/-- Base change of the trace discriminant: for any commutative `R`-algebra `S`, the discriminant
of the base-changed basis `b.baseChange S` of `S ⊗[R] B` is `algebraMap R S (Algebra.discr R b)`. -/
theorem discr_baseChange
    (R S B : Type*) [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R B) :
    Algebra.discr S (b.baseChange S : Module.Basis ι S (S ⊗[R] B)) =
      algebraMap R S (Algebra.discr R b) := by
  let bS : Module.Basis ι S (S ⊗[R] B) := b.baseChange S
  have hbS_apply : ∀ i : ι, bS i = (1 : S) ⊗ₜ[R] b i := fun i => by
    simp [bS, Module.Basis.baseChange_apply]
  have hbS_repr : ∀ (s : S) (x : B) (i : ι), bS.repr (s ⊗ₜ[R] x) i = algebraMap R S (b.repr x i) * s :=
    fun s x i => by
      change (b.baseChange S).repr (s ⊗ₜ[R] x) i = algebraMap R S (b.repr x i) * s
      rw [Module.Basis.baseChange_repr_tmul, ← Algebra.smul_def]
  have htr : ∀ x : B, Algebra.trace S (S ⊗[R] B) (1 ⊗ₜ[R] x) = algebraMap R S (Algebra.trace R B x) := by
    intro x
    rw [Algebra.trace_eq_matrix_trace bS, Algebra.trace_eq_matrix_trace b]
    have hmat : Algebra.leftMulMatrix bS (1 ⊗ₜ[R] x) =
        (algebraMap R S).mapMatrix (Algebra.leftMulMatrix b x) := by
      ext i j
      simp only [Algebra.leftMulMatrix_eq_repr_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
      have h1 : (1 : S) ⊗ₜ[R] x * bS j = (1 : S) ⊗ₜ[R] (x * b j) := by
        rw [hbS_apply j, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [h1, hbS_repr 1 (x * b j) i, mul_one]
    rw [hmat]
    exact (AddMonoidHom.map_trace (algebraMap R S).toAddMonoidHom _).symm
  change (Algebra.traceMatrix S bS).det = algebraMap R S (Algebra.traceMatrix R b).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  have hmul : (bS i : S ⊗[R] B) * bS j = (1 : S) ⊗ₜ[R] (b i * b j) := by
    rw [hbS_apply i, hbS_apply j, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hmul]
  exact htr (b i * b j)

/-- Over a field `K`, any finite formally étale `K`-algebra has nonzero trace discriminant in
any finite `K`-basis. -/
theorem discr_ne_zero_of_formallyEtale_field
    (K L : Type*) [Field K] [CommRing L] [Algebra K L] [Module.Finite K L]
    [Algebra.FormallyEtale K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) :
    Algebra.discr K b ≠ 0 := by
  classical
  have : Algebra.EssFiniteType K L := inferInstance
  obtain ⟨κ, hκ, E, hE_field, hE_alg, e, hE_sep⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod (K := K) (A := L)).mp inferInstance
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : ∀ i, Field (E i) := hE_field
  let _ : ∀ i, Algebra K (E i) := hE_alg
  have : ∀ i, Algebra.IsSeparable K (E i) := hE_sep
  have : Module.Finite K (∀ i, E i) := Module.Finite.equiv e.toLinearEquiv
  have : ∀ i, Module.Finite K (E i) := fun i =>
    Module.Finite.of_surjective ((LinearMap.proj i).comp e.toLinearMap) fun y =>
      ⟨e.symm (Pi.single i y), by simp⟩
  obtain ⟨u, hu, heq⟩ := discr_eq_sq_mul_prod_of_algEquiv_pi K b E e
  rw [heq]
  refine mul_ne_zero (pow_ne_zero 2 hu) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  exact (Algebra.discr_isUnit_of_basis K (Module.finBasis K (E i))).ne_zero

/-- If `B` is a finite free algebra over a Noetherian domain `R` and `B_p` is étale over `R_p`
at a prime `p` of `R`, then the discriminant `Algebra.discr R b` does not lie in `p`. -/
theorem discr_notMem_of_etale_atPrime
    (R B : Type*) [CommRing R] [IsNoetherianRing R] [IsDomain R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
    [FaithfulSMul R B]
    {d : ℕ} (b : Module.Basis (Fin d) R B)
    (p : Ideal R) (hp : p.IsPrime)
    (het : Algebra.Etale (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid B p.primeCompl))) :
    Algebra.discr R b ∉ p := by
  classical
  have : p.IsPrime := hp
  let R_p := Localization.AtPrime p
  let B_p := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  let k := ResidueField R_p
  let B_k := k ⊗[R_p] B_p
  have : Algebra.Etale k B_k := inferInstance
  have : Module.Finite k B_k := inferInstance
  have : Module.Free R_p B_p := Module.Free.of_basis (b.localizationLocalization R_p p.primeCompl B_p)
  let b_p : Module.Basis (Fin d) R_p B_p := b.localizationLocalization R_p p.primeCompl B_p
  let b_k : Module.Basis (Fin d) k B_k := b_p.baseChange k
  have hdiscr_ne : Algebra.discr k b_k ≠ 0 :=
    discr_ne_zero_of_formallyEtale_field k B_k b_k
  rw [discr_baseChange R_p k B_p b_p,
    Algebra.discr_localizationLocalization R p.primeCompl B_p b] at hdiscr_ne
  intro hmem
  apply hdiscr_ne
  rw [← IsScalarTower.algebraMap_apply R R_p k]
  have hmem_p : algebraMap R R_p (Algebra.discr R b) ∈ maximalIdeal R_p := by
    change algebraMap R (Localization.AtPrime p) (Algebra.discr R b) ∈ maximalIdeal (Localization.AtPrime p)
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hmem
  exact (IsLocalRing.residue_eq_zero_iff (algebraMap R R_p (Algebra.discr R b))).mpr hmem_p

/-- If `B` is a finite free algebra over a Noetherian local ring `R` whose trace discriminant is
a unit in `R`, then `B` is formally unramified over `R`. -/
theorem formallyUnramified_of_discr_isUnit
    (R B : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
    (hunit : IsUnit (Algebra.discr R (Module.finBasis R B))) :
    Algebra.FormallyUnramified R B := by
  classical
  let d := Module.finrank R B
  let b : Module.Basis (Fin d) R B := Module.finBasis R B
  have hunit_b : IsUnit (Algebra.discr R b) := hunit
  let m := maximalIdeal R
  let k := R ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  let B_k := k ⊗[R] B
  let b_k : Module.Basis (Fin d) k B_k := b.baseChange k
  have hdiscr_ne : Algebra.discr k b_k ≠ 0 := by
    rw [discr_baseChange R k B b]
    intro h0
    exact (IsLocalRing.notMem_maximalIdeal.mpr hunit_b)
      ((Submodule.Quotient.mk_eq_zero m).mp h0)
  -- Step 1: `B_k` is reduced because nilpotent elements have zero trace against all basis elements.
  have : IsReduced B_k := by
    constructor
    intro x hx
    obtain ⟨n, hn⟩ := hx
    let c : Fin d → k := fun j => b_k.repr x j
    have hx_sum : x = ∑ j : Fin d, c j • b_k j := (b_k.sum_repr x).symm
    have hmul0 : (Algebra.traceMatrix k b_k).mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        Pi.zero_apply]
      cases n with
      | zero =>
        rw [pow_zero] at hn
        have hx0 : x = 0 := by rw [← one_mul x, show (1 : B_k) = 0 from hn, zero_mul]
        simp [hx0, c]
      | succ m' =>
        have hnil_bx : (b_k i * x) ^ (m' + 1) = 0 := by rw [mul_pow, hn, mul_zero]
        have hleft_mul : ∀ y z : B_k,
            Algebra.leftMulMatrix b_k (y * z) =
              Algebra.leftMulMatrix b_k y * Algebra.leftMulMatrix b_k z := fun y z => by
          ext p q
          simp only [Algebra.leftMulMatrix_eq_repr_mul, Matrix.mul_apply]
          conv_lhs => rw [mul_assoc, ← b_k.sum_repr (z * b_k q), Finset.mul_sum]
          simp only [mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
            Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        have hleft_one : Algebra.leftMulMatrix b_k 1 = 1 := by
          ext p q
          simp [Algebra.leftMulMatrix_eq_repr_mul, Matrix.one_apply, Finsupp.single_apply, eq_comm]
        have hmat_pow_n : ∀ r : ℕ, (Algebra.leftMulMatrix b_k (b_k i * x)) ^ r =
            Algebra.leftMulMatrix b_k ((b_k i * x) ^ r) := fun r => by
          induction r with
          | zero => exact hleft_one.symm
          | succ r ihr =>
            rw [pow_succ, ihr, pow_succ, hleft_mul ((b_k i * x) ^ r)]
        have hmat_pow : (Algebra.leftMulMatrix b_k (b_k i * x)) ^ (m' + 1) = 0 := by
          rw [hmat_pow_n (m' + 1), hnil_bx]
          ext p q
          simp [Algebra.leftMulMatrix_eq_repr_mul]
        have htr0 : Algebra.trace k B_k (b_k i * x) = 0 := by
          rw [Algebra.trace_eq_matrix_trace b_k]
          exact (Matrix.isNilpotent_trace_of_isNilpotent ⟨m' + 1, hmat_pow⟩).eq_zero
        have hlin : b_k i * x = ∑ j : Fin d, c j • (b_k i * b_k j) := by
          rw [hx_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
        rw [← htr0, hlin, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdiscr_ne hmul0
    rw [hx_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : c j = 0 := congrFun hc0 j
    rw [hj, zero_smul]
  -- Step 2: Artinian reduced `k`-algebra `B_k` splits as a finite product of fields.
  have : IsArtinianRing B_k := IsArtinianRing.of_finite k B_k
  let e : B_k ≃ₐ[k] ∀ I : MaximalSpectrum B_k, B_k ⧸ I.asIdeal :=
    (IsArtinianRing.equivPi B_k).restrictScalars k
  let E : MaximalSpectrum B_k → Type _ := fun I => B_k ⧸ I.asIdeal
  have : Finite (MaximalSpectrum B_k) := by
    have hmin : ∀ I : MaximalSpectrum B_k, I.asIdeal ∈ minimalPrimes B_k := fun I =>
      IsArtinianRing.mem_minimalPrimes (I := ⊥) (p := I.asIdeal) bot_le
    let _ : Finite (minimalPrimes B_k) :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing B_k ⊥).to_subtype
    exact Finite.of_injective
      (fun I : MaximalSpectrum B_k => (⟨I.asIdeal, hmin I⟩ : minimalPrimes B_k))
      (fun _ _ h => MaximalSpectrum.ext (congrArg Subtype.val h))
  have hsep_all : ∀ I : MaximalSpectrum B_k, Algebra.IsSeparable k (E I) := by
    let _ : Fintype (MaximalSpectrum B_k) := Fintype.ofFinite _
    let _ : ∀ I, Algebra k (E I) := fun I => inferInstance
    let _ : ∀ I, Field (E I) := fun I => IsArtinianRing.fieldOfSubtypeIsMaximal (R := B_k) I
    have : Module.Finite k (∀ I, E I) := Module.Finite.equiv e.toLinearEquiv
    have : ∀ I, Module.Finite k (E I) := fun I =>
      Module.Finite.of_surjective ((LinearMap.proj I).comp e.toLinearMap) fun y =>
        ⟨e.symm (Pi.single I y), by simp⟩
    obtain ⟨u, _, heq⟩ := discr_eq_sq_mul_prod_of_algEquiv_pi k b_k E e
    have hprod_ne : ∏ I : MaximalSpectrum B_k, Algebra.discr k (Module.finBasis k (E I)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      exact hdiscr_ne heq
    intro I
    by_contra hnot
    have htr0 : Algebra.trace k (E I) = 0 := Algebra.trace_eq_zero_of_not_isSeparable hnot
    have hdet0 : Algebra.discr k (Module.finBasis k (E I)) = 0 := by
      rw [Algebra.discr_def]
      have hmat0 : Algebra.traceMatrix k (Module.finBasis k (E I)) = 0 := by
        ext i j
        simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, htr0]
      let _ : Nonempty (Fin (Module.finrank k (E I))) := ⟨⟨0, Module.finrank_pos⟩⟩
      rw [hmat0, Matrix.det_zero]
    exact Finset.prod_ne_zero_iff.mp hprod_ne I (Finset.mem_univ I) hdet0
  -- Step 3: Every field factor `E I` is separable over `k`, hence `B_k` is formally étale over `k`.
  have : Algebra.FormallyEtale k B_k := by
    let _ : ∀ I, Algebra k (E I) := fun I => inferInstance
    let _ : ∀ I, Field (E I) := fun I => IsArtinianRing.fieldOfSubtypeIsMaximal (R := B_k) I
    have : ∀ I, Algebra.FormallyEtale k (E I) := fun I =>
      @Algebra.FormallyEtale.of_isSeparable k (E I) _ _ _ (hsep_all I)
    have : Algebra.FormallyEtale k (∀ I, E I) := (Algebra.FormallyEtale.pi_iff E).mpr ‹_›
    exact Algebra.FormallyEtale.of_equiv e.symm
  -- Step 4: By Nakayama's lemma, `Ω[B⁄R] = 0`, hence `Algebra.FormallyUnramified R B`.
  let _ : Algebra B B_k := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R B B_k := IsScalarTower.of_algebraMap_eq fun x => by
    change Ideal.Quotient.mk m x ⊗ₜ[R] (1 : B) = (1 : k) ⊗ₜ[R] algebraMap R B x
    calc Ideal.Quotient.mk m x ⊗ₜ[R] (1 : B)
        = (Ideal.Quotient.mk m x • (1 : k)) ⊗ₜ[R] (1 : B) := by rw [smul_eq_mul, mul_one]
      _ = Ideal.Quotient.mk m x • ((1 : k) ⊗ₜ[R] (1 : B)) := by rw [TensorProduct.smul_tmul']
      _ = (1 : k) ⊗ₜ[R] (x • (1 : B)) := TensorProduct.smul_tmul x (1 : k) (1 : B)
      _ = (1 : k) ⊗ₜ[R] algebraMap R B x := by rw [Algebra.smul_def, mul_one]
  have : IsScalarTower R k B_k := inferInstance
  have : Algebra.IsPushout R k B B_k := inferInstance
  let eΩ : (k ⊗[R] KaehlerDifferential R B) ≃ₗ[k] KaehlerDifferential k B_k :=
    KaehlerDifferential.tensorKaehlerEquivBase R k B B_k
  have hsub_k : Subsingleton (KaehlerDifferential k B_k) :=
    (Algebra.formallyUnramified_iff k B_k).mp inferInstance
  have hsub_tens : Subsingleton (k ⊗[R] KaehlerDifferential R B) :=
    (Equiv.subsingleton_congr eΩ.symm.toEquiv).mp hsub_k
  have : Module.Finite R (KaehlerDifferential R B) := module_finite_kaehlerDifferential R B
  let eQ := TensorProduct.quotTensorEquivQuotSMul (KaehlerDifferential R B) m
  have hle : (⊤ : Submodule R (KaehlerDifferential R B)) ≤ m • ⊤ := by
    intro ω _
    have h1 : (1 : k) ⊗ₜ[R] ω = 0 := Subsingleton.eq_zero _
    have h2 : Ideal.Quotient.mk m (1 : R) ⊗ₜ[R] ω = 0 := by simpa using h1
    have h3 : eQ (Ideal.Quotient.mk m (1 : R) ⊗ₜ[R] ω) = 0 := by rw [h2, map_zero]
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h3
    exact (Submodule.Quotient.mk_eq_zero _).mp h3
  have htop_bot : (⊤ : Submodule R (KaehlerDifferential R B)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m (⊤ : Submodule R (KaehlerDifferential R B))
      Module.Finite.fg_top hle (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  exact (Algebra.formallyUnramified_iff R B).mpr
    ((subsingleton_iff_forall_eq 0).mpr fun ω =>
      (Submodule.mem_bot R).mp (htop_bot ▸ Submodule.mem_top))

/-- Over a regular local domain `R` of Krull dimension `≤ 2`, any finite integrally closed domain
`B` with `FaithfulSMul R B` is free as an `R`-module (via `B / π B` torsion-free over the
dim `≤ 1` regular local ring `R / (π)` and `Module.free_quotSMulTop_iff_free`). -/
theorem module_free_of_regularLocalRing_dim_le_two
    (R B : Type*) [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    (hdimR : ringKrullDim R ≤ 2)
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B] [IsIntegrallyClosed B]
    [FaithfulSMul R B] :
    Module.Free R B := by
  by_cases hnf : IsField R
  · let _ : Field R := hnf.toField
    exact inferInstance
  · have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
    have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
    have : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
    have : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
    have : Algebra.HasGoingDown R B := inferInstance
    obtain ⟨π, hπm, hπm2, _⟩ := IsRegularLocalRing.exists_parameter R hnf
    have hπp : Prime π := IsRegularLocalRing.prime_of_parameter R π hπm hπm2
    let R' := R ⧸ Ideal.span {π}
    have : IsRegularLocalRing R' := IsRegularLocalRing.quotient_singleton hπm hπm2
    have : IsDomain R' := IsRegularLocalRing.isDomain R'
    have hdimR' : ringKrullDim R' ≤ 1 := by
      have h12 : ringKrullDim R = 1 + ringKrullDim R' := by
        rw [IsRegularLocalRing.dim_eq R, IsRegularLocalRing.dim_eq R',
          IsLocalRing.embeddingDim_quotient_singleton π hπm hπm2, Nat.cast_add, Nat.cast_one]
      rw [h12] at hdimR
      cases hd : ringKrullDim R' with
      | bot => exact bot_le
      | coe a =>
        rw [hd] at hdimR
        have ha : (1 : ℕ∞) + a ≤ 2 := by
          have hdimR' : (((1 : ℕ∞) + a : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := by
            simpa [WithBot.coe_add] using hdimR
          exact WithBot.coe_le_coe.mp hdimR'
        have ha1 : a ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have h2 : (2 : ℕ∞) ≤ a := Order.add_one_le_of_lt hgt
          have h3 : (3 : ℕ∞) ≤ 1 + a := by
            calc (3 : ℕ∞) = 1 + 2 := rfl
              _ ≤ 1 + a := add_le_add le_rfl h2
          exact not_lt_of_ge ha (lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) h3)
        exact WithBot.coe_le_coe.mpr ha1
    have : IsPrincipalIdealRing R' := by
      by_cases hnf' : IsField R'
      · let _ : Field R' := hnf'.toField
        exact inferInstance
      · have : IsDiscreteValuationRing R' :=
          isDiscreteValuationRing_of_regularLocalRing_not_isField R' hdimR' hnf'
        exact inferInstance
    have hreg : IsSMulRegular B π := fun x y hxy => by
      have hπB : algebraMap R B π ≠ 0 := fun h =>
        hπp.ne_zero (FaithfulSMul.algebraMap_injective R B (h.trans (map_zero _).symm))
      dsimp only at hxy
      rw [Algebra.smul_def, Algebra.smul_def] at hxy
      exact mul_left_cancel₀ hπB hxy
    have : Module.FinitePresentation R B := Module.finitePresentation_of_finite R B
    have hπ_jac : π ∈ (⊥ : Ideal R).jacobson := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact hπm
    refine (Module.free_quotSMulTop_iff_free R B hπ_jac hreg).mp ?_
    have : Module.Finite R' (QuotSMulTop π B) :=
      Module.Finite.of_restrictScalars_finite R R' (QuotSMulTop π B)
    have : NoZeroSMulDivisors R' (QuotSMulTop π B) := by
      refine ⟨fun {r} {m} hrm => ?_⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      have hsmul : Ideal.Quotient.mk (Ideal.span {π}) c •
          (Submodule.Quotient.mk b : QuotSMulTop π B) = Submodule.Quotient.mk (c • b) := by
        change c • (Submodule.Quotient.mk b : QuotSMulTop π B) = Submodule.Quotient.mk (c • b)
        rw [← Submodule.Quotient.mk_smul]
      rw [hsmul, Submodule.Quotient.mk_eq_zero] at hrm
      obtain ⟨b', _, hb'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hrm
      have hmem_span : algebraMap R B c * b ∈ Ideal.span {algebraMap R B π} := by
        refine Ideal.mem_span_singleton.mpr ⟨b', ?_⟩
        rw [Algebra.smul_def, Algebra.smul_def] at hb'
        exact hb'.symm
      by_cases hc : c ∈ Ideal.span {π}
      · left
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
      · right
        have hb_mem : b ∈ Ideal.span {algebraMap R B π} :=
          mem_span_prime_of_smul_mem_of_normal (A := R) (R := B) hπp hc hmem_span
        obtain ⟨b₀, hb₀⟩ := Ideal.mem_span_singleton.mp hb_mem
        rw [Submodule.Quotient.mk_eq_zero]
        have hπb₀ : π • b₀ = b := by
          rw [Algebra.smul_def]
          exact hb₀.symm
        rw [← hπb₀]
        exact Submodule.smul_mem_pointwise_smul b₀ π (⊤ : Submodule R B) trivial
    have : Module.IsTorsionFree R' (QuotSMulTop π B) := inferInstance
    exact Module.free_of_finite_type_torsion_free'

/-- At any non-maximal prime `p` of a regular local domain `R` with `p.height ≤ 1`, a finite normal
domain `B` formally unramified over `Localization.AtPrime p` is étale over `Localization.AtPrime p`. -/
theorem etale_atPrime_of_regularLocalRing_height_le_one
    (R B : Type*) [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B] [FaithfulSMul R B]
    (p : Ideal R) (hp' : p.IsPrime) (hp : p.height ≤ 1) (hp_ne : p ≠ maximalIdeal R)
    (hunram : Algebra.FormallyUnramified (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid B p.primeCompl))) :
    Algebra.Etale (Localization.AtPrime p) (Localization (Algebra.algebraMapSubmonoid B p.primeCompl)) := by
  have : p.IsPrime := hp'
  let A₁ := Localization.AtPrime p
  let B₁ := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  have : IsDomain A₁ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := p.primeCompl) A₁ p.primeCompl_le_nonZeroDivisors
  have : IsDomain B₁ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Algebra.algebraMapSubmonoid B p.primeCompl) B₁ (by
      intro x hx
      change x ∈ Submonoid.map (algebraMap R B) p.primeCompl at hx
      obtain ⟨r, hr, rfl⟩ := hx
      refine mem_nonZeroDivisors_of_ne_zero fun h0 => hr ?_
      have hr0 : r = 0 := FaithfulSMul.algebraMap_injective R B (h0.trans (map_zero _).symm)
      rw [hr0]
      exact p.zero_mem)
  have hfp : Algebra.FinitePresentation A₁ B₁ := by
    have : Algebra.FiniteType A₁ B₁ := inferInstance
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hflat : Module.Flat A₁ B₁ := by
    by_cases hp_bot : p = ⊥
    · subst hp_bot
      have hfield : IsField A₁ := by
        have hinj : Function.Injective (algebraMap R A₁) :=
          IsLocalization.injective A₁ (⊥ : Ideal R).primeCompl_le_nonZeroDivisors
        refine ⟨⟨algebraMap R A₁ 0, algebraMap R A₁ 1, fun h =>
          zero_ne_one (hinj h)⟩, mul_comm, fun {x} hx => ?_⟩
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (⊥ : Ideal R).primeCompl x
        dsimp only at hx ⊢
        have ha0 : a ≠ 0 := fun h0 => hx (by rw [h0, IsLocalization.mk'_zero])
        have ha_mem : a ∈ (⊥ : Ideal R).primeCompl := ha0
        refine ⟨IsLocalization.mk' A₁ s.1 ⟨a, ha_mem⟩, ?_⟩
        have h1 : IsLocalization.mk' A₁ a s * algebraMap R A₁ s.1 = algebraMap R A₁ a :=
          IsLocalization.mk'_spec A₁ a s
        have h2 : IsLocalization.mk' A₁ s.1 ⟨a, ha_mem⟩ * algebraMap R A₁ a = algebraMap R A₁ s.1 :=
          IsLocalization.mk'_spec A₁ s.1 ⟨a, ha_mem⟩
        have hs_unit : IsUnit (algebraMap R A₁ s.1) := IsLocalization.map_units A₁ s
        exact hs_unit.mul_left_cancel (by
          rw [← mul_assoc, mul_comm (algebraMap R A₁ s.1), h1, mul_comm (algebraMap R A₁ a), h2, mul_one])
      let _ : Field A₁ := hfield.toField
      exact Module.Flat.of_free
    · have : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
      have hex_irr : ∃ f : R, Irreducible f ∧ f ∈ p := by
        obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_bot
        refine (wellFounded_dvdNotUnit (α := R)).induction
          (C := fun x => x ≠ 0 → x ∈ p → ∃ f : R, Irreducible f ∧ f ∈ p) x
          (fun x ih hx0 hxp => ?_) hx0 hxp
        by_cases hnu : ¬ IsUnit x
        · by_cases hirr : Irreducible x
          · exact ⟨x, hirr, hxp⟩
          · rw [irreducible_iff] at hirr
            push Not at hirr
            obtain ⟨a, b, hab, hna, hnb⟩ := hirr hnu
            rcases hp'.mem_or_mem (hab ▸ hxp) with ha | hb
            · exact ih a ⟨left_ne_zero_of_mul (hab ▸ hx0), b, hnb, by rw [hab, mul_comm]⟩
                (left_ne_zero_of_mul (hab ▸ hx0)) ha
            · exact ih b ⟨right_ne_zero_of_mul (hab ▸ hx0), a, hna, by rw [hab, mul_comm]⟩
                (right_ne_zero_of_mul (hab ▸ hx0)) hb
        · push Not at hnu
          exact (hp'.ne_top (Ideal.eq_top_of_isUnit_mem p hxp hnu)).elim
      obtain ⟨f, hf_irr, hf_p⟩ := hex_irr
      have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
      have hf0 : f ≠ 0 := hf_prime.ne_zero
      have hspan_prime : (Ideal.span {f} : Ideal R).IsPrime :=
        (Ideal.span_singleton_prime hf0).mpr hf_prime
      have hspan_eq : Ideal.span {f} = p := by
        by_contra hne
        have hlt : Ideal.span {f} < p := lt_of_le_of_ne
          ((Ideal.span_singleton_le_iff_mem _).mpr hf_p) hne
        have h0_lt : (⊥ : Ideal R) < Ideal.span {f} := by
          rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hf0
        have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
        have hlt0 : (0 : ℕ∞) < (Ideal.span {f}).height := by
          have hbot0 : (⊥ : Ideal R).height = 0 := Ideal.height_bot
          rw [← hbot0]
          exact Ideal.height_strict_mono_of_isPrime h0_lt
        have h1 : (1 : ℕ∞) ≤ (Ideal.span {f}).height := Order.add_one_le_of_lt hlt0
        have h2 : (Ideal.span {f}).height + 1 ≤ p.height :=
          (ENat.add_one_le_iff (Ideal.height_lt_top hspan_prime.ne_top).ne).mpr
            (Ideal.height_strict_mono_of_isPrime hlt)
        have h2_le : (2 : ℕ∞) ≤ p.height := by
          calc (2 : ℕ∞) = 1 + 1 := rfl
            _ ≤ 1 + (Ideal.span {f}).height := add_le_add le_rfl h1
            _ = (Ideal.span {f}).height + 1 := add_comm ..
            _ ≤ p.height := h2
        exact not_lt_of_ge hp (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) h2_le)
      have hm_princ : Submodule.IsPrincipal (maximalIdeal A₁) := by
        refine ⟨algebraMap R A₁ f, le_antisymm ?_ ?_⟩
        · rw [← Localization.AtPrime.map_eq_maximalIdeal]
          have hmap_span : Ideal.map (algebraMap R A₁) p = Ideal.span {algebraMap R A₁ f} := by
            have h1 : Ideal.map (algebraMap R A₁) (Ideal.span {f}) =
                Ideal.span {algebraMap R A₁ f} := by
              rw [Ideal.map_span, Set.image_singleton]
            exact (congrArg (Ideal.map (algebraMap R A₁)) hspan_eq.symm).trans h1
          rw [hmap_span]
        · rw [Ideal.span_singleton_le_iff_mem, ← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.mem_map_of_mem _ hf_p
      by_cases hf : IsField A₁
      · let _ : Field A₁ := hf.toField
        exact Module.Flat.of_free
      · have : IsDiscreteValuationRing A₁ :=
          ((IsDiscreteValuationRing.TFAE A₁ hf).out 1 5).mpr hm_princ
        have : Module.Free A₁ B₁ := Module.free_of_finite_type_torsion_free'
        exact Module.Flat.of_free
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- **2D Local Zariski–Nagata Purity**: over a regular local domain `R` of Krull dimension `≤ 2`,
a finite integrally closed domain `B` with `FaithfulSMul R B` that is formally unramified over
`Localization.AtPrime p` at every height-`≤ 1` prime `p` of `R` is étale over `R`. -/
theorem etale_of_unramified_height_one_regularLocal_dim_le_two
    (R B : Type*) [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    (hdimR : ringKrullDim R ≤ 2)
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B] [IsIntegrallyClosed B]
    [FaithfulSMul R B]
    (hunram : ∀ (p : Ideal R) (_ : p.IsPrime), p.height ≤ 1 →
      Algebra.FormallyUnramified (Localization.AtPrime p)
        (Localization (Algebra.algebraMapSubmonoid B p.primeCompl))) :
    Algebra.Etale R B := by
  have : Module.Free R B := module_free_of_regularLocalRing_dim_le_two R B hdimR
  have : Module.Flat R B := Module.Flat.of_free
  have : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  by_cases hdim1 : ringKrullDim R ≤ 1
  · have hm_ht : (maximalIdeal R).height ≤ 1 := by
      have h1 : ((maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
        maximalIdeal_height_eq_ringKrullDim (R := R)
      exact WithBot.coe_le_coe.mp (h1.trans_le hdim1)
    have hunit_m : (maximalIdeal R).primeCompl ≤ IsUnit.submonoid R := fun y hy =>
      IsLocalRing.notMem_maximalIdeal.mp hy
    have hunit_mB : Algebra.algebraMapSubmonoid B (maximalIdeal R).primeCompl ≤ IsUnit.submonoid B := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hunit_m hy).map (algebraMap R B)
    let B_m := Localization (Algebra.algebraMapSubmonoid B (maximalIdeal R).primeCompl)
    let eB : B ≃+* B_m :=
      IsLocalization.atUnits B (M := Algebra.algebraMapSubmonoid B (maximalIdeal R).primeCompl)
        (S := B_m) hunit_mB
    let eB_alg : B_m ≃ₐ[R] B :=
      AlgEquiv.ofRingEquiv (f := eB.symm) fun r => by
        apply eB.injective
        change eB (eB.symm (algebraMap R B_m r)) = eB (algebraMap R B r)
        rw [eB.apply_symm_apply]
        exact (IsScalarTower.algebraMap_apply R B B_m r).symm
    have hunram_R : Algebra.FormallyUnramified R B_m := by
      have : Algebra.FormallyUnramified (Localization.AtPrime (maximalIdeal R)) B_m :=
        hunram (maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).isPrime hm_ht
      let eR : R ≃ₐ[R] Localization.AtPrime (maximalIdeal R) :=
        IsLocalization.atUnits R (M := (maximalIdeal R).primeCompl)
          (S := Localization.AtPrime (maximalIdeal R)) hunit_m
      have : Algebra.FormallyUnramified R (Localization.AtPrime (maximalIdeal R)) :=
        Algebra.FormallyUnramified.of_equiv eR
      have : IsScalarTower R (Localization.AtPrime (maximalIdeal R)) B_m :=
        IsScalarTower.of_algebraMap_eq fun r => by
          let f : Localization.AtPrime (maximalIdeal R) →+* B_m :=
            eB.toRingHom.comp ((algebraMap R B).comp eR.symm.toRingHom)
          have heq : algebraMap (Localization.AtPrime (maximalIdeal R)) B_m = f := by
            apply IsLocalization.ringHom_ext (maximalIdeal R).primeCompl
            ext x
            change algebraMap (Localization.AtPrime (maximalIdeal R)) B_m
                (algebraMap R (Localization.AtPrime (maximalIdeal R)) x) =
              eB (algebraMap R B (eR.symm (algebraMap R (Localization.AtPrime (maximalIdeal R)) x)))
            rw [eR.symm.commutes x]
            have hR : algebraMap (Localization.AtPrime (maximalIdeal R)) B_m
                (algebraMap R (Localization.AtPrime (maximalIdeal R)) x) = algebraMap R B_m x :=
              IsLocalization.lift_eq (M := (maximalIdeal R).primeCompl) (g := algebraMap R B_m) _ x
            rw [hR, IsScalarTower.algebraMap_apply R B B_m x]
            rfl
          have h1 := congrArg (fun g : Localization.AtPrime (maximalIdeal R) →+* B_m =>
            g (algebraMap R (Localization.AtPrime (maximalIdeal R)) r)) heq
          dsimp only [f, RingHom.comp_apply] at h1
          rw [h1]
          have h2 : eR.symm.toRingEquiv.toRingHom
              (algebraMap R (Localization.AtPrime (maximalIdeal R)) r) = r := eR.symm.commutes r
          rw [h2, IsScalarTower.algebraMap_apply R B B_m r]
          rfl
      exact Algebra.FormallyUnramified.comp R (Localization.AtPrime (maximalIdeal R)) B_m
    have : Algebra.FormallyUnramified R B :=
      Algebra.FormallyUnramified.of_equiv eB_alg
    exact Algebra.Etale.of_formallyUnramified_of_flat
  · let b : Module.Basis (Fin (Module.finrank R B)) R B := Module.finBasis R B
    have hdiscr_unit : IsUnit (Algebra.discr R b) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hDm
      have hspan_ne : Ideal.span {Algebra.discr R b} ≠ ⊤ :=
        ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          ((Ideal.span_singleton_le_iff_mem (I := maximalIdeal R)).mpr hDm)
      obtain ⟨p, hp_min, _⟩ := Ideal.exists_minimalPrimes_le (IsLocalRing.le_maximalIdeal hspan_ne)
      have : p.IsPrime := hp_min.1.1
      have hp_ht : p.height ≤ 1 :=
        Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {Algebra.discr R b}) p hp_min
      have hp_ne : p ≠ maximalIdeal R := by
        intro heq
        subst heq
        have h1 : ((maximalIdeal R).height : WithBot ℕ∞) = ringKrullDim R :=
          maximalIdeal_height_eq_ringKrullDim (R := R)
        exact hdim1 (h1 ▸ WithBot.coe_le_coe.mpr hp_ht)
      have het_p : Algebra.Etale (Localization.AtPrime p)
          (Localization (Algebra.algebraMapSubmonoid B p.primeCompl)) :=
        etale_atPrime_of_regularLocalRing_height_le_one R B p hp_min.1.1 hp_ht hp_ne
          (hunram p hp_min.1.1 hp_ht)
      have hnotMem : Algebra.discr R b ∉ p :=
        discr_notMem_of_etale_atPrime R B b p hp_min.1.1 het_p
      exact hnotMem (hp_min.1.2 (Ideal.subset_span (Set.mem_singleton _)))
    have : Algebra.FormallyUnramified R B := formallyUnramified_of_discr_isUnit R B hdiscr_unit
    exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Local 2D Zariski–Nagata Purity at a prime `P` of a regular domain `A` with
`ringKrullDim A ≤ 2`: for a finite integrally closed domain `B` over `A` unramified at all
height-1 primes of `A`, the localization `B_P` is étale over `Localization.AtPrime P`. -/
theorem etale_of_unramified_height_one_local_dim_two
    (A B : Type*) [CommRing A] [IsRegularRing A] [IsDomain A]
    (hdimA : ringKrullDim A ≤ 2)
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [IsIntegrallyClosed B]
    [FaithfulSMul A B]
    (hunram : ∀ (p : Ideal A) (_ : p.IsPrime), p.height ≤ 1 →
      Algebra.FormallyUnramified (Localization.AtPrime p)
        (Localization (Algebra.algebraMapSubmonoid B p.primeCompl)))
    (P : Ideal A) (hP : P.IsPrime) :
    Algebra.Etale (Localization.AtPrime P)
      (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)) := by
  classical
  have : P.IsPrime := hP
  let R := Localization.AtPrime P
  let B₁ := Localization (Algebra.algebraMapSubmonoid B P.primeCompl)
  have : IsLocalization P.primeCompl R := inferInstance
  have hP_le_nzd : Algebra.algebraMapSubmonoid B P.primeCompl ≤ nonZeroDivisors B := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => hr ?_
    have hr0 : r = 0 := FaithfulSMul.algebraMap_injective A B (h0.trans (map_zero _).symm)
    rw [hr0]
    exact P.zero_mem
  have : IsDomain B₁ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Algebra.algebraMapSubmonoid B P.primeCompl) B₁ hP_le_nzd
  have : IsIntegrallyClosed B₁ :=
    isIntegrallyClosed_of_isLocalization (S := B₁)
      (Algebra.algebraMapSubmonoid B P.primeCompl) hP_le_nzd
  have hB₁_inj : Function.Injective (algebraMap B B₁) :=
    IsLocalization.injective (M := Algebra.algebraMapSubmonoid B P.primeCompl) B₁ hP_le_nzd
  have : FaithfulSMul R B₁ := by
    refine (faithfulSMul_iff_algebraMap_injective R B₁).mpr fun x y hxy => ?_
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj P.primeCompl x
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj P.primeCompl y
    have hinjAR : Function.Injective (algebraMap A R) := fun u v huv => by
      obtain ⟨⟨c, hc⟩, h⟩ := (IsLocalization.eq_iff_exists P.primeCompl R).mp huv
      have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ P.zero_mem)
      exact mul_left_cancel₀ hc0 h
    have hst : t.1 * a = s.1 * b := by
      have h1 : algebraMap A B₁ (t.1 * a) = algebraMap A B₁ (s.1 * b) := by
        calc algebraMap A B₁ (t.1 * a)
            = algebraMap A B₁ t.1 * algebraMap R B₁ (algebraMap A R a) := by
                rw [map_mul, IsScalarTower.algebraMap_apply A R B₁ a]
          _ = algebraMap A B₁ t.1 * (algebraMap R B₁ x * algebraMap A B₁ s.1) := by
                rw [← has, map_mul, IsScalarTower.algebraMap_apply A R B₁ s.1]
          _ = (algebraMap R B₁ x * algebraMap A B₁ s.1) * algebraMap A B₁ t.1 := by ring
          _ = (algebraMap R B₁ y * algebraMap A B₁ s.1) * algebraMap A B₁ t.1 := by rw [hxy]
          _ = algebraMap A B₁ s.1 * (algebraMap R B₁ y * algebraMap A B₁ t.1) := by ring
          _ = algebraMap A B₁ s.1 * algebraMap R B₁ (algebraMap A R b) := by
                rw [← hbt, map_mul, IsScalarTower.algebraMap_apply A R B₁ t.1]
          _ = algebraMap A B₁ (s.1 * b) := by
                rw [map_mul, IsScalarTower.algebraMap_apply A R B₁ b]
      have h2 : algebraMap A B₁ (t.1 * a) = algebraMap B B₁ (algebraMap A B (t.1 * a)) :=
        IsScalarTower.algebraMap_apply A B B₁ (t.1 * a)
      have h3 : algebraMap A B₁ (s.1 * b) = algebraMap B B₁ (algebraMap A B (s.1 * b)) :=
        IsScalarTower.algebraMap_apply A B B₁ (s.1 * b)
      rw [h2, h3] at h1
      exact FaithfulSMul.algebraMap_injective A B (hB₁_inj h1)
    have hsx : algebraMap A R s.1 * x = algebraMap A R a := by rw [mul_comm, ← has]
    have hsy : algebraMap A R t.1 * (algebraMap A R s.1 * y) =
        algebraMap A R s.1 * algebraMap A R b := by
      calc algebraMap A R t.1 * (algebraMap A R s.1 * y)
          = algebraMap A R s.1 * (y * algebraMap A R t.1) := by ring
        _ = algebraMap A R s.1 * algebraMap A R b := by rw [hbt]
    have hts_eq : algebraMap A R t.1 * (algebraMap A R s.1 * x) =
        algebraMap A R t.1 * (algebraMap A R s.1 * y) := by
      rw [hsx, hsy, ← map_mul, ← map_mul, hst]
    have ht_ne : algebraMap A R t.1 ≠ 0 := fun h0 =>
      t.2 (hinjAR (h0.trans (map_zero _).symm) ▸ P.zero_mem)
    have hs_ne : algebraMap A R s.1 ≠ 0 := fun h0 =>
      s.2 (hinjAR (h0.trans (map_zero _).symm) ▸ P.zero_mem)
    simpa [Algebra.smul_def] using mul_left_cancel₀ hs_ne (mul_left_cancel₀ ht_ne hts_eq)
  have hdimR : ringKrullDim R ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans hdimA
  refine etale_of_unramified_height_one_regularLocal_dim_le_two R B₁ hdimR fun p₁ hp₁ hp₁_ht => ?_
  have : p₁.IsPrime := hp₁
  let p : Ideal A := p₁.comap (algebraMap A R)
  have : p.IsPrime := hp₁.comap _
  have hp_ht : p.height ≤ 1 :=
    le_trans (height_comap_localization_le A P.primeCompl R p₁ hp₁) hp₁_ht
  have : Algebra.FormallyUnramified (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid B p.primeCompl)) :=
    hunram p inferInstance hp_ht
  let Rp := Localization.AtPrime p
  let Bp := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  let Rp₁ := Localization.AtPrime p₁
  let B₁p₁ := Localization (Algebra.algebraMapSubmonoid B₁ p₁.primeCompl)
  have : IsLocalization p.primeCompl Rp := inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid B P.primeCompl) B₁ := inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid B₁ p₁.primeCompl) B₁p₁ := inferInstance
  let φ_Rp : Rp →+* Rp₁ :=
    IsLocalization.lift (M := p.primeCompl) (g := algebraMap A Rp₁) (fun y : p.primeCompl => by
      simpa [IsScalarTower.algebraMap_apply A R Rp₁] using
        IsLocalization.map_units Rp₁ (⟨algebraMap A R y.1, y.2⟩ : p₁.primeCompl))
  let _ : Algebra Rp Rp₁ := φ_Rp.toAlgebra
  have hφ_Rp_A : ∀ a : A, φ_Rp (algebraMap A Rp a) = algebraMap A Rp₁ a := fun a =>
    IsLocalization.lift_eq (M := p.primeCompl) (g := algebraMap A Rp₁) _ a
  have : IsScalarTower A Rp Rp₁ := IsScalarTower.of_algebraMap_eq fun a => (hφ_Rp_A a).symm
  have hinvp : ∀ y : Algebra.algebraMapSubmonoid B p.primeCompl,
      IsUnit (algebraMap B B₁p₁ y.1) := fun y => by
    obtain ⟨a, ha, hay⟩ := y.2
    have ha₁ : algebraMap A B₁ a ∈ Algebra.algebraMapSubmonoid B₁ p₁.primeCompl :=
      Submonoid.mem_map.mpr ⟨algebraMap A R a, fun h => ha (show a ∈ p from h),
        (IsScalarTower.algebraMap_apply A R B₁ a).symm⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units B₁p₁ ⟨algebraMap A B₁ a, ha₁⟩
    refine ⟨u, ?_⟩
    have : IsScalarTower A B B₁p₁ := IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply A B₁ B₁p₁, IsScalarTower.algebraMap_apply A B B₁,
        ← IsScalarTower.algebraMap_apply B B₁ B₁p₁]
    rw [← hay, ← IsScalarTower.algebraMap_apply A B B₁p₁]
    exact hu.trans (IsScalarTower.algebraMap_apply A B₁ B₁p₁ a).symm
  let f_Bp_loc : Bp →+* B₁p₁ :=
    IsLocalization.lift (M := Algebra.algebraMapSubmonoid B p.primeCompl)
      (g := algebraMap B B₁p₁) hinvp
  have hf_Bp_B : ∀ b : B, f_Bp_loc (algebraMap B Bp b) = algebraMap B B₁p₁ b := fun b =>
    IsLocalization.lift_eq (M := Algebra.algebraMapSubmonoid B p.primeCompl)
      (g := algebraMap B B₁p₁) hinvp b
  let D₁ : Derivation Rp₁ B₁p₁ (KaehlerDifferential Rp₁ B₁p₁) := KaehlerDifferential.D Rp₁ B₁p₁
  have : IsScalarTower B B₁ B₁p₁ := IsScalarTower.of_algebraMap_eq fun x => by
    rw [← IsScalarTower.algebraMap_apply B B₁ B₁p₁]
  have : IsScalarTower A B B₁p₁ := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A B₁ B₁p₁, IsScalarTower.algebraMap_apply A B B₁,
      ← IsScalarTower.algebraMap_apply B B₁ B₁p₁]
  have : IsScalarTower A R Rp₁ := inferInstance
  have hR₁_B₁p₁ : ∀ r : R, algebraMap Rp₁ B₁p₁ (algebraMap R Rp₁ r) =
      algebraMap B₁ B₁p₁ (algebraMap R B₁ r) := fun r => by
    have h1 : algebraMap Rp₁ B₁p₁ (algebraMap R Rp₁ r) = algebraMap R B₁p₁ r :=
      IsLocalization.lift_eq (M := p₁.primeCompl) (g := algebraMap R B₁p₁) _ r
    have h2 : algebraMap B₁ B₁p₁ (algebraMap R B₁ r) = algebraMap R B₁p₁ r :=
      (IsScalarTower.algebraMap_apply R B₁ B₁p₁ r).symm
    exact h1.trans h2.symm
  have : IsScalarTower A Rp₁ B₁p₁ := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A B₁ B₁p₁, IsScalarTower.algebraMap_apply A R B₁,
      IsScalarTower.algebraMap_apply A R Rp₁, hR₁_B₁p₁]
  have hcomm_A : ∀ a : A, f_Bp_loc (algebraMap A Bp a) =
      algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp a)) := fun a => by
    rw [IsScalarTower.algebraMap_apply A B Bp, hf_Bp_B,
      ← IsScalarTower.algebraMap_apply A B B₁p₁, IsScalarTower.algebraMap_apply A B₁ B₁p₁]
    change algebraMap A B₁p₁ a = algebraMap Rp₁ B₁p₁ (φ_Rp (algebraMap A Rp a))
    rw [hφ_Rp_A a]
    exact IsScalarTower.algebraMap_apply A Rp₁ B₁p₁ a
  have hcomm_R : ∀ (r : Rp) (x : Bp),
      f_Bp_loc (r • x) = algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ r) * f_Bp_loc x := by
    intro r x
    obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj p.primeCompl r
    have hr_eq : r = IsLocalization.mk' Rp a s :=
      (IsLocalization.mk'_eq_iff_eq_mul.mpr hr.symm).symm
    rw [hr_eq, Algebra.smul_def, map_mul]
    congr 1
    have hs_Bp : algebraMap A Bp s.1 * algebraMap Rp Bp (IsLocalization.mk' Rp a s) =
        algebraMap A Bp a := by
      rw [IsScalarTower.algebraMap_apply A Rp Bp s.1, IsScalarTower.algebraMap_apply A Rp Bp a,
        ← map_mul]
      exact congrArg (algebraMap Rp Bp) (IsLocalization.mk'_spec' Rp a s)
    have h1 := congrArg f_Bp_loc hs_Bp
    simp only [map_mul] at h1
    have hs₁ : algebraMap A R s.1 ∈ p₁.primeCompl := s.2
    have hs_unit : IsUnit (algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp s.1))) := by
      have hu := (IsLocalization.map_units Rp₁ (⟨algebraMap A R s.1, hs₁⟩ : p₁.primeCompl)).map
        (algebraMap Rp₁ B₁p₁)
      dsimp only at hu
      rwa [← IsScalarTower.algebraMap_apply A R Rp₁, ← hφ_Rp_A s.1] at hu
    have h1' : algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp s.1)) *
        f_Bp_loc (algebraMap Rp Bp (IsLocalization.mk' Rp a s)) =
        algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp a)) := by
      rwa [hcomm_A s.1, hcomm_A a] at h1
    have hR_eq : ∀ x : A, algebraMap Rp Rp₁ (algebraMap A Rp x) =
        algebraMap R Rp₁ (algebraMap A R x) := fun x =>
      (hφ_Rp_A x).trans (IsScalarTower.algebraMap_apply A R Rp₁ x).symm
    let s₁ : p₁.primeCompl := ⟨algebraMap A R s.1, hs₁⟩
    have hmk_spec : algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp s.1)) *
        algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (IsLocalization.mk' Rp a s)) =
        algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp a)) := by
      have hmul_Rp : algebraMap R Rp₁ s₁.1 * IsLocalization.mk' Rp₁ (algebraMap A R a) s₁ =
          algebraMap R Rp₁ (algebraMap A R a) :=
        IsLocalization.mk'_spec' Rp₁ (algebraMap A R a) s₁
      have hmk_eq : algebraMap Rp Rp₁ (IsLocalization.mk' Rp a s) =
          IsLocalization.mk' Rp₁ (algebraMap A R a) s₁ := by
        have hu_Rp₁ : IsUnit (algebraMap Rp Rp₁ (algebraMap A Rp s.1)) := by
          rw [hR_eq s.1]
          exact IsLocalization.map_units Rp₁ s₁
        apply hu_Rp₁.mul_left_cancel
        calc algebraMap Rp Rp₁ (algebraMap A Rp s.1) * algebraMap Rp Rp₁ (IsLocalization.mk' Rp a s)
            = algebraMap Rp Rp₁ (algebraMap A Rp s.1 * IsLocalization.mk' Rp a s) := (map_mul _ _ _).symm
          _ = algebraMap Rp Rp₁ (algebraMap A Rp a) :=
                congrArg _ (by rw [mul_comm]; exact IsLocalization.mk'_spec Rp a s)
          _ = algebraMap R Rp₁ (algebraMap A R a) := hR_eq a
          _ = algebraMap Rp Rp₁ (algebraMap A Rp s.1) * IsLocalization.mk' Rp₁ (algebraMap A R a) s₁ := by
                rw [mul_comm, hR_eq s.1]
                exact (IsLocalization.mk'_spec Rp₁ (algebraMap A R a) s₁).symm
      calc algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp s.1)) *
            algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (IsLocalization.mk' Rp a s))
          = algebraMap Rp₁ B₁p₁ (algebraMap R Rp₁ s₁.1 * IsLocalization.mk' Rp₁ (algebraMap A R a) s₁) := by
              rw [hmk_eq, ← map_mul, hR_eq s.1]
        _ = algebraMap Rp₁ B₁p₁ (algebraMap R Rp₁ (algebraMap A R a)) :=
              congrArg (algebraMap Rp₁ B₁p₁) hmul_Rp
        _ = algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp a)) := by rw [hR_eq a]
    exact hs_unit.mul_left_cancel (h1'.trans hmk_spec.symm)
  let _ : Module Bp (KaehlerDifferential Rp₁ B₁p₁) :=
    Module.compHom (KaehlerDifferential Rp₁ B₁p₁) f_Bp_loc
  let _ : Module Rp (KaehlerDifferential Rp₁ B₁p₁) :=
    Module.compHom (KaehlerDifferential Rp₁ B₁p₁) (algebraMap Rp Bp)
  have : IsScalarTower Rp Bp (KaehlerDifferential Rp₁ B₁p₁) :=
    ⟨fun r x ω => by
      change (algebraMap Rp Bp r * x) • ω = (algebraMap Rp Bp r) • (x • ω)
      exact mul_smul _ _ _⟩
  let D₀ : Derivation Rp Bp (KaehlerDifferential Rp₁ B₁p₁) :=
    { toFun := fun x => D₁ (f_Bp_loc x)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by
        change D₁ (f_Bp_loc (r • x)) = f_Bp_loc (algebraMap Rp Bp r) • D₁ (f_Bp_loc x)
        have hsmul_eq : algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ r) = f_Bp_loc (algebraMap Rp Bp r) := by
          have h1 := hcomm_R r 1
          rw [Algebra.smul_def, mul_one, map_one, mul_one] at h1
          exact h1.symm
        rw [hcomm_R r x, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, hsmul_eq]
      map_one_eq_zero' := by
        change D₁ (f_Bp_loc 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun x y => by
        change D₁ (f_Bp_loc (x * y)) = x • D₁ (f_Bp_loc y) + y • D₁ (f_Bp_loc x)
        rw [map_mul, Derivation.leibniz]
        rfl }
  have hD_Bp_zero : ∀ x : Bp, D₁ (f_Bp_loc x) = 0 := fun x => by
    have h1 : D₀.liftKaehlerDifferential (KaehlerDifferential.D Rp Bp x) = D₁ (f_Bp_loc x) :=
      D₀.liftKaehlerDifferential_comp_D x
    have h0 : KaehlerDifferential.D Rp Bp x = 0 :=
      (Algebra.formallyUnramified_iff Rp Bp).mp inferInstance |>.elim _ _
    rw [h0, map_zero] at h1
    exact h1.symm
  have hp_le_P : p ≤ P := fun x hx => by
    by_contra hxP
    exact ‹p₁.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem p₁ hx
      (IsLocalization.map_units R ⟨x, show x ∈ P.primeCompl from hxP⟩))
  have hsmul0 : ∀ u : B₁p₁, u • (0 : Ω[B₁p₁⁄Rp₁]) = 0 := fun u => by
    have h := smul_smul u (0 : B₁p₁) (0 : Ω[B₁p₁⁄Rp₁])
    rw [mul_zero, zero_smul B₁p₁ (0 : Ω[B₁p₁⁄Rp₁])] at h
    exact h
  have hD_B₁_zero : ∀ y : B₁, D₁ (algebraMap B₁ B₁p₁ y) = 0 := fun y => by
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B P.primeCompl) y
    dsimp only
    have h1 : D₁ (algebraMap B₁ B₁p₁ (algebraMap B B₁ t) *
        algebraMap B₁ B₁p₁ (IsLocalization.mk' B₁ b t)) =
        D₁ (algebraMap B₁ B₁p₁ (algebraMap B B₁ b)) :=
      congrArg D₁ (show algebraMap B₁ B₁p₁ (algebraMap B B₁ t) *
          algebraMap B₁ B₁p₁ (IsLocalization.mk' B₁ b t) =
          algebraMap B₁ B₁p₁ (algebraMap B B₁ b) by
        rw [← map_mul]
        exact congrArg (algebraMap B₁ B₁p₁) (IsLocalization.mk'_spec' B₁ b t))
    obtain ⟨a, ha, hat⟩ := t.2
    have ha₁ : algebraMap A B₁ a ∈ Algebra.algebraMapSubmonoid B₁ p₁.primeCompl :=
      Submonoid.mem_map.mpr ⟨algebraMap A R a, fun h => ha (hp_le_P h),
        (IsScalarTower.algebraMap_apply A R B₁ a).symm⟩
    obtain ⟨U, hU⟩ := IsLocalization.map_units B₁p₁ ⟨algebraMap A B₁ a, ha₁⟩
    have hUt : (U : B₁p₁) = algebraMap B₁ B₁p₁ (algebraMap B B₁ t) := by
      dsimp only at hU
      rw [hU, ← hat, IsScalarTower.algebraMap_apply A B B₁, ← IsScalarTower.algebraMap_apply B B₁ B₁p₁]
    have hDt : D₁ (U : B₁p₁) = 0 := by
      rw [hUt, ← IsScalarTower.algebraMap_apply B B₁ B₁p₁, ← hf_Bp_B]
      exact hD_Bp_zero (algebraMap B Bp t)
    have hDb : D₁ (algebraMap B₁ B₁p₁ (algebraMap B B₁ b)) = 0 := by
      rw [← IsScalarTower.algebraMap_apply B B₁ B₁p₁, ← hf_Bp_B]
      exact hD_Bp_zero (algebraMap B Bp b)
    rw [← hUt, Derivation.leibniz, hDt, smul_zero, add_zero, hDb] at h1
    have h2 := congrArg ((↑(U⁻¹) : B₁p₁) • ·) h1
    rw [smul_smul, Units.inv_mul, one_smul] at h2
    exact h2.trans (hsmul0 _)
  have hD_all_zero : ∀ z : B₁p₁, D₁ z = 0 := fun z => by
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B₁ p₁.primeCompl) z
    dsimp only
    obtain ⟨U, hU⟩ := IsLocalization.map_units B₁p₁ s
    have hDs : D₁ (U : B₁p₁) = 0 := by
      rw [hU]
      obtain ⟨r, _, hrs⟩ := s.2
      obtain ⟨⟨a, u⟩, hru⟩ := IsLocalization.surj P.primeCompl r
      have hRu : algebraMap B₁ B₁p₁ (algebraMap R B₁ (algebraMap A R u.1)) =
          algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp u.1)) := by
        rw [← IsScalarTower.algebraMap_apply A R B₁, ← hcomm_A u.1,
          IsScalarTower.algebraMap_apply A B Bp, hf_Bp_B,
          ← IsScalarTower.algebraMap_apply A B B₁p₁, IsScalarTower.algebraMap_apply A B₁ B₁p₁]
      have hRa : algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp a)) =
          f_Bp_loc (algebraMap A Bp a) := (hcomm_A a).symm
      have hmul : algebraMap B₁ B₁p₁ s.1 *
          algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp u.1)) =
          f_Bp_loc (algebraMap A Bp a) := by
        rw [← hrs, ← hRa, ← hRu, ← map_mul, ← map_mul, hru, ← IsScalarTower.algebraMap_apply A R B₁]
        exact (IsScalarTower.algebraMap_apply A B₁ B₁p₁ a).symm.trans
          ((IsScalarTower.algebraMap_apply A Rp₁ B₁p₁ a).trans (by
            rw [IsScalarTower.algebraMap_apply A Rp Rp₁]))
      have hDu : D₁ (algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp u.1))) = 0 := by
        rw [← hcomm_A u.1]; exact hD_Bp_zero _
      have hDa : D₁ (f_Bp_loc (algebraMap A Bp a)) = 0 := hD_Bp_zero _
      have h1 := congrArg D₁ hmul
      rw [Derivation.leibniz, hDu, smul_zero, zero_add, hDa] at h1
      obtain ⟨U', hU'⟩ := ((IsLocalization.map_units R u).map (algebraMap R Rp₁)).map
        (algebraMap Rp₁ B₁p₁)
      have hU'u : (U' : B₁p₁) = algebraMap Rp₁ B₁p₁ (algebraMap Rp Rp₁ (algebraMap A Rp u.1)) := by
        rw [hU', ← IsScalarTower.algebraMap_apply A R Rp₁, ← hφ_Rp_A u.1]
        rfl
      rw [← hU'u] at h1
      have h2 := congrArg ((↑(U'⁻¹) : B₁p₁) • ·) h1
      rw [smul_smul, Units.inv_mul, one_smul] at h2
      exact h2.trans (hsmul0 _)
    have h1 : D₁ ((U : B₁p₁) * IsLocalization.mk' B₁p₁ y s) =
        D₁ (algebraMap B₁ B₁p₁ y) :=
      congrArg D₁ (show (U : B₁p₁) * IsLocalization.mk' B₁p₁ y s = algebraMap B₁ B₁p₁ y by
        rw [hU]; exact IsLocalization.mk'_spec' B₁p₁ y s)
    rw [Derivation.leibniz, hDs, smul_zero, add_zero, hD_B₁_zero y] at h1
    have h2 := congrArg ((↑(U⁻¹) : B₁p₁) • ·) h1
    rw [smul_smul, Units.inv_mul, one_smul] at h2
    exact h2.trans (hsmul0 _)
  have hsub_Ω : Subsingleton (KaehlerDifferential Rp₁ B₁p₁) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun ω => ?_
    have hmem : ω ∈ Submodule.span B₁p₁ (Set.range D₁) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction
      (p := fun x _ => x = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨z, rfl⟩; exact hD_all_zero z
    · rfl
    · intro x y _ _ hx hy; rw [hx, hy, add_zero]
    · intro y x _ hx; rw [hx, smul_zero]
  exact (Algebra.formallyUnramified_iff Rp₁ B₁p₁).mpr hsub_Ω

/-- **Theorem 2 (`etale_of_unramified_height_one_dim_two`)**:
2-dimensional Zariski–Nagata purity for a finite integrally closed domain `B` over a regular
domain `A` with `ringKrullDim A ≤ 2`: if `B` is formally unramified over `Localization.AtPrime p`
at every height-`≤ 1` prime `p` of `A`, then `B` is étale over `A`. -/
theorem etale_of_unramified_height_one_dim_two
    (A B : Type*) [CommRing A] [IsRegularRing A] [IsDomain A]
    (hdimA : ringKrullDim A ≤ 2)
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [IsIntegrallyClosed B]
    [FaithfulSMul A B]
    (hunram : ∀ (p : Ideal A) (_ : p.IsPrime), p.height ≤ 1 →
      Algebra.FormallyUnramified (Localization.AtPrime p)
        (Localization (Algebra.algebraMapSubmonoid B p.primeCompl))) :
    Algebra.Etale A B := by
  classical
  -- Step 1: At every prime `P` of `A`, `B_P` is étale over `Localization.AtPrime P`.
  have hetale_loc : ∀ (P : Ideal A) [P.IsPrime],
      Algebra.Etale (Localization.AtPrime P)
        (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)) :=
    fun P hP => etale_of_unramified_height_one_local_dim_two A B hdimA hunram P hP
  -- Step 2: `Module.Flat A B` by local flatness at maximal ideals.
  have : Module.Flat A B := by
    refine Module.flat_of_localized_maximal (R := A) (M := B) fun P hP => ?_
    have : P.IsPrime := hP.isPrime
    have : Algebra.Etale (Localization.AtPrime P)
        (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)) := hetale_loc P
    have : Module.Flat (Localization.AtPrime P)
        (Localization (Algebra.algebraMapSubmonoid B P.primeCompl)) := inferInstance
    have hbc : IsBaseChange (Localization.AtPrime P)
        (IsScalarTower.toAlgHom A B (Localization (Algebra.algebraMapSubmonoid B P.primeCompl))).toLinearMap :=
      IsLocalizedModule.isBaseChange P.primeCompl (Localization.AtPrime P) _
    have : IsLocalization P.primeCompl (Localization.AtPrime P) := inferInstance
    have : Module.Flat A (Localization.AtPrime P) :=
      IsLocalization.flat (R := A) (S := Localization.AtPrime P) P.primeCompl
    have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime P ⊗[A] B) :=
      Module.Flat.of_linearEquiv hbc.equiv
    have : Module.Flat A (Localization.AtPrime P ⊗[A] B) :=
      Module.Flat.trans A (Localization.AtPrime P) (Localization.AtPrime P ⊗[A] B)
    exact Module.Flat.of_linearEquiv
      ((LocalizedModule.equivTensorProduct P.primeCompl B).restrictScalars A)
  -- Step 3: `Ω[A⁄B] = 0`, so `Algebra.FormallyUnramified A B`.
  have : Algebra.FormallyUnramified A B := by
    rw [Algebra.formallyUnramified_iff]
    have : Module.Finite A (KaehlerDifferential A B) := module_finite_kaehlerDifferential A B
    refine (subsingleton_iff_forall_eq 0).mpr fun ω => ?_
    by_contra hω
    have : Nontrivial (KaehlerDifferential A B) := ⟨⟨ω, 0, hω⟩⟩
    obtain ⟨P, hPassoc⟩ := associatedPrimes.nonempty A (KaehlerDifferential A B)
    have hPassoc' := AssociatedPrimes.mem_iff.mp hPassoc
    have : P.IsPrime := hPassoc'.1
    let A₁ := Localization.AtPrime P
    let B₁ := Localization (Algebra.algebraMapSubmonoid B P.primeCompl)
    let fΩ : KaehlerDifferential A B →ₗ[A] KaehlerDifferential A₁ B₁ :=
      KaehlerDifferential.map A A₁ B B₁
    let eΩ : LocalizedModule P.primeCompl (KaehlerDifferential A B) ≃ₗ[A]
        KaehlerDifferential A₁ B₁ :=
      IsLocalizedModule.iso P.primeCompl fΩ
    have hsub₁ : Subsingleton (KaehlerDifferential A₁ B₁) :=
      (Algebra.formallyUnramified_iff A₁ B₁).mp inferInstance
    let c := hPassoc'.2.choose
    have hcann : P = ((⊥ : Submodule A (KaehlerDifferential A B)).colon {c}).radical :=
      hPassoc'.2.choose_spec
    have hc0 : c ≠ 0 := fun h0 => hPassoc'.1.ne_top (by
      rw [hcann, h0]
      ext a
      simp only [Submodule.mem_top, iff_true]
      refine ⟨1, Submodule.mem_colon_singleton.mpr ?_⟩
      simp)
    have hne : LocalizedModule.mk c (1 : P.primeCompl) ≠ 0 := fun h0 => by
      rw [← LocalizedModule.zero_mk (1 : P.primeCompl), LocalizedModule.mk_eq] at h0
      obtain ⟨u, hu⟩ := h0
      have hu' : u.1 • c = 0 := by
        have h1 : (1 : P.primeCompl) • c = c := one_smul _ c
        rw [h1] at hu
        simpa [Submonoid.smul_def] using hu
      have hmem' : u.1 ∈ ((⊥ : Submodule A (KaehlerDifferential A B)).colon {c}).radical := by
        refine ⟨1, Submodule.mem_colon_singleton.mpr ?_⟩
        rw [pow_one, Submodule.mem_bot]
        exact hu'
      rw [← hcann] at hmem'
      exact u.2 hmem'
    have hne₁ : eΩ (LocalizedModule.mk c (1 : P.primeCompl)) ≠ 0 := fun h0 =>
      hne (eΩ.injective (h0.trans (map_zero eΩ).symm))
    exact hne₁ (hsub₁.elim _ _)
  -- Step 4: Combine finite presentation, flatness, and formal unramifiedness.
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Purity

/-! ### Part 3: Henselian splitting of completely split finite étale algebras (`fet_equiv_residue`) -/

section HenselianSplitting

open OAI.Algebra.LocalRing.HenselianLifting.Construction

/-- **Theorem 3 (`fet_equiv_residue`)**:
Let `(R, m_R)` be a complete Noetherian local ring (`[IsAdicComplete (maximalIdeal R) R]`),
and `S` a finite étale `R`-algebra whose special fiber `S ⧸ m_R S` is `R`-isomorphic to
`Fin n → ResidueField R`. Then `S ≃ₐ[R] (Fin n → R)`. -/
theorem fet_equiv_residue
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S]
    (n : ℕ)
    (e : (S ⧸ (maximalIdeal R).map (algebraMap R S)) ≃ₐ[R] (Fin n → ResidueField R)) :
    Nonempty (S ≃ₐ[R] (Fin n → R)) := by
  have : HenselianLocalRing R :=
    { is_henselian := fun f hf a₀ h₁ h₂ =>
        (IsAdicComplete.henselianRing R (maximalIdeal R)).is_henselian f hf a₀ h₁
          (h₂.map (Ideal.Quotient.mk (maximalIdeal R))) }
  let I : Ideal S := (maximalIdeal R).map (algebraMap R S)
  let _ : Algebra (ResidueField R) (S ⧸ I) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower R (ResidueField R) (S ⧸ I) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R (ResidueField R) (ResidueField R ⊗[R] S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hlift : ∀ (A B : Type u)
      [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      [Module.Finite R A] [Module.Finite R B] [Algebra.Etale R A] [Algebra.Etale R B]
      (φe : ResidueField R ⊗[R] A ≃ₐ[ResidueField R] ResidueField R ⊗[R] B),
      Nonempty (A ≃ₐ[R] B) := by
    intro A B _ _ _ _ _ _ _ _ φe
    have : IsScalarTower R (ResidueField R) (ResidueField R ⊗[R] A) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower R (ResidueField R) (ResidueField R ⊗[R] B) :=
      IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨f, hf⟩ := (finiteEtale_baseChange_hom_bijective R A B).2 φe.toAlgHom
    obtain ⟨g, hg⟩ := (finiteEtale_baseChange_hom_bijective R B A).2 φe.symm.toAlgHom
    have hgf : g.comp f = AlgHom.id R A :=
      (finiteEtale_baseChange_hom_bijective R A A).1 (by
        apply Algebra.TensorProduct.ext_ring
        ext x
        have h1 : Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) f
            ((1 : ResidueField R) ⊗ₜ[R] x) = φe ((1 : ResidueField R) ⊗ₜ[R] x) :=
          congrFun (congrArg DFunLike.coe hf) ((1 : ResidueField R) ⊗ₜ[R] x)
        have h2 : Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) g
            (φe ((1 : ResidueField R) ⊗ₜ[R] x)) =
            φe.symm (φe ((1 : ResidueField R) ⊗ₜ[R] x)) :=
          congrFun (congrArg DFunLike.coe hg) (φe ((1 : ResidueField R) ⊗ₜ[R] x))
        have hcomp : Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) g
            (Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) f
              ((1 : ResidueField R) ⊗ₜ[R] x)) =
            ((1 : ResidueField R) ⊗ₜ[R] x) := by
          rw [h1, h2]
          exact AlgEquiv.symm_apply_apply φe ((1 : ResidueField R) ⊗ₜ[R] x)
        simpa [Algebra.TensorProduct.map_tmul] using hcomp)
    have hfg : f.comp g = AlgHom.id R B :=
      (finiteEtale_baseChange_hom_bijective R B B).1 (by
        apply Algebra.TensorProduct.ext_ring
        ext y
        have h1 : Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) g
            ((1 : ResidueField R) ⊗ₜ[R] y) = φe.symm ((1 : ResidueField R) ⊗ₜ[R] y) :=
          congrFun (congrArg DFunLike.coe hg) ((1 : ResidueField R) ⊗ₜ[R] y)
        have h2 : Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) f
            (φe.symm ((1 : ResidueField R) ⊗ₜ[R] y)) =
            φe (φe.symm ((1 : ResidueField R) ⊗ₜ[R] y)) :=
          congrFun (congrArg DFunLike.coe hf) (φe.symm ((1 : ResidueField R) ⊗ₜ[R] y))
        have hcomp : Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) f
            (Algebra.TensorProduct.map (AlgHom.id (ResidueField R) (ResidueField R)) g
              ((1 : ResidueField R) ⊗ₜ[R] y)) =
            ((1 : ResidueField R) ⊗ₜ[R] y) := by
          rw [h1, h2]
          exact AlgEquiv.apply_symm_apply φe ((1 : ResidueField R) ⊗ₜ[R] y)
        simpa [Algebra.TensorProduct.map_tmul] using hcomp)
    exact ⟨AlgEquiv.ofAlgHom f g hfg hgf⟩
  let εS : (S ⧸ I) ≃ₐ[ResidueField R] ResidueField R ⊗[R] S :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (maximalIdeal R)
  have : Algebra.Etale (ResidueField R) (S ⧸ I) :=
    Algebra.Etale.of_equiv εS.symm
  obtain ⟨A, ⟨eA⟩⟩ := exists_finiteEtale_lift R (S ⧸ I)
  let eA' : ResidueField R ⊗[R] (↑A.obj : Type u) ≃ₐ[ResidueField R] (S ⧸ I) := eA
  obtain ⟨eSA⟩ := hlift S (↑A.obj : Type u) (εS.symm.trans eA'.symm)
  let _ : Algebra (ResidueField R) (Fin n → ResidueField R) := Pi.algebra _ _
  have : IsScalarTower R (ResidueField R) (Fin n → ResidueField R) :=
    IsScalarTower.of_algebraMap_eq fun r => by ext i; simp
  let e_k : (S ⧸ I) ≃ₐ[ResidueField R] (Fin n → ResidueField R) :=
    AlgEquiv.extendScalarsOfSurjective (R := R) (S := ResidueField R) residue_surjective e
  let rid : ResidueField R ⊗[R] R ≃ₐ[ResidueField R] ResidueField R :=
    Algebra.TensorProduct.rid R (ResidueField R) (ResidueField R)
  let eProd : ResidueField R ⊗[R] (Fin n → R) ≃ₐ[ResidueField R] (Fin n → ResidueField R) :=
    (Algebra.TensorProduct.piRight R (ResidueField R) (ResidueField R) (fun _ : Fin n => R)).trans
      (AlgEquiv.piCongrRight fun _ => rid)
  let eA_fin : ResidueField R ⊗[R] (↑A.obj : Type u) ≃ₐ[ResidueField R] ResidueField R ⊗[R] (Fin n → R) :=
    (eA'.trans e_k).trans eProd.symm
  obtain ⟨eAF⟩ := hlift (↑A.obj : Type u) (Fin n → R) eA_fin
  exact ⟨eSA.trans eAF⟩

end HenselianSplitting

end DML.Tame
