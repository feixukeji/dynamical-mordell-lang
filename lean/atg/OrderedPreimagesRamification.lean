import PCFSurfaceDML
import HodgeIndex
import IntersectionProjectionFormula
import SurfaceBignessHeight
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# §7.1–§7.2 Ramification on spaces of ordered preimages (`OrderedPreimagesRamification`)

Formalizes Sections 7.1 and 7.2 of `main.tex` (lines 1066–1225).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace DML.OrderedPreimages

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace Filter
open IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.HodgeIndex DML.HeightGrowth DML.PCF

/-! ## Part 1: §7.1 — Choice of critical value (`lem:late`) -/

section LateCriticalValue

/-- Postcritical primes `𝒫_f = { f^j A : j ≥ 1, A ∈ Crit(f) }` (`main.tex`, line 1076). -/
def postcriticalPrimes {X : Scheme.{0}} (f : X ⟶ X) : Set X :=
  {P | ∃ A ∈ DML.Ramification.primes f, ∃ j : ℕ, 1 ≤ j ∧ (⇑f)^[j] A = P}

/-- A critical prime `R` is wandering if `j ↦ f^j R` is injective (`main.tex`, lines 1068–1081). -/
def WanderingCriticalPrime {X : Scheme.{0}} (f : X ⟶ X) (R : X) : Prop :=
  R ∈ DML.Ramification.primes f ∧ Function.Injective (fun n : ℕ => (⇑f)^[n] R)

/-- Any sequence of positive integers satisfies `a (n - 1) ≤ a n` at arbitrarily large `n ≥ 2`. -/
theorem lem_late_exists_deg_le {a : ℕ → ℕ} (ha : ∀ m, 1 ≤ a m) (N₀ : ℕ) :
    ∃ n : ℕ, max 2 N₀ ≤ n ∧ a (n - 1) ≤ a n := by
  by_contra h; push Not at h
  let M := max 2 N₀
  have hstep : ∀ k : ℕ, a (M + k + 1) < a (M + k) := fun k => by
    have hge : max 2 N₀ ≤ M + k + 1 := by
      have := le_max_left 2 N₀; have := le_max_right 2 N₀; omega
    simpa [Nat.add_sub_cancel] using h (M + k + 1) hge
  have hdec : ∀ k : ℕ, a (M + k) + k ≤ a M := fun k => by
    induction k with
    | zero => simp
    | succ k ih => have := hstep k; rw [show M + (k + 1) = M + k + 1 by omega]; omega
  have := hdec (a M); have := ha (M + a M); omega

/-- Combinatorial core of **Lemma `lem:late`** (`main.tex`, lines 1083–1102). -/
theorem lem_late_orbit_exclusion {X : Type*} (f : X → X) (Crit : Set X) (hCrit : Crit.Finite)
    (R : X) (_hR : R ∈ Crit) (hwander : Function.Injective (fun n : ℕ => f^[n] R))
    (deg : ℕ → ℕ) (hdeg : ∀ m, 1 ≤ deg m) (N₀ : ℕ) :
    ∃ n : ℕ, max 2 N₀ ≤ n ∧
      (∀ A ∈ Crit, f A ≠ f^[n] R) ∧
      (∀ A ∈ Crit, ∀ j : ℕ, 1 ≤ j → f^[j] A = f^[n] R → f^[j - 1] A = f^[n - 1] R) ∧
      deg (n - 1) ≤ deg n := by
  classical
  have hM1 : ∃ M₁ : ℕ, ∀ n : ℕ, M₁ ≤ n → ∀ A ∈ Crit, f A ≠ f^[n] R := by
    let Bad1 : Set ℕ := {n | ∃ A ∈ Crit, f A = f^[n] R}
    have hfin : Bad1.Finite := Set.Finite.subset ((hCrit.image f).preimage hwander.injOn) fun n hn => by
      obtain ⟨A, hA, hAn⟩ := hn; rw [Set.mem_preimage, ← hAn]; exact Set.mem_image_of_mem f hA
    by_cases hne : Bad1.Nonempty
    · exact ⟨hfin.toFinset.sup id + 1, fun n hn A hA hAn => by
        have := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨A, hA, hAn⟩); dsimp at this; omega⟩
    · exact ⟨0, fun n _ A hA hAn => hne ⟨n, A, hA, hAn⟩⟩
  have hM2 : ∃ M₂ : ℕ, ∀ n : ℕ, M₂ ≤ n →
      ∀ A ∈ Crit, ∀ j : ℕ, 1 ≤ j → f^[j] A = f^[n] R → f^[j - 1] A = f^[n - 1] R := by
    have hA : ∀ A ∈ Crit, ∃ M : ℕ, ∀ n j : ℕ, M ≤ n → 1 ≤ j →
        f^[j] A = f^[n] R → f^[j - 1] A = f^[n - 1] R := fun A _ => by
      by_cases hmeet : ∃ j₀ n₀ : ℕ, 1 ≤ j₀ ∧ f^[j₀] A = f^[n₀] R
      · obtain ⟨j₀, n₀, _, hA0⟩ := hmeet
        refine ⟨n₀ + 1, fun n j hMn _ hAn => ?_⟩
        by_cases hj0 : j ≤ j₀
        · have h1 : f^[j₀ - j] (f^[j] A) = f^[j₀] A := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj0]
          have h2 : f^[j₀ - j] (f^[j] A) = f^[j₀ - j + n] R := by rw [hAn, ← Function.iterate_add_apply]
          have := hwander (h2.symm.trans (h1.trans hA0)); omega
        · have hj0' : j₀ ≤ j := Nat.le_of_lt (Nat.lt_of_not_ge hj0)
          have h1 : f^[j - j₀] (f^[j₀] A) = f^[j] A := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj0']
          have h2 : f^[j - j₀] (f^[j₀] A) = f^[j - j₀ + n₀] R := by rw [hA0, ← Function.iterate_add_apply]
          have hjn : j - j₀ + n₀ = n := hwander (hAn.symm.trans (h1.symm.trans h2)).symm
          have hprev1 : f^[j - 1] A = f^[j - 1 - j₀ + n₀] R :=
            calc f^[j - 1] A = f^[j - 1 - j₀] (f^[j₀] A) := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
              _ = f^[j - 1 - j₀] (f^[n₀] R) := congrArg (f^[j - 1 - j₀]) hA0
              _ = f^[j - 1 - j₀ + n₀] R := (Function.iterate_add_apply f _ _ _).symm
          rwa [show j - 1 - j₀ + n₀ = n - 1 by omega] at hprev1
      · exact ⟨0, fun n j _ hj hAn => (hmeet ⟨j, n, hj, hAn⟩).elim⟩
    choose g hg using hA
    exact ⟨hCrit.toFinset.attach.sup fun x => g x.1 (hCrit.mem_toFinset.mp x.2),
      fun n hn A hA j hj hAn => hg A hA n j (le_trans (Finset.le_sup
        (f := fun x : {x // x ∈ hCrit.toFinset} => g x.1 (hCrit.mem_toFinset.mp x.2))
        (Finset.mem_attach _ ⟨A, hCrit.mem_toFinset.mpr hA⟩)) hn) hj hAn⟩
  obtain ⟨M₁, hM1⟩ := hM1; obtain ⟨M₂, hM2⟩ := hM2
  obtain ⟨n, hn, hdeg_le⟩ := lem_late_exists_deg_le hdeg (max (max 2 N₀) (max M₁ M₂))
  exact ⟨n, by omega, hM1 n (by omega), hM2 n (by omega), hdeg_le⟩

/-- **Geometric preimage count bound (`main.tex`, lines 1086–1087, 1179–1180)**. -/
theorem card_embeddings_le_of_finrank_le {F L Ω : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    {s : ℕ} (hdeg : Module.finrank F L ≤ s) : Nat.card (L →ₐ[F] Ω) ≤ s := by
  rw [Nat.card_eq_fintype_card, AlgHom.card]; exact hdeg

/-- **Surface `lem:late` (`main.tex`, lines 1083–1102)**. -/
theorem lem_late_surface {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsVeryAmple π) (R : X) (hR : WanderingCriticalPrime f R) (N₀ : ℕ) :
    ∃ n : ℕ, max 2 N₀ ≤ n ∧
      (∀ A ∈ DML.Ramification.primes f, f A ≠ (⇑f)^[n] R) ∧
      (∀ A ∈ DML.Ramification.primes f, ∀ j : ℕ, 1 ≤ j →
        (⇑f)^[j] A = (⇑f)^[n] R → (⇑f)^[j - 1] A = (⇑f)^[n - 1] R) ∧
      intersection π dim H (primeLine ((⇑f)^[n - 1] R)) ≤
        intersection π dim H (primeLine ((⇑f)^[n] R)) := by
  have := IsProjective.isProper π
  have hR_ht : Order.height R = 1 := hR.1.1
  have hB_ht : ∀ m : ℕ, Order.height ((⇑f)^[m] R) = 1 := fun m => by
    rw [height_iterate π f R m, hR_ht]
  have hH_amp : H.IsAmple := ample_of_very hH
  have hwt_pos : ∀ m : ℕ, 0 < intersection π dim H (primeLine ((⇑f)^[m] R)) := fun m => by
    rw [intersection_comm π dim H (primeLine ((⇑f)^[m] R)), intersection_prime π dim (hB_ht m) H]
    exact weight_pos ((⇑f)^[m] R) π (hB_ht m) hH_amp
  obtain ⟨n, hn, h1, h2, h3⟩ := lem_late_orbit_exclusion (⇑f) (DML.Ramification.primes f)
    (primes_finite π dim f hf) R hR.1 hR.2
    (fun m => (intersection π dim H (primeLine ((⇑f)^[m] R))).toNat)
    (fun m => by have := hwt_pos m; omega) N₀
  exact ⟨n, hn, h1, h2, by have := (hwt_pos (n - 1)).le; have := (hwt_pos n).le; omega⟩

/-- **Projection-formula generic degree bound on `B_{n-1} → B_n` (`main.tex`, lines 1096–1100)**. -/
theorem lem_late_preimage_degree_bound {d e degPrev degCurr : ℕ}
    (hdegCurr : 0 < degCurr) (hdeg_le : degPrev ≤ degCurr)
    (hproj : d * degPrev = e * degCurr) : e ≤ d :=
  Nat.le_of_mul_le_mul_right
    (calc e * degCurr = d * degPrev := hproj.symm
      _ ≤ d * degCurr := Nat.mul_le_mul_left d hdeg_le) hdegCurr

/-- Numerical invariance of intersection numbers under line bundle isomorphism. -/
theorem intersection_eq_of_isomorphic {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {A B : X.Line} (hAB : A.Isomorphic B) (M : X.Line) :
    intersection π dim A M = intersection π dim B M := by
  obtain ⟨u, hu⟩ := hAB
  have hwt : ∀ x : X, Order.height x = 1 → weight A x = weight B x := by
    intro x hx
    have hprin0 : weight (LineBundle.principal X.𝒪 u) x = 0 := by
      have ht : (LineBundle.principal X.𝒪 u).Reg u := LineBundle.reg_principal X.𝒪 u
      have huv : ∀ v : X, IsUnit (u.val v) := fun v => by
        have h1 : (u.val v : X.𝒪.stalk v) * (u.inv v : X.𝒪.stalk v) = 1 := by
          have hmul := congrArg (fun f : X.𝒪.Raw => (f v : X.𝒪.stalk v)) u.val_inv
          simpa [Units.val_mul] using hmul
        exact isUnit_iff_exists_inv.mpr ⟨u.inv v, h1⟩
      have hne : (incl x).rawMap u.val ≠ 0 := fun e =>
        (((incl x).isUnit_rawMap u.val (genericPoint (locus x))).mpr
          (huv (incl x (genericPoint (locus x))))).ne_zero (congrFun e (genericPoint (locus x)))
      have := IsProjective.of_isClosedImmersion (incl x)
      have := IsProjective.comp (incl x) π
      rw [weight, degree_eq_zeros (incl x ≫ π) (locus_dim x hx) (ht.pull (incl x)) hne]
      unfold zeros
      rw [finsum_eq_zero_of_forall_eq_zero fun v => ?_, Nat.cast_zero]
      have hvan : vanishing ((incl x).rawMap u.val) v = 0 := by
        rw [vanishing_eq_zero]; exact ((incl x).isUnit_rawMap u.val v).mpr (huv v.1)
      change (vanishing ((incl x).rawMap u.val) v).toNat = 0; rw [hvan]; rfl
    have hmul : weight B x = weight (LineBundle.principal X.𝒪 u) x + weight A x := by
      rw [← hu]; exact weight_mul_prime π hx (LineBundle.principal X.𝒪 u) A
    omega
  rw [intersection_comm π dim A M, intersection_comm π dim B M]
  exact intersection_numeric π dim A B M hwt

/-- **Polarized intersection scaling on a surface (`main.tex`, lines 1096–1099, 1192)**. -/
theorem intersection_polarized_pull {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsVeryAmple π) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ d)) (M : X.Line) :
    intersection π dim H (f.lineMap M) = (d : ℤ) * intersection π dim H M := by
  have hpow : ∀ k : ℕ, intersection π dim (H ^ k) (f.lineMap M) =
      (k : ℤ) * intersection π dim H (f.lineMap M) := fun k => by
    induction k with
    | zero =>
      have h0 : intersection π dim (f.lineMap M) (1 : X.Line) = 0 := by
        have h := intersection_mul π dim (f.lineMap M) (1 : X.Line) 1; rw [mul_one] at h; linarith
      rw [pow_zero, Nat.cast_zero, zero_mul, intersection_comm π dim (1 : X.Line), h0]
    | succ k ih =>
      rw [pow_succ, intersection_comm π dim (H ^ k * H) (f.lineMap M), intersection_mul,
        ← intersection_comm π dim (H ^ k) (f.lineMap M), ← intersection_comm π dim H (f.lineMap M),
        ih, Nat.cast_succ]; ring
  have h1 := intersection_projection_formula π dim f hf H M
  rw [intersection_eq_of_isomorphic π dim hpol (f.lineMap M), hpow d] at h1
  have hHH_pos : 0 < intersection π dim H H := very_ample_intersection_pos π dim hH
  have hdeg : coverDegree f = d ^ 2 := by
    have hHH := intersection_projection_formula π dim f hf H H
    rw [intersection_eq_of_isomorphic π dim hpol ((Scheme.Hom.lineMap f) H),
      intersection_comm π dim (H ^ d) ((Scheme.Hom.lineMap f) H),
      intersection_eq_of_isomorphic π dim hpol (H ^ d)] at hHH
    have hsq : intersection π dim (H ^ d) (H ^ d) = ((d : ℤ) ^ 2) * intersection π dim H H := by
      rw [← zpow_natCast H d, intersection_zpow, intersection_comm π dim _ H, intersection_zpow]; ring
    rw [hsq] at hHH
    have hdegZ : (coverDegree f : ℤ) = ((d ^ 2 : ℕ) : ℤ) := by
      push_cast; exact mul_right_cancel₀ hHH_pos.ne' hHH.symm
    exact_mod_cast hdegZ
  rw [hdeg] at h1
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by omega) : (d : ℤ) ≠ 0); push_cast at h1; linarith

end LateCriticalValue

/-! ## Part 2: §7.1 — Ordered preimage space `𝒲_{r,l}(f)` (`eq:ordered`) and clopen diagonals -/

section OrderedPreimageSpace

/-- Iterated `m`-th power of a scheme endomorphism `f : X ⟶ X`. -/
def schemeIterate {X : Scheme.{0}} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | m + 1 => schemeIterate f m ≫ f

/-- The `r`-fold fiber product of `f^l : X ⟶ X` over `X`. -/
def fiberProductPow {X : Scheme.{0}} (f : X ⟶ X) (l : ℕ) : (r : ℕ) → Σ (Y : Scheme.{0}), Y ⟶ X
  | 0 => ⟨X, 𝟙 X⟩
  | r + 1 =>
    let prev := fiberProductPow f l r
    ⟨pullback prev.2 (schemeIterate f l), pullback.fst prev.2 (schemeIterate f l) ≫ prev.2⟩

/-- Coordinate projection `pr_j : (fiberProductPow f l r).1 ⟶ X` for `j : Fin r`. -/
def fiberProductPowProj {X : Scheme.{0}} (f : X ⟶ X) (l : ℕ) (r : ℕ) (j : Fin r) :
    (fiberProductPow f l r).1 ⟶ X :=
  match r, j with
  | 0, j => Fin.elim0 j
  | k + 1, j =>
    if h : j.1 = 0 then pullback.snd (fiberProductPow f l k).2 (schemeIterate f l)
    else pullback.fst (fiberProductPow f l k).2 (schemeIterate f l) ≫
      fiberProductPowProj f l k ⟨j.1 - 1, by omega⟩

theorem schemeIterate_isFinite {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] (l : ℕ) :
    IsFinite (schemeIterate f l) := by
  induction l with
  | zero => exact inferInstanceAs (IsFinite (𝟙 X))
  | succ _ ih => have := ‹IsFinite f›; have := ih; exact MorphismProperty.comp_mem _ _ _ ih inferInstance

theorem schemeIterate_isDominant {X : Scheme.{0}} (f : X ⟶ X) [IsDominant f] (l : ℕ) :
    IsDominant (schemeIterate f l) := by
  induction l with
  | zero => exact inferInstanceAs (IsDominant (𝟙 X))
  | succ _ ih => have := ‹IsDominant f›; have := ih; exact MorphismProperty.comp_mem _ _ _ ih inferInstance

theorem fiberProductPow_isFinite_fst {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] (l : ℕ) :
    ∀ r : ℕ, IsFinite (fiberProductPow f l r).2
  | 0 => inferInstanceAs (IsFinite (𝟙 X))
  | r + 1 => by
    have h1 := MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (fiberProductPow f l r).2 (schemeIterate f l)).flip (schemeIterate_isFinite f l)
    have h2 := fiberProductPow_isFinite_fst f l r
    exact MorphismProperty.comp_mem (W := @IsFinite) _ _ h1 h2

/-- A finite dominant morphism is surjective (proper + dense range ⇒ surjective). -/
theorem surjective_of_isFinite_isDominant {X Y : Scheme.{0}}
    (h : X ⟶ Y) [IsFinite h] [IsDominant h] : AlgebraicGeometry.Surjective h := by
  have := (IsFinite.iff_isProper_and_isAffineHom.mp ‹IsFinite h›).1
  have hclosed : IsClosed (Set.range h) := h.isClosedMap.isClosed_range
  exact ⟨fun y => by
    have hy : y ∈ closure (Set.range h) := by rw [h.denseRange.closure_eq]; trivial
    rwa [hclosed.closure_eq] at hy⟩

theorem fiberProductPow_isDominant_fst {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (l : ℕ) : ∀ r : ℕ, IsDominant (fiberProductPow f l r).2
  | 0 => inferInstanceAs (IsDominant (𝟙 X))
  | r + 1 => by
    have := schemeIterate_isFinite f l; have := schemeIterate_isDominant f l
    have := MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (fiberProductPow f l r).2 (schemeIterate f l)).flip
      (surjective_of_isFinite_isDominant (schemeIterate f l))
    have : IsDominant (pullback.fst (fiberProductPow f l r).2 (schemeIterate f l)) := inferInstance
    have := fiberProductPow_isDominant_fst f l r
    change IsDominant (pullback.fst (fiberProductPow f l r).2 (schemeIterate f l) ≫ (fiberProductPow f l r).2)
    infer_instance

/-- Every coordinate projection `pr_j : P_r(l) ⟶ X` is finite (`main.tex`, lines 1117–1118). -/
theorem fiberProductPowProj_isFinite {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] (l : ℕ) :
    ∀ {r : ℕ} (j : Fin r), IsFinite (fiberProductPowProj f l r j)
  | 0, j => Fin.elim0 j
  | r + 1, j => by
    by_cases h : j.1 = 0
    · have heq : fiberProductPowProj f l (r + 1) j =
          pullback.snd (fiberProductPow f l r).2 (schemeIterate f l) := by simp [fiberProductPowProj, h]
      rw [heq]
      exact MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (fiberProductPow f l r).2 (schemeIterate f l))
        (fiberProductPow_isFinite_fst f l r)
    · have hlt : j.1 - 1 < r := by have := j.2; omega
      have heq : fiberProductPowProj f l (r + 1) j =
          pullback.fst (fiberProductPow f l r).2 (schemeIterate f l) ≫
            fiberProductPowProj f l r ⟨j.1 - 1, hlt⟩ := by simp [fiberProductPowProj, h]
      rw [heq]; have := schemeIterate_isFinite f l
      have h1 : IsFinite (pullback.fst (fiberProductPow f l r).2 (schemeIterate f l)) :=
        MorphismProperty.of_isPullback
          (IsPullback.of_hasPullback (fiberProductPow f l r).2 (schemeIterate f l)).flip
          (schemeIterate_isFinite f l)
      have h2 := fiberProductPowProj_isFinite f l (r := r) ⟨j.1 - 1, hlt⟩
      exact MorphismProperty.comp_mem (W := @IsFinite) _ _ h1 h2
  termination_by r => r

/-- Every coordinate projection `pr_j : P_r(l) ⟶ X` is dominant (`main.tex`, lines 1118–1119). -/
theorem fiberProductPowProj_isDominant {X : Scheme.{0}}
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (l : ℕ) :
    ∀ {r : ℕ} (j : Fin r), IsDominant (fiberProductPowProj f l r j)
  | 0, j => Fin.elim0 j
  | r + 1, j => by
    by_cases h : j.1 = 0
    · have heq : fiberProductPowProj f l (r + 1) j =
          pullback.snd (fiberProductPow f l r).2 (schemeIterate f l) := by simp [fiberProductPowProj, h]
      rw [heq]
      have hsurj : AlgebraicGeometry.Surjective (fiberProductPow f l r).2 :=
        @surjective_of_isFinite_isDominant _ _ (fiberProductPow f l r).2
          (fiberProductPow_isFinite_fst f l r) (fiberProductPow_isDominant_fst f l r)
      have : AlgebraicGeometry.Surjective (pullback.snd (fiberProductPow f l r).2 (schemeIterate f l)) :=
        MorphismProperty.of_isPullback
          (IsPullback.of_hasPullback (fiberProductPow f l r).2 (schemeIterate f l)) hsurj
      infer_instance
    · have hlt : j.1 - 1 < r := by have := j.2; omega
      have heq : fiberProductPowProj f l (r + 1) j =
          pullback.fst (fiberProductPow f l r).2 (schemeIterate f l) ≫
            fiberProductPowProj f l r ⟨j.1 - 1, hlt⟩ := by simp [fiberProductPowProj, h]
      rw [heq]
      have hsurj : AlgebraicGeometry.Surjective (schemeIterate f l) :=
        @surjective_of_isFinite_isDominant _ _ (schemeIterate f l)
          (schemeIterate_isFinite f l) (schemeIterate_isDominant f l)
      have : AlgebraicGeometry.Surjective (pullback.fst (fiberProductPow f l r).2 (schemeIterate f l)) :=
        MorphismProperty.of_isPullback
          (IsPullback.of_hasPullback (fiberProductPow f l r).2 (schemeIterate f l)).flip hsurj
      have : IsDominant (pullback.fst (fiberProductPow f l r).2 (schemeIterate f l)) := inferInstance
      have := fiberProductPowProj_isDominant f l (r := r) ⟨j.1 - 1, hlt⟩; infer_instance
  termination_by r => r

/-- The pairwise distinctness locus in `P_r(l)` (`eq:ordered`, `main.tex`, lines 1106–1112). -/
def distinctPreimageSet {X : Scheme.{0}} (f : X ⟶ X) (l r : ℕ) : Set (fiberProductPow f l r).1 :=
  {p | ∀ i j : Fin r, i ≠ j →
    (fiberProductPowProj f l r i ≫ schemeIterate f (l - 1)) p ≠
    (fiberProductPowProj f l r j ≫ schemeIterate f (l - 1)) p}

/-- A closed immersion of locally Noetherian schemes with bijective stalk maps has open range. -/
theorem isOpen_range_of_isClosedImmersion_stalk_bijective {Y Z : Scheme.{0}}
    [IsLocallyNoetherian Z] (Δ : Y ⟶ Z) [IsClosedImmersion Δ]
    (hbij : ∀ y : Y, Function.Bijective (Δ.stalkMap y)) : IsOpen (Set.range Δ) := by
  rw [isOpen_iff_mem_nhds]; rintro z ⟨y, rfl⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, _⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (Δ y)) isOpen_univ
  let R := Γ(Z, U); let S := Γ(Y, Δ ⁻¹ᵁ U)
  have hU' : IsAffineOpen U := hU
  have hpreU : IsAffineOpen (Δ ⁻¹ᵁ U) := hU'.preimage Δ
  let φ : R →+* S := (Δ.app U).hom
  obtain ⟨sFin, hs_span⟩ :=
    (isNoetherianRing_iff_ideal_fg R).mp
      (IsLocallyNoetherian.component_noetherian (⟨U, hU⟩ : Z.affineOpens)) (RingHom.ker φ)
  let g : Fin sFin.card → R := fun i => (sFin.equivFin.symm i).1
  have hg_span : Ideal.span (Set.range g) = RingHom.ker φ := by
    have himg : Set.range g = (sFin : Set R) :=
      Set.ext fun x => ⟨fun ⟨i, hi⟩ => hi ▸ (sFin.equivFin.symm i).2, fun hx => ⟨sFin.equivFin ⟨x, hx⟩, by simp [g]⟩⟩
    rw [himg]; exact hs_span
  let p := hU'.primeIdealOf ⟨Δ y, hzU⟩
  let _ : Algebra R (Z.presheaf.stalk (Δ y)) := (Z.presheaf.germ U (Δ y) hzU).hom.toAlgebra
  have hloc_stalk : IsLocalization.AtPrime (Z.presheaf.stalk (Δ y)) p.asIdeal := hU'.isLocalization_stalk ⟨Δ y, hzU⟩
  have hg_stalk : ∀ i, algebraMap R (Z.presheaf.stalk (Δ y)) (g i) = 0 := fun i => by
    have hφ0 : (Δ.app U) (g i) = 0 := by
      have : g i ∈ RingHom.ker φ := by rw [← hg_span]; exact Ideal.subset_span ⟨i, rfl⟩
      exact this
    have h0 : Δ.stalkMap y (Z.presheaf.germ U (Δ y) hzU (g i)) = 0 := by
      rw [Δ.germ_stalkMap_apply U y hzU (g i), hφ0, map_zero]
    exact (hbij y).1 (h0.trans (map_zero _).symm)
  choose s hs_ann using fun i =>
    (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl (Z.presheaf.stalk (Δ y)) (g i)).mp (hg_stalk i)
  let sProd : R := ∏ i, (s i).1; let V : Z.Opens := Z.basicOpen sProd
  have hV_aff : IsAffineOpen V := hU'.basicOpen sProd
  have hsProd_notp : sProd ∉ p.asIdeal := Submonoid.prod_mem _ fun i _ => (s i).2
  have hzV : Δ y ∈ V := by
    rw [Scheme.mem_basicOpen Z sProd (Δ y) hzU]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (I := p.asIdeal) (Z.presheaf.stalk (Δ y)) sProd).mpr hsProd_notp
  have hV_le : V ≤ U := Z.basicOpen_le sProd
  have hsProd_ann : ∀ i, sProd * g i = 0 := fun i => by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => (s j).1) (Finset.mem_univ i)
    dsimp only [sProd]; rw [hq, mul_comm (s i).1 q, mul_assoc, hs_ann i, mul_zero]
  have hV_sub : (V : Set Z) ⊆ Set.range Δ := by
    let ΔV : (Δ ⁻¹ᵁ V : Scheme) ⟶ (V : Scheme) := Δ ∣_ V
    have : IsClosedImmersion ΔV := MorphismProperty.of_isPullback (isPullback_morphismRestrict Δ V).flip inferInstance
    let _ : Algebra R Γ(Z, V) := (Z.presheaf.map (homOfLE hV_le).op).hom.toAlgebra
    have _ : IsLocalization (Submonoid.powers sProd) Γ(Z, V) := hU'.isLocalization_basicOpen sProd
    have hunit_s : IsUnit ((Z.presheaf.map (homOfLE hV_le).op).hom sProd) :=
      IsLocalization.map_units Γ(Z, V) ⟨sProd, Submonoid.mem_powers sProd⟩
    have hker_V : Ideal.map (Z.presheaf.map (homOfLE hV_le).op).hom (RingHom.ker φ) ≤ ⊥ := by
      rw [← hg_span, Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hunit_s.mul_right_eq_zero.mp (by rw [← map_mul, hsProd_ann i, map_zero])
    have hψV_inj : Function.Injective (Δ.app V).hom := by
      have hcomm : ∀ r : R, (Δ.app V).hom ((Z.presheaf.map (homOfLE hV_le).op).hom r) =
          (Y.presheaf.map (homOfLE (Δ.preimage_mono hV_le)).op).hom (φ r) := fun r =>
        ConcreteCategory.congr_hom (Δ.naturality (homOfLE hV_le).op) r
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro x hx
      have hΔV_eq : Δ ⁻¹ᵁ V = Y.basicOpen (φ sProd) := by
        ext x; by_cases hx : Δ x ∈ U
        · have hx' : x ∈ Δ ⁻¹ᵁ U := hx
          have h1 := Scheme.mem_basicOpen Z sProd (Δ x) hx
          have h2 := isUnit_map_iff (RingEquiv.ofBijective (Δ.stalkMap x).hom (hbij x))
            (Z.presheaf.germ U (Δ x) hx sProd)
          have h3 := Δ.germ_stalkMap_apply U x hx sProd
          have h4 := Scheme.mem_basicOpen Y (φ sProd) x hx'
          change Δ x ∈ V ↔ x ∈ Y.basicOpen (φ sProd)
          rw [h1, h4]; exact h2.symm.trans (iff_of_eq (congrArg IsUnit h3))
        · exact iff_of_false (fun h => hx (hV_le h)) (fun h => hx (Y.basicOpen_le (φ sProd) h))
      let _ : Algebra ↑S ↑Γ(Y, Δ ⁻¹ᵁ V) := (Y.presheaf.map (homOfLE (Δ.preimage_mono hV_le)).op).hom.toAlgebra
      have : IsLocalization.Away (φ sProd) ↑Γ(Y, Δ ⁻¹ᵁ V) :=
        hpreU.isLocalization_of_eq_basicOpen (φ sProd) (homOfLE (Δ.preimage_mono hV_le)) hΔV_eq
      obtain ⟨⟨r, d⟩, hxk⟩ := IsLocalization.surj (Submonoid.powers sProd) x
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff d.1 sProd).mp d.2
      have hxk' : x * (Z.presheaf.map (homOfLE hV_le).op).hom (sProd ^ k) =
          (Z.presheaf.map (homOfLE hV_le).op).hom r :=
        (congrArg (x * ·) (congrArg _ hk.symm)).symm.trans hxk
      have hψr0 : (Y.presheaf.map (homOfLE (Δ.preimage_mono hV_le)).op).hom (φ r) = 0 := by
        rw [← hcomm r, ← hxk', map_mul, hx, zero_mul]
      obtain ⟨⟨t, ht⟩, ht0⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ sProd)) ↑Γ(Y, Δ ⁻¹ᵁ V) (φ r)).mp hψr0
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff t (φ sProd)).mp ht
      have htm0 : φ sProd ^ m * φ r = 0 := by rw [hm]; exact ht0
      have hres0 : (Z.presheaf.map (homOfLE hV_le).op).hom (sProd ^ m * r) = 0 :=
        hker_V (Ideal.mem_map_of_mem _ (show φ (sProd ^ m * r) = 0 by rw [map_mul, map_pow, htm0]))
      have hmul0 : x * (Z.presheaf.map (homOfLE hV_le).op).hom (sProd ^ (m + k)) = 0 := by
        calc _ = (x * (Z.presheaf.map (homOfLE hV_le).op).hom (sProd ^ k)) *
              (Z.presheaf.map (homOfLE hV_le).op).hom (sProd ^ m) := by rw [pow_add, map_mul]; ring
          _ = (Z.presheaf.map (homOfLE hV_le).op).hom (sProd ^ m * r) := by rw [hxk', map_mul, mul_comm]
          _ = 0 := hres0
      rw [map_pow] at hmul0; exact (hunit_s.pow (m + k)).mul_left_eq_zero.mp hmul0
    have hinj_V : Function.Injective ΔV.appTop := by
      rw [morphismRestrict_appTop]
      let heqZ : (V : TopologicalSpace.Opens ↑Z) ⟶ V.ι ''ᵁ (⊤ : (V : Scheme).Opens) :=
        eqToHom (by ext x; simp : V.ι ''ᵁ (⊤ : (V : Scheme).Opens) = V).symm
      have : IsIso (Z.presheaf.map heqZ.op) := by have : IsIso heqZ := inferInstance; infer_instance
      have hnat := Δ.naturality heqZ.op
      have : IsIso (Y.presheaf.map ((Opens.map Δ.base).map heqZ.op.unop).op) := by
        have : IsIso ((Opens.map Δ.base).map heqZ.op.unop) := inferInstance; infer_instance
      intro a b hab
      have hab0 : (Δ.app (V.ι ''ᵁ (⊤ : (V : Scheme).Opens))).hom a =
          (Δ.app (V.ι ''ᵁ (⊤ : (V : Scheme).Opens))).hom b :=
        (ConcreteCategory.bijective_of_isIso
          (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage Δ V ⊤)).op)).1 hab
      have h1 := ConcreteCategory.congr_hom hnat a; have h2 := ConcreteCategory.congr_hom hnat b
      exact (ConcreteCategory.bijective_of_isIso (Z.presheaf.map heqZ.op)).1
        (hψV_inj (h1.trans ((congrArg _ hab0).trans h2.symm)))
    have hΔV_ker : ΔV.ker = ⊥ := by
      have _ : IsAffine (V : Scheme) := hV_aff
      refine Scheme.IdealSheafData.ext_of_isAffine ?_
      rw [Scheme.Hom.ker_apply]
      have hbot : (⊥ : (V : Scheme).IdealSheafData).ideal ⟨⊤, isAffineOpen_top (V : Scheme)⟩ = ⊥ := rfl
      rw [hbot, RingHom.ker_eq_bot_iff_eq_zero]; intro x hx; exact hinj_V (hx.trans (map_zero _).symm)
    have hIsIso : IsIso ΔV := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hΔV_ker
    intro z' hz'
    let g : (V : Scheme.{0}) ⟶ (Δ ⁻¹ᵁ V : Scheme.{0}) := @CategoryTheory.inv Scheme.{0} _ _ _ ΔV hIsIso
    have hy' : ΔV (g ⟨z', hz'⟩) = ⟨z', hz'⟩ :=
      congrArg (fun f : (V : Scheme.{0}) ⟶ (V : Scheme.{0}) => f ⟨z', hz'⟩)
        (@IsIso.inv_hom_id Scheme.{0} _ _ _ ΔV hIsIso)
    refine ⟨(g ⟨z', hz'⟩).1, ?_⟩
    have hval : (ΔV ≫ V.ι) (g ⟨z', hz'⟩) = z' := congrArg Subtype.val hy'
    rwa [morphismRestrict_ι] at hval
  exact Filter.mem_of_superset (V.isOpen.mem_nhds hzV) hV_sub

/-- A closed immersion of locally Noetherian schemes whose stalk maps are all bijective
is an open immersion. -/
theorem isOpenImmersion_of_isClosedImmersion_stalk_bijective {Y Z : Scheme.{0}}
    [IsLocallyNoetherian Z] (Δ : Y ⟶ Z) [IsClosedImmersion Δ]
    (hbij : ∀ y : Y, Function.Bijective (Δ.stalkMap y)) : IsOpenImmersion Δ := by
  have : ∀ y : Y, IsIso (Δ.stalkMap y) := fun y => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij y)
  exact IsOpenImmersion.of_isIso_stalkMap Δ
    { toIsEmbedding := Δ.isClosedEmbedding.toIsEmbedding
      isOpen_range := isOpen_range_of_isClosedImmersion_stalk_bijective Δ hbij }

/-- **Open-and-closed diagonal over a finite étale cover (`main.tex`, lines 1121–1125)**. -/
theorem diagonal_isClopen_of_finite_etale {Y O : Scheme.{0}} [AlgebraicGeometry.IsIntegral O]
    [IsLocallyNoetherian Y] (g : Y ⟶ O) [IsFinite g] [Etale g] :
    IsClopen (Set.range (pullback.diagonal g)) ∧ IsOpenImmersion (pullback.diagonal g) := by
  let Z := pullback g g; let Δ : Y ⟶ Z := pullback.diagonal g
  have hΔ_fst : Δ ≫ pullback.fst g g = 𝟙 Y := pullback.diagonal_fst g
  have : IsClosedImmersion Δ := inferInstance
  have : Etale Δ := by
    have : Etale (Δ ≫ pullback.fst g g) := by rw [hΔ_fst]; infer_instance
    exact Etale.of_comp Δ (pullback.fst g g)
  have hbij : ∀ y : Y, Function.Bijective (Δ.stalkMap y) := fun y => by
    refine ⟨?_, Δ.stalkMap_surjective y⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, _⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (Δ y)) isOpen_univ
    let V : Y.Opens := Δ ⁻¹ᵁ U; have hV : IsAffineOpen V := hU.preimage Δ
    let φV : Γ(Z, U) →+* Γ(Y, V) := (Δ.appLE U V (fun _ hx => hx)).hom
    let _ : Algebra Γ(Z, U) Γ(Y, V) := φV.toAlgebra
    have : Algebra.Etale Γ(Z, U) Γ(Y, V) := Δ.etale_appLE hU hV (fun _ hx => hx)
    have : Algebra.Smooth Γ(Z, U) Γ(Y, V) := inferInstance
    have hφV_flat : φV.Flat := Algebra.Smooth.flat Γ(Z, U) Γ(Y, V)
    have hyV : y ∈ V := by simpa [V] using hyU
    let iso := IsAffineOpen.arrowStalkMapIso Δ U hU V hV (fun _ hx => hx) hyV
    let q := hV.primeIdealOf ⟨y, hyV⟩; let p := hU.primeIdealOf ⟨Δ y, hyV⟩
    have hqp' : p.asIdeal = Ideal.comap φV q.asIdeal :=
      congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV (fun _ hx => hx) hyV).1).symm
    let ψ := Localization.localRingHom p.asIdeal q.asIdeal φV hqp'
    have hψ_flat : ψ.Flat := RingHom.Flat.localRingHom hφV_flat q.asIdeal p.asIdeal hqp'
    let _ := ψ.toAlgebra; have : IsLocalHom ψ := inferInstance
    have : Module.Flat (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) := hψ_flat
    have : Module.FaithfullyFlat (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hψ_inj : Function.Injective ψ := fun a b hab => by
      apply sub_eq_zero.mp; have h0 : ψ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      let f := Algebra.linearMap (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)
      have hmk := Module.FaithfullyFlat.tensorProduct_mk_injective
        (A := Localization.AtPrime p.asIdeal) (B := Localization.AtPrime q.asIdeal) (Localization.AtPrime p.asIdeal)
      have hcomp : (TensorProduct.rid _ _).toLinearMap.comp (TensorProduct.mk _ _ _ 1) = f := by
        apply LinearMap.ext; intro r; simp [f, Algebra.algebraMap_eq_smul_one]
      have hinj_f : Function.Injective f := by
        rw [← hcomp]; exact (TensorProduct.rid _ _).injective.comp hmk
      exact hinj_f (h0.trans (map_zero f).symm)
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso iso.hom.left).1; apply hψ_inj
    exact (ConcreteCategory.congr_hom iso.hom.w a).trans
      ((congrArg iso.hom.right.hom hab).trans (ConcreteCategory.congr_hom iso.hom.w b).symm)
  have hoi := isOpenImmersion_of_isClosedImmersion_stalk_bijective Δ hbij
  exact ⟨⟨Δ.isClosedEmbedding.isClosed_range, Δ.isOpenEmbedding.isOpen_range⟩, hoi⟩

/-- Function-field model of `eq:ordered` (`main.tex`, lines 1106–1112). -/
def OrderedPreimageConfig {F L Ω : Type*} [Field F] [Field L] [Algebra F L]
    [Field Ω] [Algebra F Ω] (f_lm1 : F →ₐ[F] F) (r : ℕ) : Type _ :=
  { ι : Fin r → (L →ₐ[F] Ω) //
    ∀ i j : Fin r, i ≠ j → ∃ x : F, ι i (algebraMap F L (f_lm1 x)) ≠ ι j (algebraMap F L (f_lm1 x)) }

/-- Existence of ordered preimage configurations over an algebraically closed field extension. -/
theorem exists_orderedPreimageConfig {F L Ω : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (f_lm1 : F →ₐ[F] F) (r : ℕ)
    (hr : r ≤ Module.finrank F L)
    (hsep : ∀ (a b : L →ₐ[F] Ω), a ≠ b →
      ∃ x : F, a (algebraMap F L (f_lm1 x)) ≠ b (algebraMap F L (f_lm1 x))) :
    Nonempty (OrderedPreimageConfig (F := F) (L := L) (Ω := Ω) f_lm1 r) := by
  classical
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (L →ₐ[F] Ω)
  have hcard : r ≤ n := by
    have hnat : Nat.card (L →ₐ[F] Ω) = n := Nat.card_eq_of_equiv_fin eFin
    rw [← hnat, Nat.card_eq_fintype_card, AlgHom.card]; exact hr
  let emb : Fin r → (L →ₐ[F] Ω) := fun j => eFin.symm ⟨j.1, lt_of_lt_of_le j.2 hcard⟩
  exact ⟨⟨emb, fun i j hij => hsep (emb i) (emb j) fun heq =>
    hij (Fin.ext (by simpa using congrArg Fin.val (eFin.symm.injective heq)))⟩⟩

/-- Pigeonhole ramification selection (`main.tex`, lines 1179–1188). -/
theorem exists_index_not_mem_of_card_le {α : Type*} {r s : ℕ} (hr : r = s + 1)
    (z : Fin r → α) (hz : Function.Injective z) {S : Set α}
    (hS : ∀ (T : Finset α), (∀ a ∈ T, a ∈ S) → T.card ≤ s) : ∃ j : Fin r, z j ∉ S := by
  classical
  by_contra hall; push Not at hall
  have hT : (Finset.univ.image z).card = r := by rw [Finset.card_image_of_injective _ hz, Finset.card_fin]
  have hle := hS (Finset.univ.image z) fun _ ha => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; exact hall k
  omega

end OrderedPreimageSpace

/-! ## Part 3: §7.2 — Local Jacobian estimate (`lem:jac`) -/

section LocalJacobianEstimate

/-- Adjugate chain-rule valuation step (`main.tex`, lines 1140–1147). -/
theorem adjugate_valuation_step {B : Type*} [CommRing B] (v : B → WithTop ℤ)
    (hv_nonneg : ∀ b : B, 0 ≤ v b) (hv_mul : ∀ a b : B, v (a * b) = v a + v b)
    (hv_sub : ∀ a b : B, min (v a) (v b) ≤ v (a - b))
    (M : Fin 2 → Fin 2 → B) (Dφg : Fin 2 → B) (g₀ g₁ : B)
    (hchain0 : Dφg 0 = g₀ * M 0 0 + g₁ * M 0 1)
    (hchain1 : Dφg 1 = g₀ * M 1 0 + g₁ * M 1 1) :
    let J := M 0 0 * M 1 1 - M 0 1 * M 1 0
    min (v (Dφg 0)) (v (Dφg 1)) ≤ v J + min (v g₀) (v g₁) := by
  intro J
  have h0 : J * g₀ = M 1 1 * Dφg 0 - M 0 1 * Dφg 1 := by simp only [J, hchain0, hchain1]; ring
  have h1 : J * g₁ = M 0 0 * Dφg 1 - M 1 0 * Dφg 0 := by simp only [J, hchain0, hchain1]; ring
  have hvJg0 : min (v (Dφg 0)) (v (Dφg 1)) ≤ v (J * g₀) := by
    rw [h0]; refine le_trans (le_min ?_ ?_) (hv_sub _ _)
    · simpa [hv_mul] using le_trans (min_le_left _ _) (le_add_of_nonneg_left (hv_nonneg (M 1 1)))
    · simpa [hv_mul] using le_trans (min_le_right _ _) (le_add_of_nonneg_left (hv_nonneg (M 0 1)))
  have hvJg1 : min (v (Dφg 0)) (v (Dφg 1)) ≤ v (J * g₁) := by
    rw [h1]; refine le_trans (le_min ?_ ?_) (hv_sub _ _)
    · simpa [hv_mul] using le_trans (min_le_right _ _) (le_add_of_nonneg_left (hv_nonneg (M 0 0)))
    · simpa [hv_mul] using le_trans (min_le_left _ _) (le_add_of_nonneg_left (hv_nonneg (M 1 0)))
  rw [hv_mul] at hvJg0 hvJg1
  rcases le_total (v g₀) (v g₁) with h | h <;> [rwa [min_eq_left h]; rwa [min_eq_right h]]

/-- Characteristic-zero derivative nonvanishing (`main.tex`, line 1145). -/
theorem exists_deriv_ne_zero_of_homog_ne_zero {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (c : Fin (m + 1) → K) (hc : ∃ i : Fin (m + 1), c i ≠ 0) :
    ∃ i : Fin (m + 1), ((i.1.factorial : K) * ((m - i.1).factorial : K)) * c i ≠ 0 := by
  obtain ⟨i, hi⟩ := hc
  exact ⟨i, mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.1))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i.1)))) hi⟩

/-- Iterated valuation-order bound in **Lemma `lem:jac`** (`main.tex`, lines 1132–1147). -/
theorem lem_jac_iterated_valuation {B : Type*} [CommRing B] (v : B → WithTop ℤ) (g : ℕ → B)
    {t m : ℕ} (ht : 1 ≤ t)
    (hstep : ∀ k < m, v (g k) - 1 ≤ v (g (k + 1)) + (t : WithTop ℤ))
    (hbase : v (g m) ≤ (0 : WithTop ℤ)) :
    v (g 0) ≤ ((m * (1 + t) : ℕ) : WithTop ℤ) ∧
      ((m * (1 + t) : ℕ) : WithTop ℤ) ≤ ((2 * m * t : ℕ) : WithTop ℤ) := by
  have hdown : ∀ k : ℕ, k ≤ m → v (g (m - k)) ≤ ((k * (1 + t) : ℕ) : WithTop ℤ) := fun k hk => by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have ih' := ih (by omega)
      have h1 := hstep (m - (k + 1)) (by omega); rw [show m - (k + 1) + 1 = m - k by omega] at h1
      have h2 : v (g (m - (k + 1))) ≤ v (g (m - k)) + ((1 + t : ℕ) : WithTop ℤ) := by
        cases hv : v (g (m - (k + 1))) with
        | top =>
          rw [hv] at h1
          have : v (g (m - k)) = ⊤ := by
            cases hv2 : v (g (m - k)) with
            | top => rfl
            | coe b => rw [hv2] at h1; exact absurd h1 (not_le_of_gt (WithTop.coe_lt_top _))
          rw [this]; exact le_top
        | coe a =>
          cases hv2 : v (g (m - k)) with
          | top => exact le_top
          | coe b =>
            rw [hv, hv2] at h1
            have hle : a - 1 + 1 ≤ b + (t : ℤ) + 1 :=
              WithTop.coe_le_coe.mp (by simpa using add_le_add h1 (le_refl (1 : WithTop ℤ)))
            exact WithTop.coe_le_coe.mpr (by push_cast; omega)
      calc v (g (m - (k + 1))) ≤ v (g (m - k)) + ((1 + t : ℕ) : WithTop ℤ) := h2
        _ ≤ ((k * (1 + t) : ℕ) : WithTop ℤ) + (((1 + t : ℕ) : WithTop ℤ)) := add_le_add ih' le_rfl
        _ = (((k + 1) * (1 + t) : ℕ) : WithTop ℤ) := by rw [← Nat.cast_add, ← Nat.succ_mul]
  have hnat : ((m * (1 + t) : ℕ) : ℤ) ≤ ((2 * m * t : ℕ) : ℤ) :=
    mod_cast (show m * (1 + t) ≤ 2 * m * t by
      calc m * (1 + t) ≤ m * (2 * t) := Nat.mul_le_mul_left m (by omega)
        _ = 2 * m * t := by ring)
  exact ⟨by simpa using hdown m le_rfl, WithTop.coe_le_coe.mpr hnat⟩

/-- **Lemma `lem:jac` arithmetic corollary (`main.tex`, lines 1135–1138)**. -/
theorem lem_jac_arithmetic {t b m : ℕ} (ht : 1 ≤ t) (hb : b ≤ m * (1 + t)) :
    1 ≤ t ∧ b ≤ m * (1 + t) ∧ m * (1 + t) ≤ 2 * m * t :=
  ⟨ht, hb, by calc m * (1 + t) ≤ m * (2 * t) := Nat.mul_le_mul_left m (by omega)
    _ = 2 * m * t := by ring⟩

/-- The `2 × 2` Jacobian matrix of `p : Y ⟶ X` at `y` with respect to cotangent bases `bX, bY`. -/
def cotangentMatrix {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (p : Y ⟶ X) (w : p ≫ π = ρ) (y : Y)
    (bX : Module.Basis (Fin 2) (X.Os (p y)) (cotangent π (p y)))
    (bY : Module.Basis (Fin 2) (Y.Os y) (cotangent ρ y)) : Matrix (Fin 2) (Fin 2) (Y.Os y) :=
  fun i j => bY.repr ((cotangent.mapOver w).stalkOs y (bX j)) i

/-- Basis-change invariance of the Jacobian determinant ideal. -/
theorem cotangentMatrix_det_associated {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (p : Y ⟶ X) (w : p ≫ π = ρ) (y : Y)
    (bX bX' : Module.Basis (Fin 2) (X.Os (p y)) (cotangent π (p y)))
    (bY bY' : Module.Basis (Fin 2) (Y.Os y) (cotangent ρ y)) :
    Associated (Matrix.det (cotangentMatrix π ρ p w y bX bY))
               (Matrix.det (cotangentMatrix π ρ p w y bX' bY')) := by
  let P : Matrix (Fin 2) (Fin 2) (X.Os (p y)) := bX.toMatrix bX'
  let Q : Matrix (Fin 2) (Fin 2) (Y.Os y) := bY'.toMatrix bY
  have hP : IsUnit (Matrix.det P) := IsUnit.of_mul_eq_one (bX'.toMatrix bX).det (by
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip bX bX', Matrix.det_one])
  have hQ : IsUnit (Matrix.det Q) := IsUnit.of_mul_eq_one (bY.toMatrix bY').det (by
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip bY' bY, Matrix.det_one])
  have hPmap : IsUnit (Matrix.det (P.map (p.mapOs y))) := by
    have hPdet : Matrix.det (P.map (p.mapOs y)) = (p.mapOs y) (Matrix.det P) :=
      ((p.mapOs y).map_det P).symm
    rw [hPdet]; exact hP.map (p.mapOs y)
  have hmat : cotangentMatrix π ρ p w y bX' bY' =
      Q * cotangentMatrix π ρ p w y bX bY * P.map (p.mapOs y) := by
    ext i j
    simp only [cotangentMatrix, Matrix.mul_apply, Matrix.map_apply, P, Q, Module.Basis.toMatrix_apply]
    have hsum_y : ∀ v : cotangent ρ y, bY'.repr v i =
        bY.repr v 0 * bY'.repr (bY 0) i + bY.repr v 1 * bY'.repr (bY 1) i := fun v => by
      conv_lhs => rw [← bY.sum_repr v, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [Fin.sum_univ_two, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsum_x : ∀ (v : cotangent π (p y)) (k : Fin 2), bY.repr ((cotangent.mapOver w).stalkOs y v) k =
        bY.repr ((cotangent.mapOver w).stalkOs y (bX 0)) k * (p.mapOs y) (bX.repr v 0) +
        bY.repr ((cotangent.mapOver w).stalkOs y (bX 1)) k * (p.mapOs y) (bX.repr v 1) := fun v k => by
      conv_lhs => rw [← bX.sum_repr v, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [Fin.sum_univ_two, (cotangent.mapOver w).stalkOs y |>.map_smulₛₗ,
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum_y]; simp only [Fin.sum_univ_two]; rw [hsum_x (bX' j) 0, hsum_x (bX' j) 1]; ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det Q), mul_assoc]
  exact (associated_mul_unit_left _ _ (hQ.mul hPmap)).symm

end LocalJacobianEstimate

/-! ## Part 4: §7.2 — Sum of Jacobian divisors, surface bigness (`prop:big`), and `cor:line` -/

section JacobianSumAndBigness

/-- **Nefness of an irreducible curve with positive self-intersection (`main.tex`, lines 1203–1204)**. -/
theorem irreducible_posSelfIntersection_nef {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {R : X} (hR : Order.height R = 1)
    (hR2 : 0 < intersection π dim (primeLine R) (primeLine R)) :
    ∀ C : X, Order.height C = 1 → 0 ≤ intersection π dim (primeLine R) (primeLine C) := by
  intro C hC
  by_cases hRC : R = C
  · subst hRC; exact hR2.le
  · rw [intersection_comm π dim (primeLine R) (primeLine C), intersection_prime π dim hC (primeLine R)]
    have ht : (primeLine R).Reg (primeEquation R) := (prime_curve_cut π dim R hR).reg
    have hunit : IsUnit ((incl C).rawMap (primeEquation R) (genericPoint (locus C))) := by
      apply ((incl C).isUnit_rawMap _ _).mpr
      rw [locus_generic, prime_equation_unit (rank_two π dim) hR]
      exact fun hmem => hRC (prime_eq_of_mem hR hC hmem).symm
    have hn : (incl C).rawMap (primeEquation R) ≠ 0 := fun e => hunit.ne_zero (congrFun e _)
    have := IsProjective.of_isClosedImmersion (incl C)
    have := IsProjective.comp (incl C) π
    rw [weight, degree_eq_zeros (incl C ≫ π) (locus_dim C hC) (ht.pull (incl C)) hn]
    exact Nat.cast_nonneg _

/-- **Existence of a big positive twist `K_X^r ⊗ R^m` (`main.tex`, lines 1204–1208)**. -/
theorem exists_big_twist_canonical {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsVeryAmple π) {R : X} (hR : Order.height R = 1)
    (hR2 : 0 < intersection π dim (primeLine R) (primeLine R)) {r : ℕ} (_hr : 0 < r) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → Big (canonical π ^ r * primeLine R ^ m) := by
  have hHR_pos : 0 < intersection π dim H (primeLine R) := by
    rw [intersection_comm π dim H (primeLine R), intersection_prime π dim hR H]
    exact weight_pos R π hR (ample_of_very hH)
  let a := intersection π dim (canonical π) (canonical π)
  let b := intersection π dim (canonical π) (primeLine R)
  let c := intersection π dim (canonical π) H
  have hquad : ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m →
      0 < (r : ℤ) ^ 2 * a + 2 * (r : ℤ) * (m : ℤ) * b +
        (m : ℤ) ^ 2 * intersection π dim (primeLine R) (primeLine R) := by
    have hR2_real : (0 : ℝ) < (intersection π dim (primeLine R) (primeLine R) : ℝ) := mod_cast hR2
    have hinv : Filter.Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv2 : Filter.Tendsto (fun m : ℕ => ((m : ℝ))⁻¹ * ((m : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      simpa using hinv.mul hinv
    have hlead : Filter.Tendsto (fun m : ℕ =>
        ((r : ℝ) ^ 2 * a + 2 * (r : ℝ) * b * m +
          (m : ℝ) ^ 2 * (intersection π dim (primeLine R) (primeLine R) : ℝ)) / (m : ℝ) ^ 2)
        Filter.atTop (nhds (intersection π dim (primeLine R) (primeLine R) : ℝ)) := by
      have heq : ∀ᶠ m : ℕ in Filter.atTop,
          ((r : ℝ) ^ 2 * a + 2 * (r : ℝ) * b * m +
            (m : ℝ) ^ 2 * (intersection π dim (primeLine R) (primeLine R) : ℝ)) / (m : ℝ) ^ 2 =
          ((r : ℝ) ^ 2 * a) * (((m : ℝ))⁻¹ * ((m : ℝ))⁻¹) + (2 * (r : ℝ) * b) * ((m : ℝ))⁻¹ +
            (intersection π dim (primeLine R) (primeLine R) : ℝ) :=
        Filter.eventually_of_mem (Filter.eventually_ge_atTop 1) fun m hm => by
          have hm1 : 1 ≤ m := hm; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [div_eq_iff (pow_ne_zero 2 hm0), add_mul, add_mul]
          have h1 : (r : ℝ) ^ 2 * (a : ℝ) * (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ 2 = (r : ℝ) ^ 2 * (a : ℝ) := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hm0, one_pow, mul_one]
          have h2 : (r : ℝ) * (b : ℝ) * (m : ℝ) ^ 2 * (m : ℝ)⁻¹ * 2 =
              2 * (r : ℝ) * (b : ℝ) * (m : ℝ) := by
            calc _ = 2 * (r : ℝ) * (b : ℝ) * ((m : ℝ) * ((m : ℝ) * (m : ℝ)⁻¹)) := by ring
              _ = 2 * (r : ℝ) * (b : ℝ) * (m : ℝ) := by rw [mul_inv_cancel₀ hm0, mul_one]
          linarith
      rw [Filter.tendsto_congr' heq]
      simpa only [mul_zero, add_zero, zero_add] using
        ((hinv2.const_mul ((r : ℝ) ^ 2 * a)).add (hinv.const_mul (2 * (r : ℝ) * b))).add
          (tendsto_const_nhds (x := (intersection π dim (primeLine R) (primeLine R) : ℝ)))
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      ((hlead.eventually (Ioi_mem_nhds hR2_real)).and (Filter.eventually_ge_atTop 1))
    refine ⟨M₁, fun m hm => ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := mod_cast (hM₁ m hm).2; positivity
    have hnum := (div_pos_iff_of_pos_right hm1).mp (hM₁ m hm).1
    have hcast : (0 : ℝ) < (((r : ℤ) ^ 2 * a + 2 * (r : ℤ) * (m : ℤ) * b +
        (m : ℤ) ^ 2 * intersection π dim (primeLine R) (primeLine R) : ℤ) : ℝ) := by
      push_cast; convert hnum using 1; ring
    exact Int.cast_pos.mp hcast
  have hlin : ∃ M₂ : ℕ, ∀ m : ℕ, M₂ ≤ m →
      0 < (r : ℤ) * c + (m : ℤ) * intersection π dim H (primeLine R) := by
    refine ⟨r * c.natAbs + 1, fun m hm => ?_⟩
    have hc_le : -(c.natAbs : ℤ) ≤ c := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le c
    have hr_le : -((r : ℤ) * (c.natAbs : ℤ)) ≤ (r : ℤ) * c := by
      simpa [mul_neg] using mul_le_mul_of_nonneg_left hc_le (Int.natCast_nonneg r)
    have hmul := mul_le_mul (by exact_mod_cast hm : (r : ℤ) * (c.natAbs : ℤ) + 1 ≤ (m : ℤ))
      (by linarith : (1 : ℤ) ≤ intersection π dim H (primeLine R)) (by norm_num) (by positivity)
    linarith
  obtain ⟨M₁, hM₁⟩ := hquad; obtain ⟨M₂, hM₂⟩ := hlin
  refine ⟨max M₁ M₂, fun m hm => ?_⟩
  have hpow_int : ∀ (A B : X.Line) (k : ℕ),
      intersection π dim (A ^ k) B = (k : ℤ) * intersection π dim A B := fun A B k => by
    induction k with
    | zero =>
      have h0 : intersection π dim B (1 : X.Line) = 0 := by
        have h := intersection_mul π dim B (1 : X.Line) 1; rw [mul_one] at h; linarith
      rw [pow_zero, Nat.cast_zero, zero_mul, intersection_comm π dim (1 : X.Line) B, h0]
    | succ k ih =>
      rw [pow_succ, intersection_comm π dim (A ^ k * A) B, intersection_mul,
        ← intersection_comm π dim (A ^ k) B, ← intersection_comm π dim A B, ih, Nat.cast_succ]; ring
  have hLL : 0 < intersection π dim (canonical π ^ r * primeLine R ^ m)
      (canonical π ^ r * primeLine R ^ m) := by
    have hmul_pair : ∀ A B : X.Line, intersection π dim (A * B) (A * B) =
        intersection π dim A A + 2 * intersection π dim A B + intersection π dim B B := fun A B => by
      rw [intersection_mul π dim (A * B) A B, intersection_comm π dim (A * B) A,
        intersection_comm π dim (A * B) B, intersection_mul π dim A A B,
        intersection_mul π dim B A B, intersection_comm π dim B A]; ring
    rw [hmul_pair, hpow_int]
    have hAA : intersection π dim (canonical π) (canonical π ^ r) =
        (r : ℤ) * intersection π dim (canonical π) (canonical π) := by
      rw [← zpow_natCast (canonical π) r, intersection_zpow]
    have hAB : intersection π dim (canonical π ^ r) (primeLine R ^ m) =
        (m : ℤ) * ((r : ℤ) * b) := by
      rw [← zpow_natCast (primeLine R) m, intersection_zpow, hpow_int]
    have hBB : intersection π dim (primeLine R ^ m) (primeLine R ^ m) =
        (m : ℤ) * ((m : ℤ) * intersection π dim (primeLine R) (primeLine R)) := by
      rw [← zpow_natCast (primeLine R) m, intersection_zpow,
        intersection_comm π dim _ (primeLine R), intersection_zpow]
    rw [hAA, hAB, hBB]
    have hEq : (r : ℤ) * ((r : ℤ) * a) + 2 * ((m : ℤ) * ((r : ℤ) * b)) +
        (m : ℤ) * ((m : ℤ) * intersection π dim (primeLine R) (primeLine R)) =
        (r : ℤ) ^ 2 * a + 2 * (r : ℤ) * (m : ℤ) * b +
          (m : ℤ) ^ 2 * intersection π dim (primeLine R) (primeLine R) := by ring
    rw [hEq]; exact hM₁ m (le_trans (le_max_left _ _) hm)
  have hHL : 0 < intersection π dim H (canonical π ^ r * primeLine R ^ m) := by
    rw [intersection_mul π dim H (canonical π ^ r) (primeLine R ^ m),
      intersection_comm π dim H (canonical π ^ r), hpow_int,
      intersection_comm π dim H (primeLine R ^ m), hpow_int,
      intersection_comm π dim (primeLine R) H]
    exact hM₂ m (le_trans (le_max_right _ _) hm)
  exact big_of_pos_intersection π dim hH hLL hHL

/-- **Pulling back bigness along a generically finite dominant morphism and multiplying by an
effective discrepancy (`eq:big`, `main.tex`, lines 1196–1212)**. -/
theorem big_canonical_of_big_pullback_mul_qEff
    {K : Type} [Field K]
    {X V : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral V]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : V ⟶ Sp K) [IsProjective ρ]
    (u : V ⟶ X) [IsDominant u]
    (halg : letI := u.mapFn.toAlgebra; Algebra.IsAlgebraic X.Fn V.Fn)
    {L : X.Line} (hL : Big L) {r : ℕ} (hr : 0 < r)
    {E : V.Line} (hE : QEff E)
    (hK : (canonical ρ ^ r).Isomorphic (u.lineMap L * E)) : Big (canonical ρ) := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace ρ
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated π
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated ρ
  exact (big_pow_iff hr).mp ((hL.pull_algebraic u halg).mul_qEff hE |>.of_isomorphic hK.symm)

/-- **Proposition `prop:big` for surfaces (`main.tex`, lines 1149–1212)**. -/
theorem prop_big_surface {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsVeryAmple π) {R : X} (hR : Order.height R = 1)
    (hR2 : 0 < intersection π dim (primeLine R) (primeLine R)) {r : ℕ} (hr : 0 < r) :
    ∃ M₀ : ℕ, ∀ {V : Scheme.{0}} [AlgebraicGeometry.IsIntegral V]
      (ρ : V ⟶ Sp K) [IsProjective ρ] [Smooth ρ]
      (u₁ : V ⟶ X) [IsDominant u₁]
      (_halg : letI := u₁.mapFn.toAlgebra; Algebra.IsAlgebraic X.Fn V.Fn)
      {m : ℕ} (_hm : M₀ ≤ m) {E_k : V.Line} (_hE : QEff E_k)
      (_hK : (canonical ρ ^ r).Isomorphic (u₁.lineMap (canonical π ^ r * primeLine R ^ m) * E_k)),
      Big (canonical ρ) := by
  obtain ⟨M₀, hM₀⟩ := exists_big_twist_canonical π dim hH hR hR2 hr
  exact ⟨M₀, fun {V} _ ρ _ _ u₁ _ halg {m} hm {E_k} hE hK =>
    big_canonical_of_big_pullback_mul_qEff π ρ u₁ halg (hM₀ m hm) hr hE hK⟩

/-- **Little-`o` growth of `λ_k = d^k / (r A_k)` (`main.tex`, lines 1152, 1198, 1206)**. -/
theorem lambda_k_tendsto_atTop {d r : ℕ} (hd : 1 < d) (hr : 0 < r)
    {M : ℕ → ℕ} (hMo : Filter.Tendsto (fun k => (M k : ℝ) / (d : ℝ) ^ k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ => ((d : ℝ) ^ k) / ((r : ℝ) * (2 * (M k : ℝ) + 1)))
      Filter.atTop Filter.atTop := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hinv : Filter.Tendsto (fun k : ℕ => ((d : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hd))
  have hdenom : Filter.Tendsto (fun k : ℕ => (r : ℝ) * (2 * ((M k : ℝ) / (d : ℝ) ^ k) +
      ((d : ℝ) ^ k)⁻¹)) Filter.atTop (nhds 0) := by
    simpa using ((hMo.const_mul 2).add hinv).const_mul (r : ℝ)
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hdenom (Filter.Eventually.of_forall fun k => mul_pos hr_pos (by positivity)))).congr fun k => ?_
  simp only [Function.comp_apply]
  have hdk : (d : ℝ) ^ k ≠ 0 := pow_ne_zero k hd_pos.ne'
  have h2M : 2 * (M k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hdk, hr_pos.ne', h2M]

/-- **Real-valued `eq:big` algebraic identity (`main.tex`, lines 1196–1201)**. -/
theorem eq_big_clear_denom {r Ak dk : ℕ} (_hAk : 0 < Ak) (_hr : 0 < r)
    (KV u1KX u1R sumRu T : ℝ)
    (hsum : sumRu = (r : ℝ) * (KV - u1KX)) (hTeq : T = (dk : ℝ) * u1R)
    (hbound : T ≤ (Ak : ℝ) * sumRu) :
    (r : ℝ) * (Ak : ℝ) * KV = u1KX * ((r : ℝ) * (Ak : ℝ)) + (dk : ℝ) * u1R +
      ((Ak : ℝ) * sumRu - T) ∧ 0 ≤ (Ak : ℝ) * sumRu - T := by
  refine ⟨?_, sub_nonneg.mpr hbound⟩
  have h1 : (Ak : ℝ) * sumRu = (r : ℝ) * (Ak : ℝ) * KV - (r : ℝ) * (Ak : ℝ) * u1KX := by
    rw [hsum]; ring
  rw [h1, hTeq]; ring

/-- **Proposition `prop:big` & Corollary `cor:line` on `ℙ¹` (`main.tex`, lines 1154, 1214–1225)**. -/
theorem prop_big_p1_genus_ge_two {d k gV : ℕ} (hd : 2 ≤ d) (hk : 3 ≤ k)
    (hdeg : (d : ℤ) ^ k / 2 - 2 ≤ 2 * (gV : ℤ) - 2) : 2 ≤ gV := by
  have hpow : 8 ≤ d ^ k :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      _ ≤ d ^ k := Nat.pow_le_pow_left hd k
  have hpow_z : (8 : ℤ) ≤ (d : ℤ) ^ k := by exact_mod_cast hpow
  omega

theorem cor_line {d : ℕ} (hd : 2 ≤ d) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ gV : ℕ, ((d : ℤ) ^ k / 2 - 2 ≤ 2 * (gV : ℤ) - 2) → 2 ≤ gV :=
  ⟨3, fun _ hk _ hdeg => prop_big_p1_genus_ge_two hd hk hdeg⟩

end JacobianSumAndBigness

end DML.OrderedPreimages
