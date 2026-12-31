import Mathlib.FieldTheory.PrimitiveElement
import QuasiProjectiveSurfaceDML
import BiratMorphismDML
import RationalSurfaceDML
import SmoothProjectiveSurfaceDML
import RuledSurfaceReduction
import NegativeSectionDML
import PlaneUniformityDML
import PCFSurfaceDML

/-!
# Full Paper Unification (`FullPaperDML`): Dynamical Mordell–Lang for Surfaces

Unifies **Theorems 1.1–1.6** and **Corollary `cor:pcfall`** into a single verified top-level
module under `namespace DML.FullPaper`, and discharges the `main.tex` (lines 4310–4326) bridge
from **Theorem 1.3** (`RationalSurfaceDML`) to **Theorem 1.1** (`QuasiProjectiveSurfaceDML`).
-/

@[expose] public noncomputable section

namespace DML.FullPaper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function TopologicalSpace Topology
open IsLocalRing
open scoped Classical nonZeroDivisors TensorProduct
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open DML DML.OpenSurface DML.Ramification DML.HeightGrowth
open DML.Rapid DML.Skew DML.Surface DML.ProjectivePlane DML.PCF DML.Graph
open DML.RationalSurface DML.QuasiProjectiveSurface DML.Ruled DML.NegativeSection

/-! ## Part 1: Discharging `HigherDegreeNormalSurfaceDML` from Theorem 1.3 (`main.tex` 4316–4326) -/

section Theorem13ToTheorem11

private theorem isDominant_of_isOpenImmersion {U X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [Nonempty U] (f : U ⟶ X) [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense (range_nonempty f)⟩

private theorem mapFn_congr {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] {f g : X ⟶ Y} [IsDominant f] [IsDominant g]
    (h : f = g) (a : Y.Fn) : f.mapFn a = g.mapFn a := by subst h; rfl

private theorem krullDim_nonneg_of_nonempty' {α : Type*} [Preorder α] [Nonempty α] :
    (0 : WithBot ℕ∞) ≤ Order.krullDim α := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact le_iSup (fun s : LTSeries α => (s.length : WithBot ℕ∞))
    (RelSeries.singleton _ x)

private theorem isDVR_of_isIntegrallyClosed_ringKrullDim_eq_one {R : Type*} [CommRing R]
    [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (hdim : ringKrullDim R = 1) : IsDiscreteValuationRing R := by
  have hnot_field : ¬ IsField R := by
    intro hf
    have hbot : IsLocalRing.maximalIdeal R = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      obtain ⟨b, hb⟩ := hf.mul_inv_cancel hne
      exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨b, hb⟩) hx
    have hsub : Subsingleton (PrimeSpectrum R) := by
      refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
      have hp : p.asIdeal ≤ IsLocalRing.maximalIdeal R := fun x hx =>
        (IsLocalRing.mem_maximalIdeal _).mpr fun hux =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hux)
      have hq : q.asIdeal ≤ IsLocalRing.maximalIdeal R := fun x hx =>
        (IsLocalRing.mem_maximalIdeal _).mpr fun hux =>
          q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hux)
      rw [hbot] at hp hq
      exact (le_bot_iff.mp hp).trans (le_bot_iff.mp hq).symm
    have h0 : ringKrullDim R = 0 := by
      change Order.krullDim (PrimeSpectrum R) = 0
      refine le_antisymm (iSup_le fun s => ?_) (krullDim_nonneg_of_nonempty' (α := PrimeSpectrum R))
      cases hs : s with
      | mk len f step =>
        cases len with
        | zero => simp
        | succ n => exact absurd (Subsingleton.elim (f 0) (f 1)) (step 0).ne
    rw [h0] at hdim
    exact absurd hdim (by decide)
  have hmax_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    intro hbot
    apply hnot_field
    exact
      { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx => by
          by_contra hni
          have hnu : ¬ IsUnit x := fun hu => hni (let ⟨u, hu⟩ := hu; ⟨(u⁻¹ : Rˣ).val, by rw [← hu]; exact u.mul_inv⟩)
          have hmem : x ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnu
          rw [hbot, Ideal.mem_bot] at hmem
          exact hx hmem }
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax_ne_bot
  let f : FractionRing R := (algebraMap R (FractionRing R) a)⁻¹
  have hf_not_int : ¬ IsLocalization.IsInteger R f := by
    rintro ⟨b, hb⟩
    have ha_fn_ne : algebraMap R (FractionRing R) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr ha_ne
    have hmul : algebraMap R (FractionRing R) (a * b) = algebraMap R (FractionRing R) 1 := by
      rw [map_mul, map_one]
      calc algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) b
          = algebraMap R (FractionRing R) a * f := congrArg (algebraMap R (FractionRing R) a * ·) hb
        _ = 1 := mul_inv_cancel₀ ha_fn_ne
    have hab : a * b = 1 := IsFractionRing.injective R (FractionRing R) hmul
    exact (IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨b, hab⟩)) ha_mem
  obtain ⟨Q, hQ_prime, _, hQ_dvr⟩ :=
    OAI.NumberTheory.Transcendence.exists_dvr_pole (R := R) (K := FractionRing R) f hf_not_int
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot; subst hbot
    have hloc_dvr0 : IsDiscreteValuationRing (Localization.AtPrime (⊥ : Ideal R)) :=
      hQ_dvr (Localization.AtPrime (⊥ : Ideal R))
    have hmem_eq : (nonZeroDivisors R) = (⊥ : Ideal R).primeCompl := by
      ext x; simp only [mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_primeCompl_iff, Ideal.mem_bot]
    have : IsLocalization (nonZeroDivisors R) (Localization.AtPrime (⊥ : Ideal R)) :=
      { map_units := fun s => by
          have hs : (s : R) ∈ (⊥ : Ideal R).primeCompl := hmem_eq ▸ s.2
          exact IsLocalization.map_units (Localization.AtPrime (⊥ : Ideal R)) ⟨s.1, hs⟩
        surj := fun z => by
          obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj (⊥ : Ideal R).primeCompl z
          exact ⟨⟨a, ⟨b, hmem_eq.symm ▸ hb⟩⟩, h⟩
        exists_of_eq := fun {a b} h => by
          obtain ⟨⟨c, hc⟩, hcc⟩ := IsLocalization.exists_of_eq (M := (⊥ : Ideal R).primeCompl) h
          exact ⟨⟨c, hmem_eq ▸ hc⟩, hcc⟩ }
    let e0 : FractionRing R ≃+* Localization.AtPrime (⊥ : Ideal R) :=
      (IsLocalization.algEquiv (nonZeroDivisors R)
        (FractionRing R) (Localization.AtPrime (⊥ : Ideal R))).toRingEquiv
    have hfield_loc : IsField (Localization.AtPrime (⊥ : Ideal R)) :=
      e0.symm.toMulEquiv.isField (Field.toIsField (FractionRing R))
    exact IsDiscreteValuationRing.not_isField _ hfield_loc
  have hQ_le_max : Q ≤ IsLocalRing.maximalIdeal R := fun x hx => by
    rw [IsLocalRing.mem_maximalIdeal]
    exact fun hux => hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q hx hux)
  have hQ_eq_max : Q = IsLocalRing.maximalIdeal R := by
    by_contra hne
    have hlt : Q < IsLocalRing.maximalIdeal R := lt_of_le_of_ne hQ_le_max hne
    have hbot_lt_Q : (⊥ : Ideal R) < Q := lt_of_le_of_ne bot_le fun h => hQ_ne_bot h.symm
    let p0 : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    let p1 : PrimeSpectrum R := ⟨Q, hQ_prime⟩
    let p2 : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R,
      (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
    have h01 : p0 < p1 := hbot_lt_Q
    have h12 : p1 < p2 := hlt
    have hle2 : (2 : WithBot ℕ∞) ≤ ringKrullDim R := by
      let hser : LTSeries (PrimeSpectrum R) :=
        { length := 2, toFun := ![p0, p1, p2], step := fun i => by fin_cases i <;> assumption }
      have h1 : (hser.length : WithBot ℕ∞) ≤ ringKrullDim R :=
        le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : WithBot ℕ∞)) hser
      have hlen : hser.length = 2 := rfl
      rw [hlen] at h1; exact h1
    rw [hdim] at hle2
    exact absurd hle2 (by decide)
  have hloc_dvr : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    hQ_dvr (Localization.AtPrime Q)
  have hall_unit : ∀ x ∈ Q.primeCompl, IsUnit x := fun x hx =>
    IsLocalRing.notMem_maximalIdeal.mp (by rwa [← hQ_eq_max])
  let e : R ≃+* Localization.AtPrime Q :=
    RingEquiv.ofBijective (algebraMap R (Localization.AtPrime Q))
      ⟨IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors,
       fun z => by
         obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
         obtain ⟨u, hu⟩ := hall_unit b hb
         let uinv : R := (u⁻¹ : Rˣ).val
         refine ⟨a * uinv, ?_⟩
         change algebraMap R (Localization.AtPrime Q) (a * uinv) =
           IsLocalization.mk' (Localization.AtPrime Q) a ⟨b, hb⟩
         have hinv : algebraMap R (Localization.AtPrime Q) uinv *
             algebraMap R (Localization.AtPrime Q) b = 1 := by
           rw [← map_mul, show uinv * b = 1 by rw [← hu]; exact u.inv_mul, map_one]
         have hmk : IsLocalization.mk' (Localization.AtPrime Q) a ⟨b, hb⟩ =
             algebraMap R (Localization.AtPrime Q) a *
               IsLocalization.mk' (Localization.AtPrime Q) 1 ⟨b, hb⟩ := by
           rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
         have hmk_inv : IsLocalization.mk' (Localization.AtPrime Q) (1 : R) ⟨b, hb⟩ *
             algebraMap R (Localization.AtPrime Q) b = 1 := by
           rw [IsLocalization.mk'_spec, map_one]
         calc algebraMap R (Localization.AtPrime Q) (a * uinv)
             = algebraMap R (Localization.AtPrime Q) a *
                 (algebraMap R (Localization.AtPrime Q) uinv *
                   (IsLocalization.mk' (Localization.AtPrime Q) 1 ⟨b, hb⟩ *
                     algebraMap R (Localization.AtPrime Q) b)) := by
               rw [hmk_inv, mul_one, map_mul]
           _ = algebraMap R (Localization.AtPrime Q) a *
                 (algebraMap R (Localization.AtPrime Q) uinv *
                   algebraMap R (Localization.AtPrime Q) b) *
                 IsLocalization.mk' (Localization.AtPrime Q) 1 ⟨b, hb⟩ := by ring
           _ = IsLocalization.mk' (Localization.AtPrime Q) a ⟨b, hb⟩ := by
               rw [hinv, mul_one, ← hmk]⟩
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

/-- The stalk of `Sp K` at any point is a field of characteristic zero, hence perfect. -/
@[instance_reducible]
private def stalk_base_field {K : Type} [Field K] [CharZero K]
    {Xbar : Scheme.{0}} (ρXbar : Xbar ⟶ Sp K) (y : Xbar) :
    Field ↑((Sp K).presheaf.stalk (ρXbar y)) := by
  let K₀ : Type := Γ(Sp K, ⊤)
  let eK : K₀ ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let : Field K₀ := (eK.toMulEquiv.isField (Field.toIsField K)).toField
  let K' : Type := ↑((Sp K).presheaf.stalk (ρXbar y))
  let : Algebra K₀ K' := (Sp K).presheaf.algebra_section_stalk ⟨ρXbar y, Set.mem_univ _⟩
  let p0 : Ideal K₀ := ((isAffineOpen_top (Sp K)).primeIdealOf ⟨ρXbar y, Set.mem_univ _⟩).asIdeal
  have hK'_loc0 : IsLocalization.AtPrime K' p0 :=
    (isAffineOpen_top (Sp K)).isLocalization_stalk ⟨ρXbar y, Set.mem_univ _⟩
  have hK₀_bot : p0 = ⊥ :=
    (Ideal.eq_bot_or_top p0).resolve_right
      ((isAffineOpen_top (Sp K)).primeIdealOf ⟨ρXbar y, Set.mem_univ _⟩).isPrime.ne_top
  have hmem_eq : (nonZeroDivisors K₀) = p0.primeCompl := by
    ext x
    simp only [mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_primeCompl_iff, hK₀_bot, Ideal.mem_bot]
  have : IsLocalization (nonZeroDivisors K₀) K' :=
    { map_units := fun s => by
        have hs : (s : K₀) ∈ p0.primeCompl := hmem_eq ▸ s.2
        exact IsLocalization.map_units K' ⟨s.1, hs⟩
      surj := fun z => by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj p0.primeCompl z
        exact ⟨⟨a, ⟨b, hmem_eq.symm ▸ hb⟩⟩, h⟩
      exists_of_eq := fun {a b} h => by
        obtain ⟨⟨c, hc⟩, hcc⟩ := IsLocalization.exists_of_eq (M := p0.primeCompl) h
        exact ⟨⟨c, hmem_eq ▸ hc⟩, hcc⟩ }
  let e : FractionRing K₀ ≃+* K' :=
    (IsLocalization.algEquiv (nonZeroDivisors K₀) (FractionRing K₀) K').toRingEquiv
  exact (e.symm.toMulEquiv.isField (Field.toIsField (FractionRing K₀))).toField

private theorem stalk_base_perfectField {K : Type} [Field K] [CharZero K]
    {Xbar : Scheme.{0}} (ρXbar : Xbar ⟶ Sp K) (y : Xbar) :
    @PerfectField _ (stalk_base_field ρXbar y) := by
  let K₀ : Type := Γ(Sp K, ⊤)
  let eK : K₀ ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let : Field K₀ := (eK.toMulEquiv.isField (Field.toIsField K)).toField
  have : CharZero K₀ := eK.toRingHom.charZero
  let K' : Type := ↑((Sp K).presheaf.stalk (ρXbar y))
  let : Algebra K₀ K' := (Sp K).presheaf.algebra_section_stalk ⟨ρXbar y, Set.mem_univ _⟩
  let p0 : Ideal K₀ := ((isAffineOpen_top (Sp K)).primeIdealOf ⟨ρXbar y, Set.mem_univ _⟩).asIdeal
  have hK'_loc0 : IsLocalization.AtPrime K' p0 :=
    (isAffineOpen_top (Sp K)).isLocalization_stalk ⟨ρXbar y, Set.mem_univ _⟩
  have hK₀_bot : p0 = ⊥ :=
    (Ideal.eq_bot_or_top p0).resolve_right
      ((isAffineOpen_top (Sp K)).primeIdealOf ⟨ρXbar y, Set.mem_univ _⟩).isPrime.ne_top
  have hmem_eq : (nonZeroDivisors K₀) = p0.primeCompl := by
    ext x
    simp only [mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_primeCompl_iff, hK₀_bot, Ideal.mem_bot]
  have : IsLocalization (nonZeroDivisors K₀) K' :=
    { map_units := fun s => by
        have hs : (s : K₀) ∈ p0.primeCompl := hmem_eq ▸ s.2
        exact IsLocalization.map_units K' ⟨s.1, hs⟩
      surj := fun z => by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj p0.primeCompl z
        exact ⟨⟨a, ⟨b, hmem_eq.symm ▸ hb⟩⟩, h⟩
      exists_of_eq := fun {a b} h => by
        obtain ⟨⟨c, hc⟩, hcc⟩ := IsLocalization.exists_of_eq (M := p0.primeCompl) h
        exact ⟨⟨c, hmem_eq ▸ hc⟩, hcc⟩ }
  let e : FractionRing K₀ ≃+* K' :=
    (IsLocalization.algEquiv (nonZeroDivisors K₀) (FractionRing K₀) K').toRingEquiv
  have halgK₀ : Algebra.IsAlgebraic K₀ K' := by
    refine ⟨fun x => ?_⟩
    obtain ⟨c, hc⟩ := IsLocalization.surj (nonZeroDivisors K₀) x
    have hc_ne : (c.2 : K₀) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2.2
    refine ⟨Polynomial.C (c.2 : K₀) * Polynomial.X - Polynomial.C c.1, ?_, ?_⟩
    · intro h0
      have hdeg : (Polynomial.C (c.2 : K₀) * Polynomial.X - Polynomial.C c.1).coeff 1 = 0 := by
        rw [h0]; simp
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, mul_one, ite_true] at hdeg
      simp at hdeg
    · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      rw [mul_comm (algebraMap K₀ K' c.2) x, ← hc, sub_self]
  let : Field K' := stalk_base_field ρXbar y
  exact Algebra.IsAlgebraic.perfectField (K := K₀) (L := K')

/-- The generic point of a projective integral scheme over a characteristic-zero field is smooth
(its stalk is a characteristic-zero function field, essentially of finite type over the base field). -/
private theorem genericPoint_mem_smoothLocus {K : Type} [Field K] [CharZero K]
    {Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar]
    (ρXbar : Xbar ⟶ Sp K) [IsProjective ρXbar] :
    genericPoint Xbar ∈ SmoothLocusPoints ρXbar := by
  have := IsProjective.isQuasiProjective ρXbar
  have := IsQuasiProjective.locallyOfFiniteType ρXbar
  have : LocallyOfFinitePresentation ρXbar :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : PerfectField K := inferInstance
  exact ρXbar.genericPoint_mem_smoothLocus_of_perfectField

-- Every DVR `A` that is essentially of finite type over a characteristic-zero field `K` is
-- dominated by a DVR `R₀` essentially of finite type and formally smooth over `K`, with an injective
-- `K`-algebra map `ι : R₀ →ₐ[K] A` mapping `maximalIdeal R₀` onto `maximalIdeal A` and identifying
-- `ResidueField R₀` with a finite-type separating subfield `K_s` of `ResidueField A`.
set_option backward.isDefEq.respectTransparency false in
private theorem krull_inter_maxIdeal {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ⨅ k : ℕ, IsLocalRing.maximalIdeal R ^ k = ⊥ :=
  Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top

private theorem exists_frac_equiv_adjoin {K E : Type} [Field K] [Field E] [Algebra K E]
    {d' : ℕ} (s' : Fin d' → E) (hs'_indep : AlgebraicIndependent K s') :
    ∃ e : FractionRing (MvPolynomial (Fin d') K) ≃ₐ[K]
        IntermediateField.adjoin K (Set.range s'),
      ∀ a : MvPolynomial (Fin d') K,
        (e (algebraMap (MvPolynomial (Fin d') K) (FractionRing (MvPolynomial (Fin d') K)) a)).1 =
          MvPolynomial.aeval s' a := by
  let P' : Type := MvPolynomial (Fin d') K
  let K_s := IntermediateField.adjoin K (Set.range s')
  let evP' : P' →ₐ[K] K_s :=
    { toRingHom := (MvPolynomial.aeval s').codRestrict K_s.toSubalgebra fun c => by
        induction c using MvPolynomial.induction_on with
        | C r =>
          change MvPolynomial.aeval s' (MvPolynomial.C r) ∈ K_s
          rw [MvPolynomial.aeval_C]
          exact K_s.algebraMap_mem r
        | add p q hp hq =>
          rw [map_add]; exact K_s.add_mem hp hq
        | mul_X p i hp =>
          rw [map_mul]
          exact K_s.mul_mem hp
            (IntermediateField.subset_adjoin K (Set.range s') ⟨i, (MvPolynomial.aeval_X s' i).symm⟩)
      commutes' := fun r => by
        apply Subtype.ext
        change MvPolynomial.aeval s' (MvPolynomial.C r) = algebraMap K E r
        simp }
  have hevP'_inj : Function.Injective evP' := fun c₁ c₂ h => by
    have h1 := congrArg Subtype.val h
    exact algebraicIndependent_iff_injective_aeval.mp hs'_indep h1
  have hfrP'_inj : Function.Injective (algebraMap P' (FractionRing P')) :=
    IsFractionRing.injective P' (FractionRing P')
  let evFrac : FractionRing P' →+* K_s :=
    IsFractionRing.lift (g := evP'.toRingHom) hevP'_inj
  let evFracAlg : FractionRing P' →ₐ[K] K_s :=
    { evFrac with
      commutes' := fun r => by
        change evFrac (algebraMap P' (FractionRing P') (algebraMap K P' r)) = algebraMap K K_s r
        rw [IsFractionRing.lift_algebraMap]
        apply Subtype.ext
        simp [evP'] }
  let evE : FractionRing P' →ₐ[K] E := K_s.val.comp evFracAlg
  have hevE_range : Set.range evE = (IntermediateField.adjoin K (Set.range s') : Set E) := by
    let F_im : IntermediateField K E :=
      { carrier := Set.range evE
        mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul evE x y⟩
        one_mem' := ⟨1, map_one evE⟩
        add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add evE x y⟩
        zero_mem' := ⟨0, map_zero evE⟩
        algebraMap_mem' := fun r => ⟨algebraMap K (FractionRing P') r, evE.commutes r⟩
        inv_mem' := by
          rintro _ ⟨x, rfl⟩
          exact ⟨x⁻¹, map_inv₀ evE x⟩ }
    have hle : K_s ≤ F_im := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨algebraMap P' (FractionRing P') (MvPolynomial.X i), ?_⟩
      change (evFrac (algebraMap P' (FractionRing P') (MvPolynomial.X i))).1 = s' i
      rw [IsFractionRing.lift_algebraMap]
      exact MvPolynomial.aeval_X s' i
    have hge : F_im ≤ K_s := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P') x
      have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have hx_eq : x = algebraMap P' (FractionRing P') a * (algebraMap P' (FractionRing P') b)⁻¹ := by
        have hb_fr_ne : algebraMap P' (FractionRing P') b ≠ 0 :=
          (map_ne_zero_iff _ hfrP'_inj).mpr hb_ne
        calc x = x * (algebraMap P' (FractionRing P') b * (algebraMap P' (FractionRing P') b)⁻¹) := by
              rw [mul_inv_cancel₀ hb_fr_ne, mul_one]
          _ = (x * algebraMap P' (FractionRing P') b) * (algebraMap P' (FractionRing P') b)⁻¹ := by ring
          _ = algebraMap P' (FractionRing P') a * (algebraMap P' (FractionRing P') b)⁻¹ := by rw [← hab]
      change (evFracAlg x).1 ∈ K_s
      rw [hx_eq, map_mul, map_inv₀]
      exact K_s.mul_mem (evFracAlg _).2 (K_s.inv_mem (evFracAlg _).2)
    apply Set.ext
    intro z
    exact ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact (evFracAlg x).2,
      fun hz => by obtain ⟨x, rfl⟩ := hle hz; exact ⟨x, rfl⟩⟩
  have hevFrac_surj : Function.Surjective evFracAlg := fun z => by
    obtain ⟨x, hx⟩ : z.1 ∈ Set.range evE := by
      rw [hevE_range]; exact z.2
    refine ⟨x, Subtype.ext hx⟩
  let e : FractionRing P' ≃ₐ[K] K_s :=
    AlgEquiv.ofBijective evFracAlg ⟨evFracAlg.injective, hevFrac_surj⟩
  refine ⟨e, fun a => ?_⟩
  change (evFrac (algebraMap P' (FractionRing P') a)).1 = MvPolynomial.aeval s' a
  rw [IsFractionRing.lift_algebraMap]
  rfl

private theorem exists_frac_equiv_residueField_of_dvr {K : Type} [Field K] (d' : ℕ)
    (R₀ : Type) [CommRing R₀] [Algebra K R₀] [IsLocalRing R₀]
    [Algebra (Polynomial (MvPolynomial (Fin d') K)) R₀]
    [IsScalarTower K (Polynomial (MvPolynomial (Fin d') K)) R₀]
    (p₀ : Ideal (Polynomial (MvPolynomial (Fin d') K))) [p₀.IsPrime]
    [IsLocalization.AtPrime R₀ p₀]
    (hp₀ : p₀ = Ideal.span ({Polynomial.X} : Set (Polynomial (MvPolynomial (Fin d') K)))) :
    ∃ e : FractionRing (MvPolynomial (Fin d') K) ≃ₐ[K] IsLocalRing.ResidueField R₀,
      ∀ a : MvPolynomial (Fin d') K,
        e (algebraMap (MvPolynomial (Fin d') K) (FractionRing (MvPolynomial (Fin d') K)) a) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)
            (algebraMap (Polynomial (MvPolynomial (Fin d') K)) R₀ (Polynomial.C a)) := by
  let P' : Type := MvPolynomial (Fin d') K
  let Pol : Type := Polynomial P'
  let φ₀ : P' →+* IsLocalRing.ResidueField R₀ :=
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)).comp ((algebraMap Pol R₀).comp Polynomial.C)
  let : Algebra P' (IsLocalRing.ResidueField R₀) := φ₀.toAlgebra
  have hmk_eq : ∀ (x : R₀) (a : Pol) (b : p₀.primeCompl),
      x * algebraMap Pol R₀ b = algebraMap Pol R₀ a → x = IsLocalization.mk' R₀ a b := by
    intro x a b hxb
    obtain ⟨ub, hub⟩ := IsLocalization.map_units R₀ b
    have hub' : (ub : R₀) = algebraMap Pol R₀ b := hub
    calc x = x * (algebraMap Pol R₀ b * (ub⁻¹ : R₀ˣ).val) := by rw [← hub', Units.mul_inv, mul_one]
      _ = (x * algebraMap Pol R₀ b) * (ub⁻¹ : R₀ˣ).val := by ring
      _ = algebraMap Pol R₀ a * (ub⁻¹ : R₀ˣ).val := by rw [hxb]
      _ = IsLocalization.mk' R₀ a b := by
          have h1 : IsLocalization.mk' R₀ a b * algebraMap Pol R₀ b = algebraMap Pol R₀ a := by
            rw [mul_comm]; exact IsLocalization.mk'_spec' R₀ a b
          rw [← hub'] at h1
          have h2 : IsLocalization.mk' R₀ a b = algebraMap Pol R₀ a * (ub⁻¹ : R₀ˣ).val := by
            calc IsLocalization.mk' R₀ a b
                = (IsLocalization.mk' R₀ a b * (ub : R₀)) * (ub⁻¹ : R₀ˣ).val := by
                  rw [mul_assoc, Units.mul_inv, mul_one]
              _ = algebraMap Pol R₀ a * (ub⁻¹ : R₀ˣ).val := by rw [h1]
          exact h2.symm
  have hmR₀_eq : IsLocalRing.maximalIdeal R₀ = Ideal.map (algebraMap Pol R₀) p₀ := by
    apply le_antisymm
    · intro x hx
      have hnu : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal _).mp hx
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hxb⟩ := IsLocalization.surj p₀.primeCompl x
      have ha : a ∈ p₀ := by
        by_contra hnot
        obtain ⟨ua, hua⟩ := IsLocalization.map_units R₀ (⟨a, hnot⟩ : p₀.primeCompl)
        obtain ⟨ub, hub⟩ := IsLocalization.map_units R₀ ⟨b, hb⟩
        have hua' : (ua : R₀) = algebraMap Pol R₀ a := hua
        have hub' : (ub : R₀) = algebraMap Pol R₀ b := hub
        apply hnu
        have hmk : x = IsLocalization.mk' R₀ a ⟨b, hb⟩ :=
          hmk_eq x a ⟨b, hb⟩ (by simpa [mul_comm] using hxb)
        rw [hmk]
        have hmul : IsLocalization.mk' R₀ a ⟨b, hb⟩ * ((ua⁻¹ : R₀ˣ).val * (ub : R₀)) = 1 := by
          have hxb' : x * algebraMap Pol R₀ b = algebraMap Pol R₀ a := by simpa [mul_comm] using hxb
          rw [mul_comm (ua⁻¹ : R₀ˣ).val, hub', ← mul_assoc, ← hmk, hxb', ← hua', Units.mul_inv]
        exact isUnit_iff_exists_inv.mpr ⟨(ua⁻¹ : R₀ˣ).val * (ub : R₀), hmul⟩
      have hmk : x = IsLocalization.mk' R₀ a ⟨b, hb⟩ :=
        hmk_eq x a ⟨b, hb⟩ (by simpa [mul_comm] using hxb)
      rw [hmk, IsLocalization.mk'_eq_mul_mk'_one]
      exact (Ideal.map (algebraMap Pol R₀) p₀).mul_mem_right _ (Ideal.mem_map_of_mem _ ha)
    · have hcomap : p₀ ≤ Ideal.comap (algebraMap Pol R₀) (IsLocalRing.maximalIdeal R₀) := by
        intro a ha
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
        rintro ⟨u, hu⟩
        obtain ⟨⟨c, ⟨d, hd⟩⟩, hcd⟩ := IsLocalization.surj p₀.primeCompl (u⁻¹ : R₀ˣ).val
        have h1 : algebraMap Pol R₀ (a * c) = algebraMap Pol R₀ d := by
          rw [map_mul, ← hu, ← hcd, ← mul_assoc, Units.mul_inv, one_mul]
        obtain ⟨⟨t, ht⟩, ht_eq⟩ := IsLocalization.exists_of_eq (M := p₀.primeCompl) h1
        have hd_mem : d ∈ p₀ := by
          have htd : (t : Pol) * d ∈ p₀ := by
            rw [← ht_eq, mul_comm a c]
            exact p₀.mul_mem_left (t : Pol) (p₀.mul_mem_left c ha)
          exact (‹p₀.IsPrime›.mem_or_mem htd).resolve_left ht
        exact hd hd_mem
      have hle : Ideal.comap (algebraMap Pol R₀) (IsLocalRing.maximalIdeal R₀) ≤ p₀ := by
        intro y hy
        by_contra hnot
        exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.mem_comap.mp hy)
          (IsLocalization.map_units R₀ (⟨y, hnot⟩ : p₀.primeCompl))
      have heq : Ideal.comap (algebraMap Pol R₀) (IsLocalRing.maximalIdeal R₀) = p₀ :=
        le_antisymm hle hcomap
      rw [← heq]
      have hmap_eq_top : Ideal.map (algebraMap Pol R₀)
          (Ideal.comap (algebraMap Pol R₀) (IsLocalRing.maximalIdeal R₀)) =
          IsLocalRing.maximalIdeal R₀ := by
        apply le_antisymm
        · rw [Ideal.map_le_iff_le_comap]
        · intro x hx
          obtain ⟨⟨a, ⟨b, hb⟩⟩, hxb⟩ := IsLocalization.surj p₀.primeCompl x
          have ha : a ∈ Ideal.comap (algebraMap Pol R₀) (IsLocalRing.maximalIdeal R₀) := by
            rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
            intro hua
            apply (IsLocalRing.mem_maximalIdeal _).mp hx
            obtain ⟨ua, hua⟩ := hua
            have hmk : x = IsLocalization.mk' R₀ a ⟨b, hb⟩ :=
              hmk_eq x a ⟨b, hb⟩ (by simpa [mul_comm] using hxb)
            rw [hmk]
            exact isUnit_iff_exists_inv.mpr ⟨(ua⁻¹ : R₀ˣ).val * algebraMap Pol R₀ b, by
              have h1 : IsLocalization.mk' R₀ a ⟨b, hb⟩ * algebraMap Pol R₀ b = algebraMap Pol R₀ a := by
                rw [mul_comm]; exact IsLocalization.mk'_spec' R₀ a ⟨b, hb⟩
              rw [mul_comm (ua⁻¹ : R₀ˣ).val, ← mul_assoc, h1, ← hua, Units.mul_inv]⟩
          have hmk : x = IsLocalization.mk' R₀ a ⟨b, hb⟩ :=
            hmk_eq x a ⟨b, hb⟩ (by simpa [mul_comm] using hxb)
          rw [hmk, IsLocalization.mk'_eq_mul_mk'_one]
          exact (Ideal.map (algebraMap Pol R₀) _).mul_mem_right _ (Ideal.mem_map_of_mem _ ha)
      rw [hmap_eq_top]
  have hφ₀_eq : ∀ a : P', φ₀ a =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) (algebraMap Pol R₀ (Polynomial.C a)) := fun _ => rfl
  have hP'_to_resR₀_inj : Function.Injective φ₀ := by
    intro a₁ a₂ h
    let q : R₀ := algebraMap Pol R₀ (Polynomial.C (a₁ - a₂))
    have hq_mem : q ∈ IsLocalRing.maximalIdeal R₀ := by
      rw [hφ₀_eq a₁, hφ₀_eq a₂] at h
      have h0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) q = 0 := by
        dsimp only [q]
        rw [map_sub, map_sub, map_sub, sub_eq_zero]
        exact h
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hq_nunit : ¬ IsUnit q := (IsLocalRing.mem_maximalIdeal _).mp hq_mem
    have hc_mem : Polynomial.C (a₁ - a₂) ∈ p₀ := by
      by_contra hnot
      exact hq_nunit (IsLocalization.map_units R₀ (⟨Polynomial.C (a₁ - a₂), hnot⟩ : p₀.primeCompl))
    rw [hp₀] at hc_mem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hc_mem
    have h0 := congrArg (fun f : Pol => f.coeff 0) hr
    rw [Polynomial.coeff_C_zero, mul_comm, Polynomial.coeff_mul_X_zero] at h0
    exact sub_eq_zero.mp h0
  let evResR₀Frac : FractionRing P' →+* IsLocalRing.ResidueField R₀ :=
    IsFractionRing.lift (g := φ₀) hP'_to_resR₀_inj
  let evResR₀FracAlg : FractionRing P' →ₐ[K] IsLocalRing.ResidueField R₀ :=
    { evResR₀Frac with
      commutes' := fun r => by
        change evResR₀Frac (algebraMap P' (FractionRing P') (algebraMap K P' r)) =
          algebraMap K (IsLocalRing.ResidueField R₀) r
        rw [IsFractionRing.lift_algebraMap]
        change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)
          (algebraMap Pol R₀ (Polynomial.C (algebraMap K P' r))) =
          algebraMap K (IsLocalRing.ResidueField R₀) r
        rw [← Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply K Pol R₀]
        rfl }
  have hevResR₀Frac_surj : Function.Surjective evResR₀FracAlg := by
    intro z
    obtain ⟨q, hq⟩ := (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)).surjective z
    obtain ⟨⟨f, ⟨s, hs⟩⟩, hfs⟩ := IsLocalization.surj p₀.primeCompl q
    have hs0 : (s : Pol).coeff 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ (s : Pol) := Polynomial.X_dvd_iff.mpr h0
      exact hs (hp₀ ▸ Ideal.mem_span_singleton.mpr hdvd)
    let a : P' := f.coeff 0
    let b : P' := s.coeff 0
    have hb_ne : b ≠ 0 := hs0
    refine ⟨IsLocalization.mk' (FractionRing P') a ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb_ne⟩, ?_⟩
    change evResR₀Frac
      (IsLocalization.mk' (FractionRing P') a ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb_ne⟩) = z
    have hspec : evResR₀Frac
        (IsLocalization.mk' (FractionRing P') a ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb_ne⟩) *
        φ₀ b = φ₀ a := by
      have hmk : IsLocalization.mk' (FractionRing P') a ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb_ne⟩ *
          algebraMap P' (FractionRing P') b = algebraMap P' (FractionRing P') a :=
        IsLocalization.mk'_spec (FractionRing P') a ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb_ne⟩
      have h1 := congrArg evResR₀Frac hmk
      rw [map_mul] at h1
      simpa only [evResR₀Frac, IsFractionRing.lift_algebraMap] using h1
    have hs_sub : (s : Pol) - Polynomial.C b ∈ p₀ := by
      rw [hp₀]
      exact Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr (by simp [b]))
    have hf_sub : f - Polynomial.C a ∈ p₀ := by
      rw [hp₀]
      exact Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr (by simp [a]))
    have hs_res : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) (algebraMap Pol R₀ s) = φ₀ b := by
      have h0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)
          (algebraMap Pol R₀ ((s : Pol) - Polynomial.C b)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [hmR₀_eq]; exact Ideal.mem_map_of_mem _ hs_sub)
      rw [map_sub, map_sub, sub_eq_zero] at h0
      exact h0
    have hf_res : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) (algebraMap Pol R₀ f) = φ₀ a := by
      have h0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)
          (algebraMap Pol R₀ (f - Polynomial.C a)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [hmR₀_eq]; exact Ideal.mem_map_of_mem _ hf_sub)
      rw [map_sub, map_sub, sub_eq_zero] at h0
      exact h0
    have hz_mul : z * φ₀ b = φ₀ a := by
      rw [← hq, ← hs_res]
      have hmul : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) q *
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) (algebraMap Pol R₀ s) = φ₀ a := by
        rw [← map_mul, hfs, hf_res]
      exact hmul
    have hφb_ne : φ₀ b ≠ 0 := fun h0 =>
      hb_ne (hP'_to_resR₀_inj (h0.trans (map_zero φ₀).symm))
    exact mul_right_cancel₀ hφb_ne (hspec.trans hz_mul.symm)
  let e : FractionRing P' ≃ₐ[K] IsLocalRing.ResidueField R₀ :=
    AlgEquiv.ofBijective evResR₀FracAlg ⟨evResR₀FracAlg.injective, hevResR₀Frac_surj⟩
  refine ⟨e, fun a => ?_⟩
  change evResR₀Frac (algebraMap P' (FractionRing P') a) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

set_option maxHeartbeats 400000 in
private theorem exists_dvr_dominating_dvr
    {K A : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsDomain A] [IsDiscreteValuationRing A] [Algebra.EssFiniteType K A] :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : Algebra K R₀) (_ : IsNoetherianRing R₀)
      (_ : IsDedekindDomain R₀) (_ : IsDiscreteValuationRing R₀)
      (_ : Algebra.EssFiniteType K R₀) (_ : Algebra.FormallySmooth K R₀)
      (ι : R₀ →ₐ[K] A),
      Function.Injective ι ∧
      (IsLocalRing.maximalIdeal R₀).map ι.toRingHom = IsLocalRing.maximalIdeal A ∧
      ∃ (K_s : IntermediateField K (IsLocalRing.ResidueField A))
        (_ : Algebra.IsSeparable K_s (IsLocalRing.ResidueField A))
        (e : IsLocalRing.ResidueField R₀ ≃+* K_s),
        ∀ x : R₀, (e (IsLocalRing.residue R₀ x)).1 = IsLocalRing.residue A (ι x) := by
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  have : CharZero A := charZero_of_injective_ringHom (algebraMap K A).injective
  -- Step 1: Pick a uniformizer `ϖ` of the DVR `A`.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := A)
  have hmA_eq : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal A := by
    rw [hmA_eq]; exact Ideal.subset_span (Set.mem_singleton ϖ)
  -- Step 2: Pick a finite transcendence basis of `ResidueField A` over `K` and lift it to `A`.
  have hft_resK : Algebra.EssFiniteType K (IsLocalRing.ResidueField A) :=
    inferInstanceAs (Algebra.EssFiniteType K (A ⧸ IsLocalRing.maximalIdeal A))
  have : PerfectField K := inferInstance
  obtain ⟨s, hs_trans, hs_sep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField K (IsLocalRing.ResidueField A)
  let d' : ℕ := s.card
  let e_s : Fin d' ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let s' : Fin d' → IsLocalRing.ResidueField A := fun i => (e_s i).1
  have hs'_indep : AlgebraicIndependent K s' := by
    have hcomp : (fun x : s => (x : IsLocalRing.ResidueField A)) ∘ e_s = s' := rfl
    rw [← hcomp]
    exact hs_trans.1.comp e_s e_s.injective
  let s_vec : Fin d' → A := fun i =>
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)).surjective (s' i) |>.choose
  have hs_vec_mk : ∀ i : Fin d', Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (s_vec i) = s' i :=
    fun i => ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)).surjective (s' i)).choose_spec
  let mkAlg : A →ₐ[K] IsLocalRing.ResidueField A :=
    { Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) with commutes' := fun _ => rfl }
  have hmkAlg_comp : mkAlg.comp (MvPolynomial.aeval s_vec) = MvPolynomial.aeval s' := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hs_vec_mk i
  have hs_vec_indep : AlgebraicIndependent K s_vec := by
    rw [algebraicIndependent_iff_injective_aeval]
    refine Function.Injective.of_comp (f := mkAlg) ?_
    rw [← AlgHom.coe_comp, hmkAlg_comp]
    exact algebraicIndependent_iff_injective_aeval.mp hs'_indep
  have hs_vec_unit : ∀ c : MvPolynomial (Fin d') K, c ≠ 0 →
      IsUnit (MvPolynomial.aeval s_vec c) := by
    intro c hc
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : mkAlg (MvPolynomial.aeval s_vec c) = 0 := by
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (MvPolynomial.aeval s_vec c) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have h0' : MvPolynomial.aeval s' c = 0 := by
      rw [← hmkAlg_comp]; exact h0
    exact hc (algebraicIndependent_iff_injective_aeval.mp hs'_indep (by rw [h0', map_zero]))
  -- Step 3: Show `t_vec := Fin.cons ϖ s_vec : Fin (d' + 1) → A` is algebraically independent over `K`.
  let t_vec : Fin (d' + 1) → A := Fin.cons ϖ s_vec
  have haeval_cons : ∀ f : MvPolynomial (Fin (d' + 1)) K,
      MvPolynomial.aeval t_vec f =
        Polynomial.eval₂ (MvPolynomial.aeval s_vec).toRingHom ϖ (MvPolynomial.finSuccEquiv K d' f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C, MvPolynomial.finSuccEquiv_apply]
      simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [map_mul, hp, map_mul]
        dsimp only [t_vec]
        rw [MvPolynomial.aeval_X, Fin.cons_zero, MvPolynomial.finSuccEquiv_X_zero,
          Polynomial.eval₂_mul, Polynomial.eval₂_X]
      · rw [map_mul, hp, map_mul]
        dsimp only [t_vec]
        rw [MvPolynomial.aeval_X, Fin.cons_succ, MvPolynomial.finSuccEquiv_X_succ,
          Polynomial.eval₂_mul, Polynomial.eval₂_C]
        congr 1
        exact (MvPolynomial.aeval_X s_vec j).symm
  have haeval_unit_of_notMem : ∀ f : MvPolynomial (Fin (d' + 1)) K,
      f ∉ Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin (d' + 1)) K)) →
      IsUnit (MvPolynomial.aeval t_vec f) := by
    intro f hf
    let g : Polynomial (MvPolynomial (Fin d') K) := MvPolynomial.finSuccEquiv K d' f
    have hc0_ne : g.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
      exact Ideal.mem_span_singleton.mpr ⟨(MvPolynomial.finSuccEquiv K d').symm q, by
        apply (MvPolynomial.finSuccEquiv K d').injective
        change g = _
        rw [hq, map_mul, AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]⟩
    have hdiff : MvPolynomial.aeval t_vec f - MvPolynomial.aeval s_vec (g.coeff 0) ∈
        IsLocalRing.maximalIdeal A := by
      rw [haeval_cons f, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have htail : (∑ k ∈ Finset.range g.natDegree,
          MvPolynomial.aeval s_vec (g.coeff (k + 1)) * ϖ ^ (k + 1)) ∈ IsLocalRing.maximalIdeal A := by
        apply (IsLocalRing.maximalIdeal A).sum_mem
        intro k _
        have hpow : ϖ ^ (k + 1) ∈ IsLocalRing.maximalIdeal A := by
          rw [pow_succ]
          exact (IsLocalRing.maximalIdeal A).mul_mem_left _ hϖ_mem
        exact (IsLocalRing.maximalIdeal A).mul_mem_left _ hpow
      have hsub : (∑ k ∈ Finset.range g.natDegree,
            MvPolynomial.aeval s_vec (g.coeff (k + 1)) * ϖ ^ (k + 1)) +
          MvPolynomial.aeval s_vec (g.coeff 0) - MvPolynomial.aeval s_vec (g.coeff 0) ∈
          IsLocalRing.maximalIdeal A := by
        rw [add_sub_cancel_right]; exact htail
      exact hsub
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hsub := (IsLocalRing.maximalIdeal A).sub_mem hmem hdiff
    rw [sub_sub_cancel] at hsub
    exact IsLocalRing.notMem_maximalIdeal.mpr (hs_vec_unit (g.coeff 0) hc0_ne) hsub
  have ht_vec_indep : AlgebraicIndependent K t_vec := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    let g : Polynomial (MvPolynomial (Fin d') K) := MvPolynomial.finSuccEquiv K d' f
    have hg_ne : g ≠ 0 := fun h0 => hne ((MvPolynomial.finSuccEquiv K d').injective (by simpa [g] using h0))
    have hc0_zero : g.coeff 0 = 0 := by
      by_contra hc0_ne
      have hu : IsUnit (MvPolynomial.aeval t_vec f) := haeval_unit_of_notMem f (by
        intro hmem
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
        apply hc0_ne
        have hq' : g = Polynomial.X * MvPolynomial.finSuccEquiv K d' q := by
          change MvPolynomial.finSuccEquiv K d' f = _
          rw [hq, map_mul, MvPolynomial.finSuccEquiv_X_zero]
        rw [hq', Polynomial.coeff_X_mul_zero])
      rw [hf] at hu
      exact IsLocalRing.notMem_maximalIdeal.mpr hu (IsLocalRing.maximalIdeal A).zero_mem
    have heval : Polynomial.eval₂ (MvPolynomial.aeval s_vec).toRingHom ϖ g = 0 := by
      rw [← haeval_cons f]; exact hf
    have hex : ∃ j : ℕ, g.coeff j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hg_ne (Polynomial.ext fun j => by simp [hall j])
    let j₀ : ℕ := Nat.find hex
    have hj₀_ne : g.coeff j₀ ≠ 0 := Nat.find_spec hex
    have hj₀_min : ∀ j < j₀, g.coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
    have hj₀_pos : 0 < j₀ :=
      Nat.pos_of_ne_zero fun hj0 => hj₀_ne (hj0 ▸ hc0_zero)
    have hsum : ∑ j ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ j = 0 := by
      rw [Polynomial.eval₂_eq_sum_range] at heval
      simpa [Algebra.smul_def] using heval
    have herase : ∑ j ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ j =
        ∑ j ∈ (Finset.range (g.natDegree + 1)).filter (fun j => j₀ ≤ j),
          MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      rw [hj₀_min j (hnot hj), map_zero, zero_mul]
    have hsplit : ∑ j ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ j =
        ϖ ^ j₀ * (MvPolynomial.aeval s_vec (g.coeff j₀) +
          ϖ * ∑ j ∈ (Finset.range (g.natDegree + 1)).filter (fun j => j₀ < j),
            MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ (j - j₀ - 1)) := by
      rw [herase]
      have hsplit2 : (Finset.range (g.natDegree + 1)).filter (fun j => j₀ ≤ j) =
          insert j₀ ((Finset.range (g.natDegree + 1)).filter (fun j => j₀ < j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hj, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hj, hlt⟩
        · rintro (rfl | ⟨hj, hlt⟩)
          · by_cases hle : j₀ ≤ g.natDegree
            · exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), le_rfl⟩
            · exfalso; exact hj₀_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hle))
          · exact ⟨hj, le_of_lt hlt⟩
      rw [hsplit2, Finset.sum_insert (by simp)]
      have htail : ∑ j ∈ (Finset.range (g.natDegree + 1)).filter (fun j => j₀ < j),
          MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ j =
          ϖ ^ (j₀ + 1) * ∑ j ∈ (Finset.range (g.natDegree + 1)).filter (fun j => j₀ < j),
            MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ (j - j₀ - 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_filter] at hj
        have hpow : ϖ ^ j = ϖ ^ (j₀ + 1) * ϖ ^ (j - j₀ - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      rw [htail, pow_succ]; ring
    rw [hsplit] at hsum
    have hpow_ne : ϖ ^ j₀ ≠ 0 := pow_ne_zero j₀ hϖ_ne
    have hfac_zero : MvPolynomial.aeval s_vec (g.coeff j₀) +
        ϖ * ∑ j ∈ (Finset.range (g.natDegree + 1)).filter (fun j => j₀ < j),
          MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ (j - j₀ - 1) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hpow_ne
    have htail_mem : ϖ * ∑ j ∈ (Finset.range (g.natDegree + 1)).filter (fun j => j₀ < j),
        MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ (j - j₀ - 1) ∈ IsLocalRing.maximalIdeal A := by
      rw [mul_comm ϖ]
      exact (IsLocalRing.maximalIdeal A).mul_mem_left _ hϖ_mem
    have hu_mem : MvPolynomial.aeval s_vec (g.coeff j₀) ∈ IsLocalRing.maximalIdeal A := by
      have h1 : MvPolynomial.aeval s_vec (g.coeff j₀) +
          ϖ * ∑ j ∈ (Finset.range (g.natDegree + 1)).filter (fun j => j₀ < j),
            MvPolynomial.aeval s_vec (g.coeff j) * ϖ ^ (j - j₀ - 1) ∈ IsLocalRing.maximalIdeal A := by
        rw [hfac_zero]; exact (IsLocalRing.maximalIdeal A).zero_mem
      have h2 := (IsLocalRing.maximalIdeal A).sub_mem h1 htail_mem
      simpa using h2
    exact IsLocalRing.notMem_maximalIdeal.mpr (hs_vec_unit (g.coeff j₀) hj₀_ne) hu_mem
  -- Step 4: Build the DVR `R₀ = (K[t₁, ..., t_{d'}][X])_{(X)}` and the local embedding `ι : R₀ →ₐ[K] A`.
  let P' : Type := MvPolynomial (Fin d') K
  let Pol : Type := Polynomial P'
  have : IsDomain P' := inferInstance
  have : IsNoetherianRing Pol := inferInstance
  let p₀ : Ideal Pol := Ideal.span {Polynomial.X}
  have hp₀_prime : p₀.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, fun {a b} hab => ?_⟩
    · intro htop
      have h1 : (1 : Pol) ∈ p₀ := htop ▸ Submodule.mem_top
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
      have h0 := congrArg (fun f : Pol => f.coeff 0) hq
      rw [Polynomial.coeff_one_zero, mul_comm, Polynomial.coeff_mul_X_zero] at h0
      exact zero_ne_one h0.symm
    · by_contra h
      push Not at h
      obtain ⟨ha, hb⟩ := h
      have ha0 : a.coeff 0 ≠ 0 := fun h0 => ha (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0))
      have hb0 : b.coeff 0 ≠ 0 := fun h0 => hb (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0))
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hab
      have h0' := congrArg (fun f : Pol => f.coeff 0) hq
      rw [Polynomial.mul_coeff_zero, mul_comm Polynomial.X q, Polynomial.coeff_mul_X_zero] at h0'
      exact mul_ne_zero ha0 hb0 h0'
  let R₀ : Type := Localization.AtPrime p₀
  have : IsDomain R₀ := inferInstance
  have : IsNoetherianRing R₀ := inferInstance
  have hmR₀_eq : IsLocalRing.maximalIdeal R₀ = Ideal.map (algebraMap Pol R₀) p₀ :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  let ϖ₀ : R₀ := algebraMap Pol R₀ Polynomial.X
  have hϖ₀_span : IsLocalRing.maximalIdeal R₀ = Ideal.span {ϖ₀} := by
    rw [hmR₀_eq, Ideal.map_span, Set.image_singleton]
  have hϖ₀_pow_ne : ∀ k : ℕ, ϖ₀ ^ k ≠ 0 := by
    intro k hk
    rw [← map_pow] at hk
    obtain ⟨⟨s, hs⟩, hxs⟩ := (IsLocalization.map_eq_zero_iff p₀.primeCompl (S := R₀) _).mp hk
    have hs_ne : (s : Pol) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (p₀.primeCompl_le_nonZeroDivisors hs)
    have hxs' : Polynomial.X ^ k * (s : Pol) = 0 := by rw [mul_comm]; exact hxs
    have hpk0 : (Polynomial.X : Pol) ^ k = 0 := (mul_eq_zero.mp hxs').resolve_right hs_ne
    have hc : ((Polynomial.X : Pol) ^ k).coeff k = 0 := by rw [hpk0]; simp
    rw [Polynomial.coeff_X_pow] at hc
    simp at hc
  have hR₀_krull : ⨅ k : ℕ, IsLocalRing.maximalIdeal R₀ ^ k = ⊥ := by
    convert! krull_inter_maxIdeal (R := R₀)
  -- Every nonzero element of `R₀` is `u * ϖ₀ ^ n` with `u` a unit.
  have heq_pow_mul_unit : ∀ x : R₀, x ≠ 0 → ∃ (n : ℕ) (u : R₀ˣ), x = (u : R₀) * ϖ₀ ^ n := by
    intro x hx
    have hex : ∃ k : ℕ, x ∉ IsLocalRing.maximalIdeal R₀ ^ k := by
      by_contra hall; push Not at hall
      exact hx (by
        have hmem : x ∈ ⨅ k : ℕ, IsLocalRing.maximalIdeal R₀ ^ k := Ideal.mem_iInf.mpr hall
        rwa [hR₀_krull] at hmem)
    let k := Nat.find hex
    have hk_not : x ∉ IsLocalRing.maximalIdeal R₀ ^ k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, pow_zero, Ideal.one_eq_top] at hk_not
      exact hk_not Submodule.mem_top
    have hx_mem : x ∈ IsLocalRing.maximalIdeal R₀ ^ (k - 1) :=
      not_not.mp (Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos))
    have hpow_span : IsLocalRing.maximalIdeal R₀ ^ (k - 1) = Ideal.span {ϖ₀ ^ (k - 1)} := by
      rw [hϖ₀_span, Ideal.span_singleton_pow]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hpow_span ▸ hx_mem)
    have hu_unit : IsUnit u := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hum
      apply hk_not
      have h1 : IsLocalRing.maximalIdeal R₀ ^ k = Ideal.span {ϖ₀ ^ k} := by
        rw [hϖ₀_span, Ideal.span_singleton_pow]
      rw [h1]
      rw [hϖ₀_span] at hum
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hum
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
      exact Ideal.mem_span_singleton.mpr ⟨v, by rw [hu, hv, ← mul_assoc, ← pow_succ, hk1]⟩
    exact ⟨k - 1, hu_unit.unit, by rw [hu, mul_comm]; rfl⟩
  have : IsPrincipalIdealRing R₀ := by
    refine ⟨fun J => ?_⟩
    by_cases hJ : J = ⊥
    · exact ⟨0, by simp [hJ]⟩
    · obtain ⟨x, hxJ, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      obtain ⟨n₀, u₀, hx_eq⟩ := heq_pow_mul_unit x hx_ne
      have hpow_mem : ϖ₀ ^ n₀ ∈ J := by
        have h1 : (u₀⁻¹ : R₀ˣ).val * x ∈ J := J.mul_mem_left _ hxJ
        rw [hx_eq, ← mul_assoc, Units.inv_mul, one_mul] at h1
        exact h1
      have hex : ∃ n : ℕ, ϖ₀ ^ n ∈ J := ⟨n₀, hpow_mem⟩
      let m := Nat.find hex
      have hm_mem : ϖ₀ ^ m ∈ J := Nat.find_spec hex
      have hm_min : ∀ n < m, ϖ₀ ^ n ∉ J := fun n hn => Nat.find_min hex hn
      refine ⟨ϖ₀ ^ m, ?_⟩
      rw [Ideal.submodule_span_eq]
      refine (le_antisymm ?_ ?_).symm
      · rw [Ideal.span_singleton_le_iff_mem]; exact hm_mem
      · intro y hy
        by_cases hy0 : y = 0
        · rw [hy0]; exact Ideal.zero_mem _
        · obtain ⟨r, v, hy_eq⟩ := heq_pow_mul_unit y hy0
          by_cases hnm : m ≤ r
          · rw [hy_eq]
            exact Ideal.mem_span_singleton.mpr ⟨(v : R₀) * ϖ₀ ^ (r - m), by
              rw [← mul_assoc, mul_comm (ϖ₀ ^ m), mul_assoc, ← pow_add, Nat.add_sub_of_le hnm]⟩
          · exfalso
            have hlt : r < m := Nat.lt_of_not_ge hnm
            have h1 : (v⁻¹ : R₀ˣ).val * y ∈ J := J.mul_mem_left _ hy
            rw [hy_eq, ← mul_assoc, Units.inv_mul, one_mul] at h1
            exact hm_min r hlt h1
  have hR₀_not_field : ¬ IsField R₀ := by
    intro hf
    have hϖ₀_nunit : ¬ IsUnit ϖ₀ := by
      rw [← IsLocalRing.notMem_maximalIdeal, hϖ₀_span]
      exact not_not.mpr (Ideal.subset_span (Set.mem_singleton ϖ₀))
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel (hϖ₀_pow_ne 1)
    rw [pow_one] at hb
    exact hϖ₀_nunit (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)
  have hdimR₀ : ringKrullDim R₀ = 1 := (IsPrincipalIdealRing.ringKrullDim_eq_one R₀) hR₀_not_field
  have : IsIntegrallyClosed R₀ := inferInstance
  have : IsDiscreteValuationRing R₀ := isDVR_of_isIntegrallyClosed_ringKrullDim_eq_one hdimR₀
  have : IsDedekindDomain R₀ := inferInstance
  -- Algebra map `P ≃ₐ[K] Pol →ₐ[K] R₀ →ₐ[K] A`.
  let P := MvPolynomial (Fin (d' + 1)) K
  let φPol : P ≃ₐ[K] Pol := MvPolynomial.finSuccEquiv K d'
  let φR₀_pol : Pol →ₐ[K] R₀ := IsScalarTower.toAlgHom K Pol R₀
  let φP_R₀ : P →ₐ[K] R₀ := φR₀_pol.comp φPol.toAlgHom
  have hφPol_ker : p₀ = Ideal.span {φPol (MvPolynomial.X 0)} := by
    change Ideal.span {Polynomial.X} = Ideal.span {MvPolynomial.finSuccEquiv K d' (MvPolynomial.X 0)}
    rw [MvPolynomial.finSuccEquiv_X_zero]
  have hφP_unit : ∀ f : P, f ∉ Ideal.span ({MvPolynomial.X 0} : Set P) →
      IsUnit (φP_R₀ f) := by
    intro f hf
    have hmem : φPol f ∈ p₀.primeCompl := by
      intro h0
      rw [hφPol_ker] at h0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h0
      exact hf (Ideal.mem_span_singleton.mpr ⟨φPol.symm q, φPol.injective (by
        rw [map_mul, AlgEquiv.apply_symm_apply]
        exact hq)⟩)
    exact IsLocalization.map_units R₀ ⟨φPol f, hmem⟩
  let φP_A : P →ₐ[K] A := MvPolynomial.aeval t_vec
  let φPol_A : Pol →ₐ[K] A := φP_A.comp φPol.symm.toAlgHom
  let : Algebra P A := φP_A.toRingHom.toAlgebra
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K A c = MvPolynomial.aeval t_vec (algebraMap K P c)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  let : Algebra P Pol := φPol.toRingHom.toAlgebra
  let : Algebra Pol A := φPol_A.toRingHom.toAlgebra
  have : IsScalarTower K Pol A := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K A c = φP_A (φPol.symm (algebraMap K Pol c))
    simp
  have : IsScalarTower P Pol A := IsScalarTower.of_algebraMap_eq fun f => by
    change φP_A f = φP_A (φPol.symm (φPol f))
    rw [φPol.symm_apply_apply]
  let ι : R₀ →ₐ[K] A :=
    IsLocalization.liftAlgHom (M := p₀.primeCompl) (f := IsScalarTower.toAlgHom K Pol A) (by
      rintro ⟨g, hg⟩
      have hg' : φPol.symm g ∉ Ideal.span ({MvPolynomial.X 0} : Set P) := by
        intro hmem
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
        apply hg
        change g ∈ Ideal.span {Polynomial.X}
        exact Ideal.mem_span_singleton.mpr ⟨φPol q, by
          have h1 := congrArg φPol hq
          rw [φPol.apply_symm_apply, map_mul] at h1
          rw [h1, show φPol (MvPolynomial.X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero]⟩
      change IsUnit (φP_A (φPol.symm g))
      exact haeval_unit_of_notMem _ hg')
  let : Algebra R₀ A := ι.toRingHom.toAlgebra
  have : IsScalarTower K R₀ A := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  have : IsScalarTower Pol R₀ A := IsScalarTower.of_algebraMap_eq fun g => by
    change (IsScalarTower.toAlgHom K Pol A) g = ι (algebraMap Pol R₀ g)
    simp [ι]
  have hιX : ι ϖ₀ = ϖ := by
    change (algebraMap R₀ A) ((algebraMap Pol R₀) Polynomial.X) = ϖ
    rw [← IsScalarTower.algebraMap_apply Pol R₀ A]
    change φP_A (φPol.symm Polynomial.X) = ϖ
    have hX : φPol.symm Polynomial.X = MvPolynomial.X 0 := by
      apply φPol.injective
      rw [φPol.apply_symm_apply]
      exact (MvPolynomial.finSuccEquiv_X_zero (R := K) (n := d')).symm
    rw [hX, MvPolynomial.aeval_X]
    rfl
  have hι_inj : Function.Injective ι := by
    let ker : Ideal R₀ := RingHom.ker ι.toRingHom
    have hker_ne_top : ker ≠ ⊤ := fun htop =>
      one_ne_zero (by
        have h1 : (1 : R₀) ∈ ker := htop ▸ Submodule.mem_top
        have h0 : ι 1 = 0 := h1
        rw [map_one] at h0
        exact h0)
    have hker_le_m : ker ≤ IsLocalRing.maximalIdeal R₀ := fun y hy =>
      (IsLocalRing.mem_maximalIdeal _).mpr fun huy =>
        hker_ne_top (Ideal.eq_top_of_isUnit_mem ker hy huy)
    have hker_bot : ker = ⊥ := by
      by_contra hne
      have hlt : ker < IsLocalRing.maximalIdeal R₀ := by
        refine lt_of_le_of_ne hker_le_m fun heq => ?_
        have hX_ker : ϖ₀ ∈ ker := by
          rw [heq, hϖ₀_span]
          exact Ideal.subset_span (Set.mem_singleton ϖ₀)
        have h0 : ι ϖ₀ = 0 := hX_ker
        rw [hιX] at h0
        exact hϖ_ne h0
      let q0 : PrimeSpectrum R₀ := ⟨⊥, Ideal.isPrime_bot⟩
      let q1 : PrimeSpectrum R₀ := ⟨ker, RingHom.ker_isPrime _⟩
      let q2 : PrimeSpectrum R₀ := ⟨IsLocalRing.maximalIdeal R₀,
        (IsLocalRing.maximalIdeal.isMaximal R₀).isPrime⟩
      have hle2 : (2 : WithBot ℕ∞) ≤ ringKrullDim R₀ := by
        let ser : LTSeries (PrimeSpectrum R₀) :=
          { length := 2, toFun := ![q0, q1, q2],
            step := fun i => (by
              fin_cases i
              · exact bot_lt_iff_ne_bot.mpr fun h => hne h
              · exact hlt) }
        have h1 : (ser.length : WithBot ℕ∞) ≤ ringKrullDim R₀ :=
          le_iSup (fun s : LTSeries (PrimeSpectrum R₀) => (s.length : WithBot ℕ∞)) ser
        have hlen : ser.length = 2 := rfl
        rw [hlen] at h1; exact h1
      rw [hdimR₀] at hle2
      exact absurd hle2 (by decide)
    intro x y hxy
    have hsub : x - y ∈ ker := by
      change ι (x - y) = 0
      rw [map_sub, hxy, sub_self]
    rw [hker_bot, Ideal.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  have hmap_eq : (IsLocalRing.maximalIdeal R₀).map ι.toRingHom = IsLocalRing.maximalIdeal A := by
    rw [hϖ₀_span, Ideal.map_span, Set.image_singleton]
    change Ideal.span {ι ϖ₀} = IsLocalRing.maximalIdeal A
    rw [hιX, hmA_eq]
  have hft_R₀ : Algebra.EssFiniteType K R₀ := by
    have : Algebra.EssFiniteType K Pol := inferInstance
    have : Algebra.EssFiniteType Pol R₀ :=
      Algebra.EssFiniteType.of_isLocalization (R := Pol) (S := R₀) p₀.primeCompl
    exact Algebra.EssFiniteType.comp K Pol R₀
  have hι_local : IsLocalHom ι.toRingHom := ⟨fun x hx => by
    by_contra hnu
    have hmem : x ∈ IsLocalRing.maximalIdeal R₀ := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hmap : ι x ∈ IsLocalRing.maximalIdeal A := by
      rw [← hmap_eq]; exact Ideal.mem_map_of_mem _ hmem
    exact IsLocalRing.notMem_maximalIdeal.mpr hx hmap⟩
  -- Step 5: Identify `ResidueField R₀` with `K_s := IntermediateField.adjoin K s` compatibly with `ResidueField.map ι`.
  have himg_eq : Set.range s' = (s : Set (IsLocalRing.ResidueField A)) := by
    ext z
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e_s i).2, fun hz => ⟨e_s.symm ⟨z, hz⟩, by simp [s']⟩⟩
  obtain ⟨eFracKs', heFracKs'⟩ := exists_frac_equiv_adjoin s' hs'_indep
  let K_s := IntermediateField.adjoin K (s : Set (IsLocalRing.ResidueField A))
  let eKs : IntermediateField.adjoin K (Set.range s') ≃ₐ[K] K_s :=
    IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin K) himg_eq)
  let eFracKs : FractionRing P' ≃ₐ[K] K_s := eFracKs'.trans eKs
  have heFracKs : ∀ a : P',
      (eFracKs (algebraMap P' (FractionRing P') a)).1 = MvPolynomial.aeval s' a := fun a =>
    heFracKs' a
  obtain ⟨eResR₀Frac, heResR₀Frac⟩ :=
    exists_frac_equiv_residueField_of_dvr (K := K) d' R₀ p₀ rfl
  have halgP'_res : ∀ a : P',
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) (algebraMap Pol R₀ (Polynomial.C a)) =
        algebraMap P' (IsLocalRing.ResidueField R₀) a := fun _ => rfl
  let eResR₀Ks : IsLocalRing.ResidueField R₀ ≃+* K_s :=
    eResR₀Frac.symm.toRingEquiv.trans eFracKs.toRingEquiv
  have hresMap_P' : ∀ a : P',
      IsLocalRing.ResidueField.map ι.toRingHom (algebraMap P' (IsLocalRing.ResidueField R₀) a) =
        MvPolynomial.aeval s' a := by
    have hι_eq : ∀ g : Pol, ι (algebraMap Pol R₀ g) = φPol_A g := fun g =>
      (IsScalarTower.algebraMap_apply Pol R₀ A g).symm
    have h1 : ∀ a : P',
        IsLocalRing.ResidueField.map ι.toRingHom (algebraMap P' (IsLocalRing.ResidueField R₀) a) =
        mkAlg (φPol_A (Polynomial.C a)) := by
      intro a
      have ha_eq : algebraMap P' (IsLocalRing.ResidueField R₀) a =
          IsLocalRing.residue R₀ (algebraMap Pol R₀ (Polynomial.C a)) := rfl
      rw [ha_eq, IsLocalRing.ResidueField.map_residue]
      change mkAlg (ι (algebraMap Pol R₀ (Polynomial.C a))) = _
      rw [hι_eq]
    have hC' : ∀ a : P', mkAlg (φP_A (φPol.symm (Polynomial.C a))) = MvPolynomial.aeval s' a := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C r =>
        have h1' : φPol.symm (algebraMap K Pol r) = algebraMap K P r := (φPol.symm.toAlgHom).commutes r
        have h2' : φP_A (algebraMap K P r) = algebraMap K A r := φP_A.commutes r
        have h3' : mkAlg (algebraMap K A r) = algebraMap K (IsLocalRing.ResidueField A) r := mkAlg.commutes r
        have h4' : algebraMap K (IsLocalRing.ResidueField A) r = MvPolynomial.aeval s' (algebraMap K P' r) :=
          (MvPolynomial.aeval_C s' r).symm
        change mkAlg (φP_A (φPol.symm (algebraMap K Pol r))) = MvPolynomial.aeval s' (algebraMap K P' r)
        rw [h1', h2', h3', h4']
      | add p q hp hq =>
        rw [Polynomial.C_add, map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [Polynomial.C_mul, map_mul, map_mul, map_mul, map_mul, hp, ← hmkAlg_comp]
        congr 1
        have hXi : φPol.symm (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i.succ := by
          apply φPol.injective
          rw [φPol.apply_symm_apply]
          exact (MvPolynomial.finSuccEquiv_X_succ (R := K) (j := i)).symm
        rw [hXi]
        change mkAlg (MvPolynomial.aeval (Fin.cons ϖ s_vec) (MvPolynomial.X i.succ)) =
          mkAlg (MvPolynomial.aeval s_vec (MvPolynomial.X i))
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Fin.cons_succ]
    have hC : ∀ a : P', mkAlg (φPol_A (Polynomial.C a)) = MvPolynomial.aeval s' a := hC'
    intro a
    exact (h1 a).trans (hC a)
  have hresMap_eq : ∀ x : R₀,
      (eResR₀Ks (IsLocalRing.residue R₀ x)).1 = IsLocalRing.residue A (ι x) := by
    intro x
    let y : FractionRing P' := eResR₀Frac.symm (IsLocalRing.residue R₀ x)
    have hy : eResR₀Frac y = IsLocalRing.residue R₀ x := eResR₀Frac.apply_symm_apply _
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P') y
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hb_fr_ne : algebraMap P' (FractionRing P') b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective P' (FractionRing P'))).mpr hb_ne
    have hy_eq' : y = algebraMap P' (FractionRing P') a * (algebraMap P' (FractionRing P') b)⁻¹ := by
      calc y = y * (algebraMap P' (FractionRing P') b * (algebraMap P' (FractionRing P') b)⁻¹) := by
            rw [mul_inv_cancel₀ hb_fr_ne, mul_one]
        _ = (y * algebraMap P' (FractionRing P') b) * (algebraMap P' (FractionRing P') b)⁻¹ := by ring
        _ = algebraMap P' (FractionRing P') a * (algebraMap P' (FractionRing P') b)⁻¹ := by rw [hab]
    have hy_eq : IsLocalRing.residue R₀ x =
        eResR₀Frac (algebraMap P' (FractionRing P') a) *
          (eResR₀Frac (algebraMap P' (FractionRing P') b))⁻¹ := by
      rw [← hy, hy_eq', map_mul, map_inv₀]
    have he_eq : eResR₀Ks (IsLocalRing.residue R₀ x) =
        eFracKs (algebraMap P' (FractionRing P') a) * (eFracKs (algebraMap P' (FractionRing P') b))⁻¹ := by
      change eFracKs (eResR₀Frac.symm (IsLocalRing.residue R₀ x)) = _
      rw [hy_eq]
      simp only [map_mul, map_inv₀, eResR₀Frac.symm_apply_apply]
    change (eResR₀Ks (IsLocalRing.residue R₀ x)).1 =
      IsLocalRing.ResidueField.map ι.toRingHom (IsLocalRing.residue R₀ x)
    rw [he_eq, hy_eq, map_mul, map_inv₀]
    have ha1 : (eFracKs (algebraMap P' (FractionRing P') a)).1 =
        IsLocalRing.ResidueField.map ι.toRingHom (eResR₀Frac (algebraMap P' (FractionRing P') a)) := by
      rw [heFracKs a, heResR₀Frac a]
      exact (hresMap_P' a).symm
    have hb1 : (eFracKs (algebraMap P' (FractionRing P') b)).1 =
        IsLocalRing.ResidueField.map ι.toRingHom (eResR₀Frac (algebraMap P' (FractionRing P') b)) := by
      rw [heFracKs b, heResR₀Frac b]
      exact (hresMap_P' b).symm
    change K_s.val (eFracKs (algebraMap P' (FractionRing P') a) *
        (eFracKs (algebraMap P' (FractionRing P') b))⁻¹) = _
    rw [map_mul, map_inv₀]
    change (eFracKs (algebraMap P' (FractionRing P') a)).1 *
        ((eFracKs (algebraMap P' (FractionRing P') b)).1)⁻¹ = _
    rw [ha1, hb1]
  have : Algebra.FormallySmooth K P := inferInstance
  have : Algebra.FormallySmooth K Pol := Algebra.FormallySmooth.of_equiv φPol
  have : Algebra.FormallySmooth K R₀ :=
    Algebra.FormallySmooth.comp K Pol R₀
  exact ⟨R₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hft_R₀,
    inferInstance, ι, hι_inj, hmap_eq, K_s, hs_sep, eResR₀Ks, hresMap_eq⟩

-- Every DVR `A` that is essentially of finite type over a characteristic-zero field `K` is
-- formally smooth over `K`.
set_option backward.isDefEq.respectTransparency false in
private theorem formallySmooth_of_isDVR_of_essFiniteType
    {K A : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsDomain A] [IsDiscreteValuationRing A] [Algebra.EssFiniteType K A] :
    Algebra.FormallySmooth K A := by
  obtain ⟨R₀, _, _, _, _, _, _, _, ι, hι_inj, hmap_eq, K_s, hs_sep, eResR₀Ks, hresMap_eq⟩ :=
    exists_dvr_dominating_dvr (K := K) (A := A)
  let : Algebra R₀ A := ι.toRingHom.toAlgebra
  have : IsScalarTower K R₀ A := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  have hlocal_hom : IsLocalHom ι.toRingHom := ⟨fun x hx => by
    by_contra hnu
    have hmem : x ∈ IsLocalRing.maximalIdeal R₀ := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hmap : ι x ∈ IsLocalRing.maximalIdeal A := by
      rw [← hmap_eq]; exact Ideal.mem_map_of_mem _ hmem
    exact IsLocalRing.notMem_maximalIdeal.mpr hx hmap⟩
  have hflat : Module.Flat R₀ A :=
    (IsDedekindDomain.flat_iff_torsion_eq_bot (R := R₀) (M := A)).mpr (by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨r, hr_ne⟩, hrx⟩
      have hrA_ne : algebraMap R₀ A r ≠ 0 :=
        fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp hr_ne (hι_inj (h0.trans (map_zero _).symm))
      exact (mul_eq_zero.mp hrx).resolve_left hrA_ne)
  let kR : Type := R₀ ⧸ IsLocalRing.maximalIdeal R₀
  let f_k : kR →+* K_s :=
    { toFun := eResR₀Ks
      map_one' := map_one eResR₀Ks
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_mul eResR₀Ks (IsLocalRing.residue R₀ a) (IsLocalRing.residue R₀ b)
      map_zero' := map_zero eResR₀Ks
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add eResR₀Ks (IsLocalRing.residue R₀ a) (IsLocalRing.residue R₀ b) }
  let : Algebra kR K_s := f_k.toAlgebra
  let : Algebra kR (IsLocalRing.ResidueField A) := (K_s.val.toRingHom.comp f_k).toAlgebra
  have : IsScalarTower kR K_s (IsLocalRing.ResidueField A) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e_k_Ks : kR ≃ₐ[kR] K_s :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom kR kR K_s)
      ⟨eResR₀Ks.injective, eResR₀Ks.surjective⟩
  have : Algebra.FormallyEtale kR K_s := Algebra.FormallyEtale.of_equiv e_k_Ks
  have : Algebra.FormallyEtale K_s (IsLocalRing.ResidueField A) :=
    Algebra.FormallyEtale.of_isSeparable K_s (IsLocalRing.ResidueField A)
  have : Algebra.FormallyEtale kR (IsLocalRing.ResidueField A) :=
    Algebra.FormallyEtale.comp kR K_s (IsLocalRing.ResidueField A)
  let e_quot_ring :
      (A ⧸ (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ A)) ≃+*
      (A ⧸ IsLocalRing.maximalIdeal A) :=
    Ideal.quotientEquiv ((IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ A))
      (IsLocalRing.maximalIdeal A) (RingEquiv.refl A)
      (by
        have h1 : IsLocalRing.maximalIdeal A =
            Ideal.map (RingEquiv.refl A : A →+* A) ((IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ A)) := by
          rw [show (RingEquiv.refl A : A →+* A) = RingHom.id A from rfl, Ideal.map_id]
          exact hmap_eq.symm
        exact h1)
  let e_quot : (A ⧸ (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ A)) ≃ₐ[kR]
      IsLocalRing.ResidueField A :=
    { e_quot_ring with
      commutes' := fun z => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
        change e_quot_ring (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ A))
            (algebraMap R₀ A r)) = (eResR₀Ks (IsLocalRing.residue R₀ r)).1
        rw [show e_quot_ring (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ A))
            (algebraMap R₀ A r)) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)
            (RingEquiv.refl A (algebraMap R₀ A r)) from
          Ideal.quotientEquiv_mk _ _ (RingEquiv.refl A) _ _]
        exact (hresMap_eq r).symm }
  have : Algebra.FormallyEtale kR (A ⧸ (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ A)) :=
    Algebra.FormallyEtale.of_equiv e_quot.symm
  have : Algebra.FormallySmooth kR (kR ⊗[R₀] A) :=
    Algebra.FormallySmooth.of_equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A (IsLocalRing.maximalIdeal R₀))
  have : Algebra.FormallySmooth (IsLocalRing.ResidueField R₀)
      (IsLocalRing.ResidueField R₀ ⊗[R₀] A) := this
  have hft_R₀A : Algebra.EssFiniteType R₀ A := Algebra.EssFiniteType.of_comp K R₀ A
  let P_sub : Type := Algebra.EssFiniteType.subalgebra R₀ A
  let M_sub : Submonoid P_sub := Algebra.EssFiniteType.submonoid R₀ A
  have : Algebra.FinitePresentation R₀ P_sub :=
    (Algebra.FinitePresentation.of_finiteType (R := R₀) (A := P_sub)).mp inferInstance
  have : IsLocalization M_sub A := Algebra.EssFiniteType.isLocalization R₀ A
  have : Algebra.FormallySmooth R₀ A :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (R := R₀) (S := A) (P := P_sub) M_sub
  exact Algebra.FormallySmooth.comp K R₀ A

/-- Every height-1 point of a 2-dimensional normal projective integral scheme over a
characteristic-zero field is a smooth point (since its stalk is a 1-dimensional normal
Noetherian local domain, hence a DVR and regular local ring, and `K` is perfect). -/
private theorem height_one_mem_smoothLocus {K : Type} [Field K] [CharZero K]
    {Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar]
    (ρXbar : Xbar ⟶ Sp K) [IsProjective ρXbar] (hdimXbar : topologicalKrullDim Xbar = 2)
    (hnorm : ∀ y : Xbar, IsIntegrallyClosed (Xbar.Os y))
    {y : Xbar} (hy : Order.height y = 1) :
    y ∈ SmoothLocusPoints ρXbar := by
  have := IsProjective.isQuasiProjective ρXbar
  have := IsQuasiProjective.locallyOfFiniteType ρXbar
  have := LocallyOfFiniteType.isLocallyNoetherian ρXbar
  have : LocallyOfFinitePresentation ρXbar :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hkr_y : ringKrullDim (Xbar.Os y) = 1 := by
    have hcoht : Order.coheight y = 1 := by
      have hsum := ρXbar.height_add_coheight y
      rw [hdimXbar, hy] at hsum
      have hadd : (1 : ℕ∞) + Order.coheight y = 2 := by
        apply WithBot.coe_injective
        simpa [Nat.cast_add, Nat.cast_one] using hsum
      cases hco : Order.coheight y with
      | top => rw [hco] at hadd; exact absurd hadd (by decide)
      | coe n =>
        rw [hco] at hadd
        cases n with
        | zero => exact absurd hadd (by decide)
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            have hnat : 1 + (k + 2) = 2 := by
              have : ((1 + (k + 2) : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := by
                simpa [Nat.cast_add, add_assoc] using hadd
              exact_mod_cast this
            omega
    change ringKrullDim (Xbar.presheaf.stalk y) = 1
    rw [ringKrullDim_stalk_eq_coheight y, hcoht]; rfl
  have : IsNoetherianRing (Xbar.Os y) := (inferInstance : IsNoetherianRing (Xbar.presheaf.stalk y))
  have : IsIntegrallyClosed (Xbar.Os y) := hnorm y
  have : IsDiscreteValuationRing (Xbar.Os y) :=
    isDVR_of_isIntegrallyClosed_ringKrullDim_eq_one hkr_y
  change (ρXbar.stalkMap y).hom.FormallySmooth
  let K₀ : Type := Γ(Sp K, ⊤)
  let eK : K₀ ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let : Field K₀ := (eK.toMulEquiv.isField (Field.toIsField K)).toField
  have : CharZero K₀ := eK.toRingHom.charZero
  let K' : Type := ↑((Sp K).presheaf.stalk (ρXbar y))
  let : Algebra K₀ K' := (Sp K).presheaf.algebra_section_stalk ⟨ρXbar y, Set.mem_univ _⟩
  let p0 : Ideal K₀ := ((isAffineOpen_top (Sp K)).primeIdealOf ⟨ρXbar y, Set.mem_univ _⟩).asIdeal
  have hK'_loc0 : IsLocalization.AtPrime K' p0 :=
    (isAffineOpen_top (Sp K)).isLocalization_stalk ⟨ρXbar y, Set.mem_univ _⟩
  have hK₀_bot : p0 = ⊥ :=
    (Ideal.eq_bot_or_top p0).resolve_right
      ((isAffineOpen_top (Sp K)).primeIdealOf ⟨ρXbar y, Set.mem_univ _⟩).isPrime.ne_top
  have hmem_eq : (nonZeroDivisors K₀) = p0.primeCompl := by
    ext x
    simp only [mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_primeCompl_iff, hK₀_bot, Ideal.mem_bot]
  have : IsLocalization (nonZeroDivisors K₀) K' :=
    { map_units := fun s => by
        have hs : (s : K₀) ∈ p0.primeCompl := hmem_eq ▸ s.2
        exact IsLocalization.map_units K' ⟨s.1, hs⟩
      surj := fun z => by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj p0.primeCompl z
        exact ⟨⟨a, ⟨b, hmem_eq.symm ▸ hb⟩⟩, h⟩
      exists_of_eq := fun {a b} h => by
        obtain ⟨⟨c, hc⟩, hcc⟩ := IsLocalization.exists_of_eq (M := p0.primeCompl) h
        exact ⟨⟨c, hmem_eq ▸ hc⟩, hcc⟩ }
  have : Algebra.EssFiniteType K₀ K' :=
    Algebra.EssFiniteType.of_isLocalization (S := K') (nonZeroDivisors K₀)
  have : Algebra.FormallyUnramified K₀ K' :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors K₀)
  let φK₀A : K₀ →+* ↑(Xbar.presheaf.stalk y) :=
    ((ρXbar.stalkMap y).hom.comp ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom).comp eK.toRingHom
  let : Algebra K₀ ↑(Xbar.presheaf.stalk y) := φK₀A.toAlgebra
  let : Algebra K' ↑(Xbar.presheaf.stalk y) := (ρXbar.stalkMap y).hom.toAlgebra
  have : IsScalarTower K₀ K' ↑(Xbar.presheaf.stalk y) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change φK₀A c = (ρXbar.stalkMap y).hom (algebraMap K₀ K' c)
      have hcomp : (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          (Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom).comp eK.toRingHom =
          algebraMap K₀ K' := by
        ext a
        change ((Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (eK.toRingHom a)) =
          ((Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom a
        congr 1
        exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm_apply_apply a
      exact congrArg (ρXbar.stalkMap y).hom (RingHom.congr_fun hcomp c)
  have hft_K0 : Algebra.EssFiniteType K₀ ↑(Xbar.presheaf.stalk y) := by
    have h1 : (ρXbar.stalkMap y).hom.EssFiniteType := LocallyOfFiniteType.stalkMap ρXbar y
    have h2a : ((Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom.EssFiniteType := by
      have heq : ((Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom = algebraMap K₀ K' := by
        ext a; rfl
      rw [heq]
      exact (RingHom.essFiniteType_algebraMap (R := K₀) (S := K')).mpr inferInstance
    have h2b : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.EssFiniteType :=
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective).essFiniteType
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom.EssFiniteType :=
      RingHom.EssFiniteType.comp h2b h2a
    have h3 : ((ρXbar.stalkMap y).hom.comp ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Sp K).presheaf.germ ⊤ (ρXbar y) (by simp)).hom).EssFiniteType :=
      RingHom.EssFiniteType.comp h2 h1
    have h4 : eK.toRingHom.EssFiniteType :=
      (RingHom.FiniteType.of_surjective _ eK.surjective).essFiniteType
    exact RingHom.EssFiniteType.comp h4 h3
  have : Algebra.EssFiniteType K₀ ↑(Xbar.presheaf.stalk y) := hft_K0
  have : IsDiscreteValuationRing (Xbar.presheaf.stalk y) := ‹IsDiscreteValuationRing (Xbar.Os y)›
  have hfs_K0 : Algebra.FormallySmooth K₀ ↑(Xbar.presheaf.stalk y) :=
    formallySmooth_of_isDVR_of_essFiniteType
  have hfs_K' : Algebra.FormallySmooth K' ↑(Xbar.presheaf.stalk y) :=
    Algebra.FormallySmooth.of_restrictScalars (R := K₀) (A := K') (B := ↑(Xbar.presheaf.stalk y))
  exact RingHom.formallySmooth_algebraMap.mpr hfs_K'

/-- In a 2-dimensional locally Noetherian integral scheme `Xbar`, every closed subset containing
no height-1 points is finite (in particular, both the singular locus and the indeterminacy locus
are finite). -/
private theorem finite_of_isClosed_forall_height_ne_one {K : Type} [Field K]
    {Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar]
    (ρXbar : Xbar ⟶ Sp K) [IsProjective ρXbar]
    (hdimXbar : topologicalKrullDim Xbar = 2)
    {Z : Set Xbar} (hZ : IsClosed Z) (hno1 : ∀ y ∈ Z, Order.height y ≠ 1) :
    Z.Finite := by
  have := IsProjective.isQuasiProjective ρXbar
  have := IsProjective.isProper ρXbar
  have := IsQuasiProjective.locallyOfFiniteType ρXbar
  have := LocallyOfFiniteType.isLocallyNoetherian ρXbar
  have : CompactSpace Xbar := QuasiCompact.compactSpace_of_compactSpace ρXbar
  have hht_one_of_nonmin : ∀ y : Xbar, y ≠ genericPoint Xbar → ¬ IsMin y → Order.height y = 1 := by
    intro y hy_gen hy_nmin
    have hlt_gen : y < genericPoint Xbar := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes y, fun hrev =>
        hy_gen ((show y ⤳ genericPoint Xbar from hrev).antisymm
          (show genericPoint Xbar ⤳ y from genericPoint_specializes y)).eq⟩
    obtain ⟨x, hxy⟩ := not_isMin_iff.mp hy_nmin
    have hx_min : IsMin x := fun z hzx => by
      by_contra hne
      have hzx_lt : z < x := lt_iff_le_not_ge.mpr ⟨hzx, hne⟩
      let ser : LTSeries Xbar :=
        { length := 3
          toFun := ![z, x, y, genericPoint Xbar]
          step := fun i => by fin_cases i <;> assumption }
      have hle : (ser.length : WithBot ℕ∞) ≤ Order.krullDim Xbar :=
        le_iSup (fun s : LTSeries Xbar => (s.length : WithBot ℕ∞)) ser
      have hlen : ser.length = 3 := rfl
      rw [hlen, (Scheme.topologicalKrullDim_eq Xbar).symm.trans hdimXbar] at hle
      exact absurd hle (by decide)
    have hx0 : Order.height x = 0 := Order.height_eq_zero.mpr hx_min
    have hge1 : (1 : ℕ∞) ≤ Order.height y := by
      have hstep := Order.height_add_one_le hxy
      rw [hx0, zero_add] at hstep
      exact hstep
    have hle1 : Order.height y ≤ 1 := by
      have h1 : Order.height y = ⨆ z : Xbar, ⨆ (_ : z < y), (Order.height z + 1) :=
        Order.height_eq_iSup_lt_height y
      rw [h1]
      refine iSup_le fun z => iSup_le fun hzy => ?_
      have hz_min : IsMin z := fun w hwz => by
        by_contra hne
        have hwz_lt : w < z := lt_iff_le_not_ge.mpr ⟨hwz, hne⟩
        let ser : LTSeries Xbar :=
          { length := 3
            toFun := ![w, z, y, genericPoint Xbar]
            step := fun i => by fin_cases i <;> assumption }
        have hle : (ser.length : WithBot ℕ∞) ≤ Order.krullDim Xbar :=
          le_iSup (fun s : LTSeries Xbar => (s.length : WithBot ℕ∞)) ser
        have hlen : ser.length = 3 := rfl
        rw [hlen, (Scheme.topologicalKrullDim_eq Xbar).symm.trans hdimXbar] at hle
        exact absurd hle (by decide)
      rw [Order.height_eq_zero.mpr hz_min, zero_add]
    exact le_antisymm hle1 hge1
  have hgen_not_Z : genericPoint Xbar ∉ Z := by
    intro hgen_Z
    have hZ_univ : Z = Set.univ := by
      rw [← hZ.closure_eq]
      exact Subset.antisymm (Set.subset_univ _)
        (by rw [← (genericPoint_spec Xbar)]; exact closure_mono (Set.singleton_subset_iff.mpr hgen_Z))
    have hdim : Order.krullDim Xbar = 2 := (Scheme.topologicalKrullDim_eq Xbar).symm.trans hdimXbar
    have hex1 : ∃ y : Xbar, y ≠ genericPoint Xbar ∧ ¬ IsMin y := by
      by_contra hall
      push Not at hall
      have hle1 : Order.krullDim Xbar ≤ 1 := Order.krullDim_le_one_iff.mpr fun y => by
        by_cases hy : y = genericPoint Xbar
        · refine Or.inr fun z _ => ?_
          rw [hy]
          exact genericPoint_specializes z
        · exact Or.inl (hall y hy)
      rw [hdim] at hle1
      exact absurd hle1 (by decide)
    obtain ⟨y, hy_ne, hy_nmin⟩ := hex1
    exact hno1 y (by rw [hZ_univ]; trivial) (hht_one_of_nonmin y hy_ne hy_nmin)
  by_contra hinf
  have hns : NoetherianSpace Xbar := by
    rw [noetherianSpace_iff_opens]
    intro W
    have hcov : (Set.univ : Set Xbar) ⊆ ⋃ U : Xbar.Opens, ⋃ (_ : U ∈ Xbar.affineOpens), (U : Set Xbar) :=
      fun x _ => by
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
          Xbar.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
        exact Set.mem_iUnion₂.mpr ⟨U, hU, hxU⟩
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_univ.elim_finite_subcover_image
      (fun (U : Xbar.Opens) (hU : U ∈ Xbar.affineOpens) => U.isOpen) hcov
    have hW_eq : (W : Set Xbar) = ⋃ U ∈ F, (W : Set Xbar) ∩ (U : Set Xbar) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        have hxc := hF_cov (Set.mem_univ x)
        simp only [Set.mem_iUnion] at hxc
        obtain ⟨U, hUF, hxU⟩ := hxc
        exact ⟨U, hUF, hx, hxU⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    change IsCompact (W : Set Xbar)
    rw [hW_eq]
    refine hF_fin.isCompact_biUnion fun U hUF => ?_
    have hU_aff : IsAffineOpen U := hF_sub hUF
    have : IsNoetherianRing Γ(Xbar, U) :=
      IsLocallyNoetherian.component_noetherian (⟨U, hU_aff⟩ : Xbar.affineOpens)
    have : NoetherianSpace (PrimeSpectrum Γ(Xbar, U)) := inferInstance
    have : NoetherianSpace U.toScheme :=
      (noetherianSpace_iff_of_homeomorph hU_aff.isoSpec.hom.homeomorph).mpr inferInstance
    have hsub : (W : Set Xbar) ∩ (U : Set Xbar) = (⇑U.ι) '' ((⇑U.ι) ⁻¹' (W : Set Xbar)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨hxW, hxU⟩ => ⟨⟨x, hxU⟩, hxW, rfl⟩, fun ⟨a, haW, ha_eq⟩ => ⟨ha_eq ▸ haW, ha_eq ▸ a.2⟩⟩
    rw [hsub]
    exact (NoetherianSpace.isCompact ((⇑U.ι) ⁻¹' (W : Set Xbar))).image U.ι.continuous
  obtain ⟨S, hSf, hScl, hSirr, hZeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hex_C : ∃ C ∈ S, C.Infinite := by
    by_contra hall
    push Not at hall
    apply hinf
    rw [hZeq, Set.sUnion_eq_biUnion]
    exact hSf.biUnion fun C hC => hall C hC
  obtain ⟨C, hCS, hC_inf⟩ := hex_C
  have hC_cl : IsClosed C := hScl C hCS
  have hC_irr : IsIrreducible C := hSirr C hCS
  let η : Xbar := hC_irr.genericPoint
  have hη_gen : IsGenericPoint η C := hC_irr.isGenericPoint_genericPoint hC_cl
  have hη_Z : η ∈ Z := by
    rw [hZeq]
    exact Set.mem_sUnion.mpr ⟨C, hCS, hη_gen.mem⟩
  have hη_ne_gen : η ≠ genericPoint Xbar := fun heq => hgen_not_Z (heq ▸ hη_Z)
  have hη_nmin : ¬ IsMin η := by
    intro hmin
    have hsub : C ⊆ ({η} : Set Xbar) := fun x hx => by
      have hspec : η ⤳ x := hη_gen.specializes hx
      have hle : η ≤ x := hmin hspec
      exact Set.mem_singleton_iff.mpr ((Specializes.antisymm (show x ⤳ η from hle) hspec).eq)
    exact hC_inf (Set.Finite.subset (Set.finite_singleton η) hsub)
  exact hno1 η hη_Z (hht_one_of_nonmin η hη_ne_gen hη_nmin)

/-- Every point of a finite closed subset of a 2-dimensional locally Noetherian integral scheme
avoiding the generic point and all height-1 points is a closed point. -/
private theorem isClosed_singleton_of_mem_finite_bad {K : Type} [Field K]
    {Xbar : Scheme.{0}} [AlgebraicGeometry.IsIntegral Xbar]
    (ρXbar : Xbar ⟶ Sp K) [IsProjective ρXbar]
    (hdimXbar : topologicalKrullDim Xbar = 2)
    {y : Xbar} (hy_gen : y ≠ genericPoint Xbar) (hy1 : Order.height y ≠ 1) :
    IsClosed ({y} : Set Xbar) := by
  have hy_min : IsMin y := by
    by_contra hnm
    have hlt_gen : y < genericPoint Xbar := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes y, fun hrev =>
        hy_gen ((show y ⤳ genericPoint Xbar from hrev).antisymm
          (show genericPoint Xbar ⤳ y from genericPoint_specializes y)).eq⟩
    obtain ⟨x, hxy⟩ := not_isMin_iff.mp hnm
    have hx_min : IsMin x := fun z hzx => by
      by_contra hne
      have hzx_lt : z < x := lt_iff_le_not_ge.mpr ⟨hzx, hne⟩
      let ser : LTSeries Xbar :=
        { length := 3, toFun := ![z, x, y, genericPoint Xbar],
          step := fun i => by fin_cases i <;> assumption }
      have hle : (ser.length : WithBot ℕ∞) ≤ Order.krullDim Xbar :=
        le_iSup (fun s : LTSeries Xbar => (s.length : WithBot ℕ∞)) ser
      have hlen : ser.length = 3 := rfl
      rw [hlen, (Scheme.topologicalKrullDim_eq Xbar).symm.trans hdimXbar] at hle
      exact absurd hle (by decide)
    have hge1 : (1 : ℕ∞) ≤ Order.height y := by
      have hstep := Order.height_add_one_le hxy
      rw [Order.height_eq_zero.mpr hx_min, zero_add] at hstep
      exact hstep
    have hle1 : Order.height y ≤ 1 := by
      rw [Order.height_eq_iSup_lt_height y]
      refine iSup_le fun z => iSup_le fun hzy => ?_
      have hz_min : IsMin z := fun w hwz => by
        by_contra hne
        have hwz_lt : w < z := lt_iff_le_not_ge.mpr ⟨hwz, hne⟩
        let ser : LTSeries Xbar :=
          { length := 3, toFun := ![w, z, y, genericPoint Xbar],
            step := fun i => by fin_cases i <;> assumption }
        have hle : (ser.length : WithBot ℕ∞) ≤ Order.krullDim Xbar :=
          le_iSup (fun s : LTSeries Xbar => (s.length : WithBot ℕ∞)) ser
        have hlen : ser.length = 3 := rfl
        rw [hlen, (Scheme.topologicalKrullDim_eq Xbar).symm.trans hdimXbar] at hle
        exact absurd hle (by decide)
      rw [Order.height_eq_zero.mpr hz_min, zero_add]
    exact hy1 (le_antisymm hle1 hge1)
  have hcl_sub : closure ({y} : Set Xbar) ⊆ {y} := fun x hx => by
    have hyx : y ⤳ x := specializes_iff_mem_closure.mpr hx
    exact Set.mem_singleton_iff.mpr ((show x ⤳ y from hy_min hyx).antisymm hyx).eq
  exact (closure_eq_iff_isClosed (s := {y})).mp (Subset.antisymm hcl_sub subset_closure)

-- For a closed point `y` of an integral quasi-projective scheme `X` over a char-0 field `K`,
-- there are only finitely many morphisms `Sp L ⟶ X` over `Sp K` sending the unique point of `Sp L`
-- to `y`.
set_option backward.isDefEq.respectTransparency false in
private theorem finite_morphisms_to_closed_point {K L : Type} [Field K] [CharZero K] [Field L]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π]
    (e : Sp L ⟶ Sp K) {y : X} (hy : IsClosed ({y} : Set X)) :
    ({Q : Sp L ⟶ X | Q (Classical.ofNonempty : Sp L) = y ∧ Q ≫ π = e}).Finite := by
  let zL : Sp L := Classical.ofNonempty
  have := IsQuasiProjective.locallyOfFiniteType π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let U' : X.Opens := U
  have hU' : IsAffineOpen U' := hU
  have hyU' : y ∈ U' := hyU
  let A := Γ(X, U')
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian (⟨U', hU'⟩ : X.affineOpens)
  let yU' : U'.toScheme := ⟨y, hyU'⟩
  let p : PrimeSpectrum A := hU'.isoSpec.hom yU'
  have hp_max : p.asIdeal.IsMaximal := by
    have hcl_U : IsClosed ({yU'} : Set U'.toScheme) := by
      have hpre : (Subtype.val : U'.toScheme → X) ⁻¹' ({y} : Set X) = {yU'} := by
        ext ⟨z, hz⟩
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      exact hpre ▸ hy.preimage continuous_subtype_val
    have hp_cl : IsClosed ({p} : Set (PrimeSpectrum A)) := by
      have h1 : IsClosed ((⇑hU'.isoSpec.hom) '' ({yU'} : Set U'.toScheme)) :=
        hU'.isoSpec.hom.homeomorph.isClosedMap ({yU'} : Set U'.toScheme) hcl_U
      rwa [Set.image_singleton] at h1
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp_cl
  let κ := A ⧸ p.asIdeal
  have : p.asIdeal.IsMaximal := hp_max
  let : Field κ := Ideal.Quotient.field p.asIdeal
  let π_ring : K →+* A :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ π.appLE ⊤ U' (by simp)).hom
  let π_alg : Algebra K A := π_ring.toAlgebra
  let : Algebra K A := π_alg
  have hft_A_ring : π_ring.FiniteType := by
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective
    have h2 : (π.appLE ⊤ U' (by simp)).hom.FiniteType :=
      LocallyOfFiniteType.finiteType_appLE π (isAffineOpen_top (Sp K)) hU' (by simp)
    exact h2.comp h1
  let κ_ring : K →+* κ := (Ideal.Quotient.mk p.asIdeal).comp π_ring
  let : Algebra K κ :=
    @RingHom.toAlgebra K κ _ Field.toSemifield.toCommSemiring κ_ring
  have : Algebra.FiniteType K κ := by
    have h1 : (Ideal.Quotient.mk p.asIdeal).FiniteType :=
      RingHom.FiniteType.of_surjective (Ideal.Quotient.mk p.asIdeal) Ideal.Quotient.mk_surjective
    exact h1.comp hft_A_ring
  have : @Module.Finite K κ _ _ Algebra.toModule :=
    finite_of_finite_type_of_isJacobsonRing K κ
  have : Algebra.IsIntegral K κ := ⟨fun x => Algebra.IsIntegral.isIntegral x⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K κ
  let Pmin : Polynomial K := minpoly K α
  have hPmin_ne : Pmin ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  let eAlgHom : K →+* L :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ e.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom
  let PminL : Polynomial L := Pmin.map eAlgHom
  have hPminL_ne : PminL ≠ 0 := Polynomial.map_ne_zero hPmin_ne
  let e_alg : Algebra K L :=
    @RingHom.toAlgebra K L _ Field.toSemifield.toCommSemiring eAlgHom
  let : Algebra K L := e_alg
  let liftU (Q : Sp L ⟶ X) (hQ : Q zL = y) : Sp L ⟶ U'.toScheme :=
    IsOpenImmersion.lift U'.ι Q (by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨y, hyU'⟩, by rw [Subsingleton.elim w zL]; exact hQ.symm⟩)
  let evalA (Q : Sp L ⟶ X) (hQ : Q zL = y) : A →+* L :=
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (liftU Q hQ ≫ hU'.isoSpec.hom).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom
  have hliftU_fac : ∀ (Q : Sp L ⟶ X) (hQ : Q zL = y), liftU Q hQ ≫ U'.ι = Q := fun Q hQ =>
    IsOpenImmersion.lift_fac U'.ι Q _
  have hspec_eq : ∀ (Q : Sp L ⟶ X) (hQ : Q zL = y),
      liftU Q hQ ≫ hU'.isoSpec.hom = Spec.map (CommRingCat.ofHom (evalA Q hQ)) := by
    intro Q hQ
    apply ext_of_isAffine
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (evalA Q hQ))
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec.map (CommRingCat.ofHom (evalA Q hQ))).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (liftU Q hQ ≫ hU'.isoSpec.hom).appTop := by
      rw [← hnat]
      change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (liftU Q hQ ≫ hU'.isoSpec.hom).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom) ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of A)).inv).mp h1.symm
  have heval_vanishes : ∀ (Q : Sp L ⟶ X) (hQ : Q zL = y) (a : A),
      a ∈ p.asIdeal → evalA Q hQ a = 0 := by
    intro Q hQ a ha
    have hpt : (Spec.map (CommRingCat.ofHom (evalA Q hQ))) zL = p := by
      rw [← hspec_eq Q hQ, Scheme.Hom.comp_apply]
      have hQU : liftU Q hQ zL = ⟨y, hyU'⟩ := by
        apply Subtype.ext
        change (liftU Q hQ ≫ U'.ι) zL = y
        rw [hliftU_fac Q hQ]; exact hQ
      change hU'.isoSpec.hom (liftU Q hQ zL) = p
      rw [hQU]
    let zL_L : PrimeSpectrum L := ⟨zL.asIdeal, zL.isPrime⟩
    have hmem : evalA Q hQ a ∈ (⊥ : Ideal L) := by
      have hpeq : PrimeSpectrum.comap (evalA Q hQ) zL_L = p := hpt
      have ha' : evalA Q hQ a ∈ zL_L.asIdeal := by
        change a ∈ (PrimeSpectrum.comap (evalA Q hQ) zL_L).asIdeal
        rw [hpeq]; exact ha
      have hzL_bot : zL_L.asIdeal = (⊥ : Ideal L) :=
        (Ideal.eq_bot_or_top zL_L.asIdeal).resolve_right zL_L.isPrime.ne_top
      rw [hzL_bot] at ha'
      exact ha'
    exact Ideal.mem_bot.mp hmem
  have hle_π : U' ≤ π ⁻¹ᵁ ⊤ := fun _ _ => Set.mem_univ _
  have heval_comp : ∀ (Q : Sp L ⟶ X) (hQ : Q zL = y) (hQπ : Q ≫ π = e),
      (evalA Q hQ).comp (π.appLE ⊤ U' hle_π).hom =
        eAlgHom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toRingHom := by
    intro Q hQ hQπ
    have hK_id : Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom = 𝟙 (Spec Γ(Sp K, ⊤)) := by
      rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
    have hnat_U : U'.toSpecΓ ≫ Spec.map (π.appLE ⊤ U' hle_π) =
        π.resLE ⊤ U' hle_π ≫ (⊤ : (Sp K).Opens).toSpecΓ :=
      Scheme.Opens.toSpecΓ_SpecMap_appLE π ⊤ U' hle_π
    have htop : (⊤ : (Sp K).Opens).ι ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom =
        (⊤ : (Sp K).Opens).toSpecΓ := by
      have h1 := (⊤ : (Sp K).Opens).toSpecΓ_SpecMap_presheaf_map_top
      have hmap_id : (Sp K).presheaf.map (homOfLE (le_top : (⊤ : (Sp K).Opens) ≤ ⊤)).op =
          𝟙 ((Sp K).presheaf.obj (Opposite.op ⊤)) := by
        rw [Subsingleton.elim (homOfLE (le_top : (⊤ : (Sp K).Opens) ≤ ⊤)).op (𝟙 (Opposite.op ⊤))]
        exact (Sp K).presheaf.map_id _
      rw [hmap_id, Spec.map_id, Category.comp_id] at h1
      rw [h1]
      exact congrArg ((⊤ : (Sp K).Opens).ι ≫ ·) (Scheme.isoSpec_Spec_hom (CommRingCat.of K)).symm
    have hQ_π : liftU Q hQ ≫ π.resLE ⊤ U' hle_π ≫ (⊤ : (Sp K).Opens).ι = e := by
      rw [π.resLE_comp_ι hle_π, ← Category.assoc, hliftU_fac Q hQ, hQπ]
    let f_comp : Γ(Sp K, ⊤) →+* L := (evalA Q hQ).comp (π.appLE ⊤ U' hle_π).hom
    have hSpecL : Spec.map (CommRingCat.ofHom f_comp) =
        e ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
      have hcomp_mor : CommRingCat.ofHom f_comp =
          π.appLE ⊤ U' hle_π ≫ CommRingCat.ofHom (evalA Q hQ) := by ext x; rfl
      have hU'_spec : hU'.isoSpec.hom = U'.toSpecΓ := by
        rw [← cancel_mono hU'.isoSpec.inv, hU'.toSpecΓ_isoSpec_inv, Iso.hom_inv_id]
      rw [hcomp_mor, Spec.map_comp, ← hspec_eq Q hQ, hU'_spec, Category.assoc, hnat_U,
        ← Category.assoc, ← htop]
      simpa only [Category.assoc] using
        congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom) hQ_π
    have hSpecR : Spec.map (CommRingCat.ofHom eAlgHom) =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom ≫ Spec.map (e.appTop) ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
      dsimp only [eAlgHom]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
    have hMid : Spec.map (CommRingCat.ofHom eAlgHom) ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom =
        e ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
      rw [hSpecR, Category.assoc, Category.assoc, hK_id, Category.comp_id]
      have hnat_e_inv := Scheme.isoSpec_inv_naturality e
      rw [Scheme.isoSpec_Spec_inv, Scheme.isoSpec_Spec_inv] at hnat_e_inv
      have he' : (Spec.map (e.appTop) : Spec Γ(Sp L, ⊤) ⟶ Spec Γ(Sp K, ⊤)) =
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
            e ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
        calc (Spec.map (e.appTop) : Spec Γ(Sp L, ⊤) ⟶ Spec Γ(Sp K, ⊤))
            = (Spec.map (e.appTop) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv) ≫
                Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
              rw [Category.assoc, hK_id, Category.comp_id]
          _ = Spec.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
                e ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
              rw [hnat_e_inv, Category.assoc]
      have hL_hom : Spec.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv = 𝟙 (Sp L) := by
        rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      rw [he', ← Category.assoc, ← Category.assoc, hL_hom, Category.id_comp]
    have hSpecEq :
        Spec.map (CommRingCat.ofHom f_comp) =
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom eAlgHom) := by
      rw [Spec.map_comp]
      exact hSpecL.trans hMid.symm
    ext x
    have hnat1 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f_comp)
    have hnat2 := Scheme.ΓSpecIso_inv_naturality
      ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom eAlgHom)
    have hEq : CommRingCat.ofHom f_comp =
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom eAlgHom := by
      have ha : CommRingCat.ofHom f_comp ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom eAlgHom) ≫
            (Scheme.ΓSpecIso (CommRingCat.of L)).inv := by
        rw [hnat1, hnat2, hSpecEq]
        rfl
      exact (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of L)).inv).mp ha
    exact congrArg (fun g : Γ(Sp K, ⊤) ⟶ CommRingCat.of L => g.hom x) hEq
  -- Now lift `evalA Q hQ` to `κ = A ⧸ p.asIdeal` and inject into `PminL.roots.toFinset`!
  let evalK (Q : Sp L ⟶ X) (hQ : Q zL = y) : κ →+* L :=
    Ideal.Quotient.lift p.asIdeal (evalA Q hQ) (heval_vanishes Q hQ)
  have hevalK_comp : ∀ (Q : Sp L ⟶ X) (hQ : Q zL = y) (hQπ : Q ≫ π = e) (c : K),
      evalK Q hQ (Ideal.Quotient.mk p.asIdeal (algebraMap K A c)) = eAlgHom c := by
    intro Q hQ hQπ c
    let eK_γ : Γ(Sp K, ⊤) ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    rw [show evalK Q hQ (Ideal.Quotient.mk p.asIdeal (algebraMap K A c)) =
        evalA Q hQ (algebraMap K A c) from
      Ideal.Quotient.lift_mk p.asIdeal (evalA Q hQ) (heval_vanishes Q hQ)]
    change evalA Q hQ ((π.appLE ⊤ U' hle_π).hom (eK_γ.symm c)) = eAlgHom c
    simpa [eK_γ] using RingHom.congr_fun (heval_comp Q hQ hQπ) (eK_γ.symm c)
  have hevalK_root : ∀ (Q : Sp L ⟶ X) (hQ : Q zL = y) (hQπ : Q ≫ π = e),
      Polynomial.eval₂ eAlgHom (evalK Q hQ α) Pmin = 0 := by
    intro Q hQ hQπ
    let φK : κ →ₐ[K] L :=
      { toRingHom := evalK Q hQ
        commutes' := fun c => hevalK_comp Q hQ hQπ c }
    have h0 : Polynomial.aeval α Pmin = 0 := minpoly.aeval K α
    have hcomp : φK.toRingHom.comp (Polynomial.aeval α).toRingHom =
        (Polynomial.aeval (φK α)).toRingHom.comp (Polynomial.mapRingHom eAlgHom) := by
      ext r <;> simp; rfl
    have h2 : Polynomial.eval₂ eAlgHom (φK α) Pmin = φK (Polynomial.aeval α Pmin) := by
      have hmap : Polynomial.eval₂ eAlgHom (φK α) Pmin =
          (Polynomial.aeval (φK α)).toRingHom (Polynomial.mapRingHom eAlgHom Pmin) := by
        rw [Polynomial.coe_mapRingHom]
        exact (Polynomial.eval_map eAlgHom (φK α)).symm
      rw [hmap]
      exact (RingHom.congr_fun hcomp Pmin).symm
    change Polynomial.eval₂ eAlgHom (φK α) Pmin = 0
    rw [h2, h0, map_zero]
  have heval_inj : ∀ {Q₁ Q₂ : Sp L ⟶ X} (hQ₁ : Q₁ zL = y) (hQ₂ : Q₂ zL = y)
      (hπ₁ : Q₁ ≫ π = e) (hπ₂ : Q₂ ≫ π = e),
      evalK Q₁ hQ₁ α = evalK Q₂ hQ₂ α → Q₁ = Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂ hπ₁ hπ₂ hαeq
    have hK_eq : evalK Q₁ hQ₁ = evalK Q₂ hQ₂ := by
      have hsub : (⊤ : IntermediateField K κ) = IntermediateField.adjoin K {α} := hα.symm
      apply RingHom.ext
      intro x
      have hx : x ∈ IntermediateField.adjoin K ({α} : Set κ) := hsub ▸ IntermediateField.mem_top
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact hαeq
      | algebraMap c =>
        exact (hevalK_comp Q₁ hQ₁ hπ₁ c).trans (hevalK_comp Q₂ hQ₂ hπ₂ c).symm
      | add a b _ _ ha hb =>
        rw [map_add, map_add, ha, hb]
      | inv a _ ha =>
        rw [map_inv₀, map_inv₀, ha]
      | mul a b _ _ ha hb =>
        rw [map_mul, map_mul, ha, hb]
    have hA_eq : evalA Q₁ hQ₁ = evalA Q₂ hQ₂ := by
      ext a
      rw [show evalA Q₁ hQ₁ a = evalK Q₁ hQ₁ (Ideal.Quotient.mk p.asIdeal a) from
          (Ideal.Quotient.lift_mk p.asIdeal (evalA Q₁ hQ₁) (heval_vanishes Q₁ hQ₁)).symm,
        show evalA Q₂ hQ₂ a = evalK Q₂ hQ₂ (Ideal.Quotient.mk p.asIdeal a) from
          (Ideal.Quotient.lift_mk p.asIdeal (evalA Q₂ hQ₂) (heval_vanishes Q₂ hQ₂)).symm]
      exact RingHom.congr_fun hK_eq (Ideal.Quotient.mk p.asIdeal a)
    have hU_eq : liftU Q₁ hQ₁ = liftU Q₂ hQ₂ := by
      rw [← cancel_mono hU'.isoSpec.hom, hspec_eq Q₁ hQ₁, hspec_eq Q₂ hQ₂, hA_eq]
    rw [← hliftU_fac Q₁ hQ₁, ← hliftU_fac Q₂ hQ₂, hU_eq]
  let toRoot : {Q : Sp L ⟶ X | Q zL = y ∧ Q ≫ π = e} → L := fun ⟨Q, hQ, hQπ⟩ =>
    evalK Q hQ α
  have htoRoot_inj : Function.Injective toRoot := by
    rintro ⟨Q₁, hQ₁, hπ₁⟩ ⟨Q₂, hQ₂, hπ₂⟩ heq
    exact Subtype.ext (heval_inj hQ₁ hQ₂ hπ₁ hπ₂ heq)
  have hfin_img : (Set.range toRoot).Finite := by
    have hsub : Set.range toRoot ⊆ (PminL.roots.toFinset : Set L) := by
      rintro _ ⟨q, rfl⟩
      rcases q with ⟨Q, hQ, hQπ⟩
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPminL_ne).mpr (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map]
        exact hevalK_root Q hQ hQπ)))
    exact (Finset.finite_toSet (PminL.roots.toFinset)).subset hsub
  have : Finite (Set.range toRoot) := hfin_img.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun q : {Q : Sp L ⟶ X | Q zL = y ∧ Q ≫ π = e} => (⟨toRoot q, ⟨q, rfl⟩⟩ : Set.range toRoot))
    (fun a b hab => htoRoot_inj (congrArg Subtype.val hab)))

/-- Finite field extension descent for `FieldDML`: if `π' : X ⟶ Sp K'` satisfies
`π' ≫ eK = π` for a base-field homomorphism `eK : Sp K' ⟶ Sp K` and `f : X ⟶ X` preserves `π'`
(hence `π`), then `FieldDML π' f hf'` implies `FieldDML π f hf`. -/
theorem fieldDML_of_baseFieldHom {K K' : Type} [Field K] [Field K'] {X : Scheme.{0}}
    (eK : Sp K' ⟶ Sp K) (π : X ⟶ Sp K) (π' : X ⟶ Sp K') (hX : π' ≫ eK = π)
    (f : X ⟶ X) (hf' : f ≫ π' = π') (hf : f ≫ π = π)
    (h : FieldDML π' f hf') : FieldDML π f hf := by
  intro L _ P z Y hY
  let u : (pullback π' (P ≫ π') : Scheme.{0}) ⟶ (pullback π (P ≫ π) : Scheme.{0}) :=
    pullback.lift (pullback.fst π' (P ≫ π')) (pullback.snd π' (P ≫ π'))
      (by rw [← hX, ← Category.assoc, pullback.condition, Category.assoc]; rfl)
  have hu : ∀ n : ℕ,
      Extension.iteratePoint π' f hf' P n ≫ u = Extension.iteratePoint π f hf P n := fun n => by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Extension.iteratePoint, pullback.lift_fst,
        Extension.iteratePoint, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Extension.iteratePoint, pullback.lift_snd,
        Extension.iteratePoint, pullback.lift_snd]
  obtain ⟨p, hp, hper⟩ := h L P z (u ⁻¹' Y) (hY.preimage u.continuous)
  refine ⟨p, hp, ?_⟩
  filter_upwards [hper] with n hn
  have hiff : ∀ m : ℕ, (Extension.iteratePoint π' f hf' P m z ∈ u ⁻¹' Y ↔
      Extension.iteratePoint π f hf P m z ∈ Y) := fun m => by
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hu m]
  exact ⟨fun hm => (hiff n).mp (hn.mp ((hiff (n + p)).mpr hm)),
    fun hm => (hiff (n + p)).mp (hn.mpr ((hiff n).mpr hm))⟩

/-- Every finite morphism `eK : Sp K' ⟶ Sp K` between spectra of fields is projective. -/
theorem isProjective_sp_of_isFinite {K K' : Type} [Field K] [Field K']
    (eK : Sp K' ⟶ Sp K) [IsFinite eK] : IsProjective eK := by
  let _ : Algebra K K' := (Sp.pre eK).toAlgebra
  have hfin_ring : (Sp.pre eK).Finite := by
    have := ‹IsFinite eK›
    rw [← Sp.map_pre eK] at this
    exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (Sp.pre eK))).mp this
  have : Module.Finite K K' := hfin_ring
  obtain ⟨n, b, hb_span⟩ := Module.Finite.exists_fin (R := K) (M := K')
  let m : ℕ := n + 1
  let Idx := {k : Fin m // k ≠ (0 : Fin m)}
  let v : Fin m → K' := Fin.cons 1 b
  have hv0 : v 0 = 1 := rfl
  have hv : PSpace.Unimod v := by
    rw [PSpace.Unimod, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, hv0⟩
  let bIdx : Idx → K' := fun k => v k.1
  let evZ : MvPolynomial Idx (ULift.{0} ℤ) →+* K' :=
    MvPolynomial.eval₂Hom ((Int.castRingHom K').comp (ULift.ringEquiv (R := ℤ)).toRingHom) bIdx
  have hterm : eK ≫ terminal.from (Sp K) =
      Spec.map (CommRingCat.ofHom evZ) ≫
        terminal.from (Spec (CommRingCat.of (MvPolynomial Idx (ULift.{0} ℤ)))) :=
    Subsingleton.elim _ _
  let pt : Sp K' ⟶ 𝔸(Idx; Sp K) :=
    pullback.lift eK (Spec.map (CommRingCat.ofHom evZ)) hterm
  have hpt_fst : pt ≫ (𝔸(Idx; Sp K) ↘ Sp K) = eK := pullback.lift_fst _ _ _
  let ev : Γ(𝔸(Idx; Sp K), ⊤) →+* K' :=
    ((Scheme.ΓSpecIso (CommRingCat.of K')).hom.hom).comp pt.appTop.hom
  have hev_coord : ∀ k : Idx, ev (AffineSpace.coord (Sp K) k) = v k.1 := fun k => by
    have hpt_snd : pt ≫ pullback.snd (terminal.from (Sp K))
        (terminal.from (Spec (CommRingCat.of (MvPolynomial Idx (ULift.{0} ℤ))))) =
        Spec.map (CommRingCat.ofHom evZ) := pullback.lift_snd _ _ _
    have hnat := congrArg (fun φ : CommRingCat.of (MvPolynomial Idx (ULift.{0} ℤ)) ⟶ Γ(Sp K', ⊤) =>
        φ.hom (MvPolynomial.X k))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom evZ))
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of K')).inv (evZ (MvPolynomial.X k)) =
        (Spec.map (CommRingCat.ofHom evZ)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial Idx (ULift.{0} ℤ)))).inv (MvPolynomial.X k)) :=
      hnat
    have h2 : (pt ≫ pullback.snd (terminal.from (Sp K))
        (terminal.from (Spec (CommRingCat.of (MvPolynomial Idx (ULift.{0} ℤ)))))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial Idx (ULift.{0} ℤ)))).inv (MvPolynomial.X k)) =
        pt.appTop (AffineSpace.coord (Sp K) k) := rfl
    rw [hpt_snd] at h2
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of K')).hom (pt.appTop (AffineSpace.coord (Sp K) k)) =
        evZ (MvPolynomial.X k) := by
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of K')).hom (h2.symm.trans h1.symm)
      simpa using this
    exact h3.trans (MvPolynomial.eval₂Hom_X' _ bIdx k)
  let φK : Γ(Sp K, ⊤) ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let ι_aff : K →+* Γ(𝔸(Idx; Sp K), ⊤) :=
    ((𝔸(Idx; Sp K) ↘ Sp K).appTop.hom).comp φK.symm.toRingHom
  have hev_ι : ∀ a : K, ev (ι_aff a) = algebraMap K K' a := fun a => by
    change (Scheme.ΓSpecIso (CommRingCat.of K')).hom (pt.appTop (ι_aff a)) = algebraMap K K' a
    dsimp only [ι_aff]
    change (Scheme.ΓSpecIso (CommRingCat.of K')).hom
      (pt.appTop ((𝔸(Idx; Sp K) ↘ Sp K).appTop (φK.symm a))) = algebraMap K K' a
    have hpt_app : pt.appTop ((𝔸(Idx; Sp K) ↘ Sp K).appTop (φK.symm a)) =
        (pt ≫ (𝔸(Idx; Sp K) ↘ Sp K)).appTop (φK.symm a) := rfl
    rw [hpt_app, hpt_fst]
    have hnat := congrArg (fun φ : CommRingCat.of K ⟶ Γ(Sp K', ⊤) => φ.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Sp.pre eK)))
    have hsp : Spec.map (CommRingCat.ofHom (Sp.pre eK)) = eK := Sp.map_pre eK
    rw [hsp] at hnat
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of K')).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K')).inv (Sp.pre eK a)) =
        (Scheme.ΓSpecIso (CommRingCat.of K')).hom (eK.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)) :=
      congrArg (Scheme.ΓSpecIso (CommRingCat.of K')).hom hnat
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of K')).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K')).inv (Sp.pre eK a)) = Sp.pre eK a :=
      congrArg (fun φ => φ (Sp.pre eK a)) (Scheme.ΓSpecIso (CommRingCat.of K')).inv_hom_id
    rw [h3] at h2
    exact h2.symm
  have hev_surj : Function.Surjective ev := by
    intro x
    have hspan : x ∈ Submodule.span K (Set.range b) := by rw [hb_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan
    obtain ⟨c, rfl⟩ := hspan
    refine ⟨∑ i : Fin n, ι_aff (c i) * AffineSpace.coord (Sp K) ⟨i.succ, Fin.succ_ne_zero i⟩, ?_⟩
    rw [map_sum]
    have hCi : ∀ i : Fin n,
        ev (ι_aff (c i) * AffineSpace.coord (Sp K) ⟨i.succ, Fin.succ_ne_zero i⟩) = c i • b i := fun i => by
      rw [map_mul, hev_ι (c i), hev_coord ⟨i.succ, Fin.succ_ne_zero i⟩]
      exact (Algebra.smul_def (c i) (b i)).symm
    simp_rw [hCi]
  have hSpec_cl : IsClosedImmersion (Spec.map (CommRingCat.ofHom ev)) := by
    let R_aff := Γ(𝔸(Idx; Sp K), ⊤)
    let f : Sp K' ⟶ Spec R_aff := Spec.map (CommRingCat.ofHom ev)
    have hcl_emb : Topology.IsClosedEmbedding f := by
      have hind : Topology.IsInducing f := ⟨by
        ext s
        change IsOpen s ↔ ∃ U : Set (Spec R_aff), IsOpen U ∧ f ⁻¹' U = s
        constructor
        · intro hs
          by_cases hne : s.Nonempty
          · obtain ⟨y, hy⟩ := hne
            have hsu : s = Set.univ := by ext z; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim z y ▸ hy⟩
            exact ⟨Set.univ, isOpen_univ, by rw [hsu, Set.preimage_univ]⟩
          · have hse : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            exact ⟨∅, isOpen_empty, by rw [hse, Set.preimage_empty]⟩
        · rintro ⟨U, hU, rfl⟩
          exact f.continuous.isOpen_preimage U hU⟩
      have hinj : Function.Injective f := fun y₁ y₂ _ => Subsingleton.elim y₁ y₂
      have hrange_cl : IsClosed (Set.range f) := by
        have hrange_eq : Set.range f = PrimeSpectrum.zeroLocus (RingHom.ker ev : Set ↑R_aff) := by
          ext p
          let p' : PrimeSpectrum ↑R_aff := p
          change p' ∈ Set.range f ↔ p' ∈ PrimeSpectrum.zeroLocus (RingHom.ker ev : Set ↑R_aff)
          rw [PrimeSpectrum.mem_zeroLocus]
          constructor
          · rintro ⟨y, rfl⟩ r hr
            change ev r ∈ y.asIdeal
            rw [RingHom.mem_ker.mp hr]; exact y.asIdeal.zero_mem
          · intro hp
            have hsurj_ring : Function.Surjective ev := hev_surj
            have hmax_ker : (RingHom.ker ev).IsMaximal := by
              let eQ := RingHom.quotientKerEquivOfSurjective hsurj_ring
              rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
              refine ⟨⟨0, 1, fun h => by
                have h1 : (0 : K') = 1 := by
                  rw [← map_zero eQ, ← map_one eQ]; exact congrArg eQ h
                exact one_ne_zero h1.symm⟩,
                mul_comm, fun {a} ha => ?_⟩
              obtain ⟨b, hb⟩ := eQ.surjective (eQ a)⁻¹
              exact ⟨b, eQ.injective (by rw [map_mul, hb, mul_inv_cancel₀ ((eQ.map_ne_zero_iff).mpr ha), map_one])⟩
            have hbot_prime : Ideal.IsPrime (⊥ : Ideal K') :=
              ⟨fun htop => one_ne_zero ((Ideal.eq_top_iff_one (I := (⊥ : Ideal K'))).mp htop),
               fun hmul => (mul_eq_zero.mp hmul).elim (fun hx => Or.inl (Ideal.mem_bot.mpr hx))
                 (fun hy => Or.inr (Ideal.mem_bot.mpr hy))⟩
            refine ⟨⟨⊥, hbot_prime⟩, ?_⟩
            apply PrimeSpectrum.ext
            have hker_le : RingHom.ker ev ≤ p'.asIdeal := fun r hr => hp hr
            have hp_eq : p'.asIdeal = RingHom.ker ev :=
              (hmax_ker.eq_of_le p'.isPrime.ne_top hker_le).symm
            ext r
            change r ∈ RingHom.ker ev ↔ r ∈ p'.asIdeal
            rw [hp_eq]
        rw [hrange_eq]
        exact PrimeSpectrum.isClosed_zeroLocus _
      exact ⟨⟨hind, hinj⟩, hrange_cl⟩
    have hsurj_stalk : SurjectiveOnStalks f := by
      refine ⟨fun y => ?_⟩
      intro s
      obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (Sp K').presheaf s (x := y)
      have hW_top : W = ⊤ := by
        ext z; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim z y ▸ hW⟩
      subst hW_top
      let eR := Scheme.ΓSpecIso R_aff
      let eK' := Scheme.ΓSpecIso (CommRingCat.of K')
      obtain ⟨p, hp⟩ := hev_surj (eK'.hom t)
      refine ⟨(Spec R_aff).presheaf.germ ⊤ (f y) trivial (eR.inv p), ?_⟩
      have h1 := congrArg (fun φ => φ.hom (eR.inv p)) (Scheme.Hom.germ_stalkMap f ⊤ y trivial)
      dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1
      rw [h1]
      have hnat : CommRingCat.ofHom ev ≫ eK'.inv = eR.inv ≫ f.appTop :=
        Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ev)
      have h2 : f.app ⊤ (eR.inv p) = t := by
        have h3 : (Scheme.ΓSpecIso (CommRingCat.of K')).hom
            ((Scheme.ΓSpecIso (CommRingCat.of K')).inv (ev p)) =
            (Scheme.ΓSpecIso (CommRingCat.of K')).hom (f.app ⊤ (eR.inv p)) :=
          congrArg (fun φ : CommRingCat.of Γ(𝔸(Idx; Sp K), ⊤) ⟶ Γ(Sp K', ⊤) =>
            (Scheme.ΓSpecIso (CommRingCat.of K')).hom (φ.hom p)) hnat
        have h4 : (Scheme.ΓSpecIso (CommRingCat.of K')).hom
            ((Scheme.ΓSpecIso (CommRingCat.of K')).inv (ev p)) = ev p :=
          congrArg (fun φ => φ (ev p)) (Scheme.ΓSpecIso (CommRingCat.of K')).inv_hom_id
        rw [h4, hp] at h3
        exact eK'.commRingCatIsoToRingEquiv.injective h3.symm
      change (Sp K').presheaf.germ (f ⁻¹ᵁ ⊤) y trivial (f.app ⊤ (eR.inv p)) =
        (Sp K').presheaf.germ ⊤ y hW t
      rw [h2]
      congr 1
    exact IsClosedImmersion.mk (toSurjectiveOnStalks := hsurj_stalk) hcl_emb
  let f_aff : Sp K' ⟶ 𝔸(Idx; Sp K) :=
    Spec.map (CommRingCat.ofHom ev) ≫ (Scheme.isoSpec (𝔸(Idx; Sp K))).inv
  have hf_aff_imm : IsImmersion f_aff := by
    dsimp only [f_aff]
    have : IsImmersion (Scheme.isoSpec (𝔸(Idx; Sp K))).inv := inferInstance
    exact IsImmersion.comp (Spec.map (CommRingCat.ofHom ev)) (Scheme.isoSpec (𝔸(Idx; Sp K))).inv
  let j : Sp K' ⟶ Sp K ⨯ PSpace (Fin m) :=
    f_aff ≫ PSpace.ofAffine (Sp K) (0 : Fin m)
  have hj_imm : IsImmersion j :=
    IsImmersion.comp f_aff (PSpace.ofAffine (Sp K) (0 : Fin m))
  have hf_aff_eq_pt : f_aff = pt := by
    have h1 : f_aff ≫ (Scheme.isoSpec (𝔸(Idx; Sp K))).hom = Spec.map (CommRingCat.ofHom ev) := by
      dsimp only [f_aff]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono (Scheme.isoSpec (𝔸(Idx; Sp K))).hom).mp
    rw [h1]
    apply ext_of_isAffine
    ext x
    have hnat : CommRingCat.ofHom ev ≫ (Scheme.ΓSpecIso (CommRingCat.of K')).inv =
        (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).inv ≫ (Spec.map (CommRingCat.ofHom ev)).appTop :=
      Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ev)
    have hpt_app : ∀ r : Γ(𝔸(Idx; Sp K), ⊤), pt.appTop r = (Scheme.ΓSpecIso (CommRingCat.of K')).inv (ev r) := fun r => by
      dsimp only [ev]
      exact ((Scheme.ΓSpecIso (CommRingCat.of K')).commRingCatIsoToRingEquiv.symm_apply_apply (pt.appTop r)).symm
    rw [Scheme.Hom.comp_appTop]
    have hiso : (Scheme.isoSpec (𝔸(Idx; Sp K))).hom.appTop = (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom := by
      simp [Scheme.isoSpec]
    rw [hiso]
    have h5 : ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom ≫ pt.appTop).hom x =
        pt.appTop.hom ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom.hom x : Γ(𝔸(Idx; Sp K), ⊤)) := rfl
    change (Spec.map (CommRingCat.ofHom ev)).appTop.hom x =
      ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom ≫ pt.appTop).hom x
    rw [h5, hpt_app]
    have h6 := congrArg (fun φ : CommRingCat.of Γ(𝔸(Idx; Sp K), ⊤) ⟶ Γ(Sp K', ⊤) =>
        φ.hom ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom.hom x)) hnat
    have h7 : (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).inv.hom
        ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom.hom x) = x :=
      congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom_inv_id
    exact (congrArg (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom ev))).hom h7).symm.trans h6.symm
  have hj_fst : j ≫ prod.fst = eK := by
    dsimp only [j]
    rw [Category.assoc, PSpace.ofAffine_fst, hf_aff_eq_pt, hpt_fst]
  have h1 : prod.lift eK (PSpace.ofVec v hv).hom = j := by
    let fA : Sp K' ⟶ PSpace (Fin m) := j ≫ prod.snd
    have hfA_chart : (⊤ : (Sp K').Opens) ≤ fA ⁻¹ᵁ PSpace.chart (0 : Fin m) := by
      intro z _
      have hmem : PSpace.ofAffine (Sp K) (0 : Fin m) (f_aff z) ∈
          PSpace.relChart (Sp K) (0 : Fin m) := by
        rw [← PSpace.opensRange_ofAffine (Sp K) (0 : Fin m)]
        exact ⟨f_aff z, rfl⟩
      exact hmem
    have hv0_unit : IsUnit (Sp.raw (v 0)) := by
      rw [hv0, map_one]
      exact isUnit_one
    have hfA_coords : PSpace.HasCoords fA (fun i : Fin m => Sp.raw (v i)) := by
      refine PSpace.HasCoords.of_mul_appLE_ratio (f := fA) (0 : Fin m) hfA_chart hv0_unit
        (fun i hi z => ?_)
      let g_of : 𝔸(Idx; Sp K) ⟶ PSpace (Fin m) := PSpace.ofAffine (Sp K) (0 : Fin m) ≫ prod.snd
      have hg_of_le : (⊤ : 𝔸(Idx; Sp K).Opens) ≤ g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) := by
        intro w _
        have hmem : PSpace.ofAffine (Sp K) (0 : Fin m) w ∈ PSpace.relChart (Sp K) (0 : Fin m) := by
          rw [← PSpace.opensRange_ofAffine (Sp K) (0 : Fin m)]
          exact ⟨w, rfl⟩
        exact hmem
      have hrat := PSpace.ofAffine_ratio (Sp K) (0 : Fin m) ⟨i, hi⟩
      have hfA_eq : fA = f_aff ≫ g_of := by
        dsimp only [fA, j, g_of]; simp only [Category.assoc]
      have h1' : g_of.appLE (PSpace.chart (0 : Fin m)) ⊤ hg_of_le (PSpace.ratio (0 : Fin m) i) =
          AffineSpace.coord (Sp K) ⟨i, hi⟩ := hrat
      have hinv_iso : ∀ y : Γ(𝔸(Idx; Sp K), ⊤),
          (Scheme.isoSpec (𝔸(Idx; Sp K))).inv.appTop y =
            (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).inv y := fun y => by
        have hhom : (Scheme.isoSpec (𝔸(Idx; Sp K))).hom.appTop =
            (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom := by simp [Scheme.isoSpec]
        have hcomp : (Scheme.isoSpec (𝔸(Idx; Sp K))).hom.appTop
            ((Scheme.isoSpec (𝔸(Idx; Sp K))).inv.appTop y) = y := by
          have h1 : ((Scheme.isoSpec (𝔸(Idx; Sp K))).hom ≫
              (Scheme.isoSpec (𝔸(Idx; Sp K))).inv).appTop y = y := by
            rw [(Scheme.isoSpec (𝔸(Idx; Sp K))).hom_inv_id]
            exact congrArg (fun φ => φ y) (Scheme.Hom.id_app (X := 𝔸(Idx; Sp K)) (U := ⊤))
          rw [Scheme.Hom.comp_appTop] at h1
          exact h1
        rw [hhom] at hcomp
        have h2 := congrArg (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).inv hcomp
        have h3 : (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).inv
            ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom ((Scheme.isoSpec (𝔸(Idx; Sp K))).inv.appTop y)) =
            (Scheme.isoSpec (𝔸(Idx; Sp K))).inv.appTop y :=
          congrArg (fun φ => φ ((Scheme.isoSpec (𝔸(Idx; Sp K))).inv.appTop y))
            (Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).hom_inv_id
        exact h3.symm.trans h2
      have hfa_coord : f_aff.appTop (AffineSpace.coord (Sp K) ⟨i, hi⟩) =
          (Scheme.ΓSpecIso (CommRingCat.of K')).inv (v i) := by
        have hfa_spec : f_aff.appTop (AffineSpace.coord (Sp K) ⟨i, hi⟩) =
            (Spec.map (CommRingCat.ofHom ev)).appTop
              ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).inv (AffineSpace.coord (Sp K) ⟨i, hi⟩)) := by
          dsimp only [f_aff]
          rw [Scheme.Hom.comp_appTop]
          change (Spec.map (CommRingCat.ofHom ev)).appTop
            ((Scheme.isoSpec (𝔸(Idx; Sp K))).inv.appTop (AffineSpace.coord (Sp K) ⟨i, hi⟩)) = _
          rw [hinv_iso]
        rw [hfa_spec]
        have hsp_ev : ∀ a : Γ(𝔸(Idx; Sp K), ⊤),
            (Spec.map (CommRingCat.ofHom ev)).appTop ((Scheme.ΓSpecIso Γ(𝔸(Idx; Sp K), ⊤)).inv a) =
              (Scheme.ΓSpecIso (CommRingCat.of K')).inv (ev a) := fun a =>
          (congrArg (fun φ => φ a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ev))).symm
        rw [hsp_ev, hev_coord ⟨i, hi⟩]
      have hnat_fa := congrArg
        (fun φ => φ (g_of.appLE (PSpace.chart (0 : Fin m)) ⊤ hg_of_le (PSpace.ratio (0 : Fin m) i)))
        (f_aff.naturality (i := (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤)).op))
      have hgerm_res : ∀ {U V : (Sp K').Opens} (hUV : U ≤ V) (hzU : z ∈ U) (x : Γ(Sp K', V)),
          ((Sp K').germOs U z hzU) ((Sp K').presheaf.map (homOfLE hUV).op x) =
            ((Sp K').germOs V z (hUV hzU)) x := fun hUV hzU x => by
        have h := congrArg (fun φ => φ x)
          ((Sp K').presheaf.germ_res (homOfLE hUV) z hzU)
        exact h
      have hraw_eq : ∀ a : K', ((Sp K').germOs ⊤ z trivial)
          ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) = Sp.raw a z := fun a => by
        rw [Sp.raw, RingHom.pi_apply]
        let f_pt : Sp ((Sp K').Os z) ⟶ Sp K' := ((Sp K').ptOs z).hom
        have hsp_pt : Sp.map ((Sp K').ptOs z).toRingHom = f_pt :=
          Sp.map_pre f_pt
        have hnat_pt : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv (((Sp K').ptOs z).toRingHom a) =
            f_pt.appTop ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) := by
          have h := congrArg (fun φ : CommRingCat.of K' ⟶ Γ(Sp ((Sp K').Os z), ⊤) => φ.hom a)
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ((Sp K').ptOs z).toRingHom))
          change (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv (((Sp K').ptOs z).toRingHom a) =
            (Sp.map ((Sp K').ptOs z).toRingHom).appTop ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) at h
          rwa [hsp_pt] at h
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom
            (f_pt.appTop ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a)) =
            ((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) := by
          have hf := congrArg (fun φ : Γ(Sp K', ⊤) ⟶ Γ(Spec (CommRingCat.of ((Sp K').Os z)), ⊤) =>
              ((Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom).hom
                (φ.hom ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a)))
            (Scheme.fromSpecStalk_appTop (X := Sp K') (x := z))
          have hinv : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom
              ((Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv
                (((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a))) =
              ((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) :=
            congrArg (fun φ => φ (((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a)))
              (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv_hom_id
          exact hf.trans hinv
        have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom hnat_pt
        have h3 : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom
            ((Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv (((Sp K').ptOs z).toRingHom a)) =
            ((Sp K').ptOs z).toRingHom a :=
          congrArg (fun φ => φ (((Sp K').ptOs z).toRingHom a))
            (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv_hom_id
        rw [h3] at h2
        exact h1.symm.trans h2.symm
      have hraw_eq : ∀ a : K', ((Sp K').germOs ⊤ z trivial)
          ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) = Sp.raw a z := fun a => by
        rw [Sp.raw, RingHom.pi_apply]
        let f_pt : Sp ((Sp K').Os z) ⟶ Sp K' := ((Sp K').ptOs z).hom
        have hsp_pt : Sp.map ((Sp K').ptOs z).toRingHom = f_pt :=
          Sp.map_pre f_pt
        have hnat_pt : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv (((Sp K').ptOs z).toRingHom a) =
            f_pt.appTop ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) := by
          have h := congrArg (fun φ : CommRingCat.of K' ⟶ Γ(Sp ((Sp K').Os z), ⊤) => φ.hom a)
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ((Sp K').ptOs z).toRingHom))
          change (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv (((Sp K').ptOs z).toRingHom a) =
            (Sp.map ((Sp K').ptOs z).toRingHom).appTop ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) at h
          rwa [hsp_pt] at h
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom
            (f_pt.appTop ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a)) =
            ((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) := by
          have hf := congrArg (fun φ : Γ(Sp K', ⊤) ⟶ Γ(Spec (CommRingCat.of ((Sp K').Os z)), ⊤) =>
              ((Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom).hom
                (φ.hom ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a)))
            (Scheme.fromSpecStalk_appTop (X := Sp K') (x := z))
          have hinv : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom
              ((Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv
                (((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a))) =
              ((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a) :=
            congrArg (fun φ => φ (((Sp K').germOs ⊤ z trivial) ((Scheme.ΓSpecIso (CommRingCat.of K')).inv a)))
              (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv_hom_id
          exact hf.trans hinv
        have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom hnat_pt
        have h3 : (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).hom
            ((Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv (((Sp K').ptOs z).toRingHom a)) =
            ((Sp K').ptOs z).toRingHom a :=
          congrArg (fun φ => φ (((Sp K').ptOs z).toRingHom a))
            (Scheme.ΓSpecIso (CommRingCat.of ((Sp K').Os z))).inv_hom_id
        rw [h3] at h2
        exact h1.symm.trans h2.symm
      have hgerm_eval : ((Sp K').germOs ⊤ z trivial)
          (fA.appLE (PSpace.chart (0 : Fin m)) ⊤ hfA_chart (PSpace.ratio (0 : Fin m) i)) =
          Sp.raw (v i) z := by
        have hz_faff : z ∈ f_aff ⁻¹ᵁ (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m)) :=
          hfA_chart trivial
        have hstep1 : ((Sp K').germOs ⊤ z trivial)
              (fA.appLE (PSpace.chart (0 : Fin m)) ⊤ hfA_chart (PSpace.ratio (0 : Fin m) i)) =
              ((Sp K').germOs (f_aff ⁻¹ᵁ (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))) z hz_faff)
                (f_aff.app (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))
                  (g_of.app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i))) := by
          have hres1 : ((Sp K').germOs ⊤ z trivial)
              (fA.appLE (PSpace.chart (0 : Fin m)) ⊤ hfA_chart (PSpace.ratio (0 : Fin m) i)) =
              ((Sp K').germOs (f_aff ⁻¹ᵁ (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))) z hz_faff)
                (fA.app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i)) :=
            hgerm_res hfA_chart trivial (fA.app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i))
          have hcomp_app : (f_aff ≫ g_of).app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i) =
              f_aff.app (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))
                (g_of.app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i)) :=
            congrArg (fun φ => φ (PSpace.ratio (0 : Fin m) i))
              (Scheme.Hom.comp_app f_aff g_of (PSpace.chart (0 : Fin m)))
          exact hres1.trans (congrArg _ (by
            change (f_aff ≫ g_of).app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i) = _
            exact hcomp_app))
        have hstep2 : ((Sp K').germOs (f_aff ⁻¹ᵁ (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))) z hz_faff)
                (f_aff.app (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))
                  (g_of.app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i))) =
            ((Sp K').germOs ⊤ z trivial)
              (f_aff.appTop (AffineSpace.coord (Sp K) ⟨i, hi⟩)) := by
          have hgo_back : (𝔸(Idx; Sp K)).presheaf.map
              (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤)).op
              (g_of.appLE (PSpace.chart (0 : Fin m)) ⊤ hg_of_le (PSpace.ratio (0 : Fin m) i)) =
              g_of.app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i) := by
            dsimp only [Scheme.Hom.appLE]
            have hcomp :
                g_of.app (PSpace.chart (0 : Fin m)) ≫
                  ((𝔸(Idx; Sp K)).presheaf.map (homOfLE hg_of_le).op ≫
                  (𝔸(Idx; Sp K)).presheaf.map
                    (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤)).op) =
                g_of.app (PSpace.chart (0 : Fin m)) := by
              have hid : (homOfLE hg_of_le).op ≫
                  (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤)).op = 𝟙 _ :=
                congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))))
              rw [← (𝔸(Idx; Sp K)).presheaf.map_comp, hid, (𝔸(Idx; Sp K)).presheaf.map_id,
                Category.comp_id]
            exact congrArg (fun φ => φ (PSpace.ratio (0 : Fin m) i)) hcomp
          have hnat' :
              (Sp K').presheaf.map
                ((TopologicalSpace.Opens.map f_aff.base).map
                  (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤))).op
                (f_aff.app ⊤ (g_of.appLE (PSpace.chart (0 : Fin m)) ⊤ hg_of_le
                  (PSpace.ratio (0 : Fin m) i))) =
              f_aff.app (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))
                (g_of.app (PSpace.chart (0 : Fin m)) (PSpace.ratio (0 : Fin m) i)) := by
            have h := hnat_fa.symm
            change (Sp K').presheaf.map
                ((TopologicalSpace.Opens.map f_aff.base).map
                  (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤))).op
                (f_aff.app ⊤ (g_of.appLE (PSpace.chart (0 : Fin m)) ⊤ hg_of_le
                  (PSpace.ratio (0 : Fin m) i))) =
              f_aff.app (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))
                ((𝔸(Idx; Sp K)).presheaf.map
                  (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤)).op
                  (g_of.appLE (PSpace.chart (0 : Fin m)) ⊤ hg_of_le (PSpace.ratio (0 : Fin m) i))) at h
            rwa [hgo_back] at h
          have hsub : (TopologicalSpace.Opens.map f_aff.base).map
              (homOfLE (le_top : g_of ⁻¹ᵁ PSpace.chart (0 : Fin m) ≤ ⊤)) =
              homOfLE (fun _ _ => trivial : f_aff ⁻¹ᵁ (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m)) ≤ ⊤) :=
            Subsingleton.elim _ _
          rw [hsub, show g_of.appLE (PSpace.chart (0 : Fin m)) ⊤ hg_of_le
              (PSpace.ratio (0 : Fin m) i) = AffineSpace.coord (Sp K) ⟨i, hi⟩ from h1'] at hnat'
          rw [← hnat']
          exact hgerm_res (U := f_aff ⁻¹ᵁ (g_of ⁻¹ᵁ PSpace.chart (0 : Fin m))) (V := ⊤)
            (fun _ _ => trivial) hz_faff (f_aff.appTop (AffineSpace.coord (Sp K) ⟨i, hi⟩))
        rw [hstep1, hstep2, hfa_coord]
        exact hraw_eq (v i)
      have hz0 : Sp.raw (v 0) z = 1 := by
        rw [hv0]; exact congrArg (fun φ => φ z) (map_one Sp.raw)
      rw [hgerm_eval, hz0, one_mul]
    have hvf_coords : PSpace.HasCoords (PSpace.ofVec v hv).hom (fun i : Fin m => Sp.raw (v i)) :=
      (PSpace.rep_ofVec v hv).hasCoords
    apply prod.hom_ext
    · rw [prod.lift_fst, hj_fst]
    · rw [prod.lift_snd]
      exact hvf_coords.unique hfA_coords
  have hqp : IsQuasiProjective eK :=
    { quasiCompact := inferInstance
      embedding := ⟨Fin m, inferInstance, (PSpace.ofVec v hv).hom, by rw [h1]; exact hj_imm⟩ }
  exact (isProjective_iff eK).mpr ⟨hqp, inferInstance⟩

/-- Smoothness of `Sp.map (algebraMap K K')` for a finite field extension `K' / K` in
characteristic zero. -/
theorem smooth_spMap_of_finiteField (K K' : Type) [Field K] [CharZero K] [Field K'] [CharZero K']
    [Algebra K K'] [FiniteDimensional K K'] : Smooth (Sp.map (algebraMap K K')) := by
  have : Algebra.IsSeparable K K' := inferInstance
  have hfe : Algebra.FormallyEtale K K' := Algebra.FormallyEtale.of_isSeparable K K'
  have : Subsingleton Ω[K'⁄K] := hfe.subsingleton_kaehlerDifferential
  have : Subsingleton (Algebra.H1Cotangent K K') := hfe.subsingleton_h1Cotangent
  have hproj : Module.Projective K' Ω[K'⁄K] := Module.Projective.of_free
  have halg_smooth : Algebra.Smooth K K' :=
    { formallySmooth := ⟨hproj, inferInstance⟩
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  have hring_smooth : (algebraMap K K').Smooth := by
    have hAlgEq : (algebraMap K K').toAlgebra = ‹Algebra K K'› :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    change @Algebra.Smooth K _ K' _ (algebraMap K K').toAlgebra
    rw [hAlgEq]
    exact halg_smooth
  refine ⟨fun {U} _ {V} hV_aff e => ?_⟩
  by_cases hV_bot : V = ⊥
  · subst hV_bot
    have : Subsingleton Γ(Sp K', ⊥) := by
      by_contra hne
      have h01 : (0 : Γ(Sp K', ⊥)) ≠ 1 := fun h => hne ⟨fun a b => by
        have hz : ∀ x : Γ(Sp K', ⊥), x = 0 := fun x => by
          calc x = x * 1 := (mul_one x).symm
            _ = x * 0 := by rw [← h]
            _ = 0 := mul_zero x
        rw [hz a, hz b]⟩
      have hbot_prime : Ideal.IsPrime (⊥ : Ideal Γ(Sp K', ⊥)) :=
        ⟨fun htop => h01 ((Ideal.eq_top_iff_one (I := (⊥ : Ideal Γ(Sp K', ⊥)))).mp htop).symm,
         fun hmul => (mul_eq_zero.mp hmul).elim (fun hx => Or.inl (Ideal.mem_bot.mpr hx))
           (fun hy => Or.inr (Ideal.mem_bot.mpr hy))⟩
      let p : Spec Γ(Sp K', ⊥) := ⟨⊥, hbot_prime⟩
      exact False.elim (hV_aff.isoSpec.inv p).2
    let φ : Γ(Sp K, U) →+* Γ(Sp K', ⊥) := (Sp.map (algebraMap K K')).appLE U ⊥ e |>.hom
    let _ : Algebra Γ(Sp K, U) Γ(Sp K', ⊥) := φ.toAlgebra
    have : Subsingleton Ω[Γ(Sp K', ⊥)⁄Γ(Sp K, U)] := ⟨fun a b => by
      have h : ∀ x : Ω[Γ(Sp K', ⊥)⁄Γ(Sp K, U)], x = 0 := fun x => by
        have h1 : (1 : Γ(Sp K', ⊥)) • x = (0 : Γ(Sp K', ⊥)) • x := by rw [Subsingleton.elim (1 : Γ(Sp K', ⊥)) 0]
        rw [one_smul, zero_smul] at h1; exact h1
      rw [h a, h b]⟩
    have : Subsingleton (Algebra.H1Cotangent Γ(Sp K, U) Γ(Sp K', ⊥)) := ⟨fun a b => by
      have h : ∀ x : Algebra.H1Cotangent Γ(Sp K, U) Γ(Sp K', ⊥), x = 0 := fun x => by
        have h1 : (1 : Γ(Sp K', ⊥)) • x = (0 : Γ(Sp K', ⊥)) • x := by rw [Subsingleton.elim (1 : Γ(Sp K', ⊥)) 0]
        rw [one_smul, zero_smul] at h1; exact h1
      rw [h a, h b]⟩
    have hproj0 : Module.Projective Γ(Sp K', ⊥) Ω[Γ(Sp K', ⊥)⁄Γ(Sp K, U)] :=
      Module.Projective.of_lifting_property fun {M N _ _ _ _} g hfun _ => ⟨0, by
        ext x
        rw [LinearMap.comp_apply, LinearMap.zero_apply]
        have hN : ∀ y : N, y = 0 := fun y => by
          rw [← one_smul Γ(Sp K', ⊥) y, Subsingleton.elim (1 : Γ(Sp K', ⊥)) 0, zero_smul]
        rw [hN (hfun x), map_zero]⟩
    have hfp0 : Algebra.FinitePresentation Γ(Sp K, U) Γ(Sp K', ⊥) := by
      refine ⟨⟨0, MvPolynomial.aeval (R := Γ(Sp K, U)) Fin.elim0,
        fun y => ⟨0, Subsingleton.elim (α := Γ(Sp K', ⊥)) _ _⟩, {1}, ?_⟩⟩
      rw [Finset.coe_singleton, Ideal.span_singleton_one]
      symm
      rw [eq_top_iff]
      intro x _
      rw [RingHom.mem_ker]
      exact Subsingleton.elim (α := Γ(Sp K', ⊥)) _ _
    exact ({ formallySmooth := ⟨hproj0, inferInstance⟩, finitePresentation := hfp0 } : Algebra.Smooth Γ(Sp K, U) Γ(Sp K', ⊥))
  · have hV_ne : (V : Set (Sp K')).Nonempty := by
      by_contra hemp
      exact hV_bot (SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hemp))
    obtain ⟨y, hy⟩ := hV_ne
    have hU_ne : (U : Set (Sp K)).Nonempty := ⟨Sp.map (algebraMap K K') y, e hy⟩
    obtain ⟨x, hx⟩ := hU_ne
    have hU_top : U = ⊤ := by
      ext z; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim z x ▸ hx⟩
    have hV_top : V = ⊤ := by
      ext z; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim z y ▸ hy⟩
    subst hU_top; subst hV_top
    let e1 : Γ(Sp K, ⊤) ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    let e2 : Γ(Sp K', ⊤) ≃+* K' := (Scheme.ΓSpecIso (CommRingCat.of K')).commRingCatIsoToRingEquiv
    have h1 : e1.toRingHom.Smooth := RingHom.Smooth.of_bijective (f := e1.toRingHom) e1.bijective
    have h2 : e2.symm.toRingHom.Smooth := RingHom.Smooth.of_bijective (f := e2.symm.toRingHom) e2.symm.bijective
    have h12 : ((algebraMap K K').comp e1.toRingHom).Smooth :=
      RingHom.Smooth.comp (f := e1.toRingHom) (g := algebraMap K K') h1 hring_smooth
    have h3 : (e2.symm.toRingHom.comp ((algebraMap K K').comp e1.toRingHom)).Smooth :=
      RingHom.Smooth.comp (f := (algebraMap K K').comp e1.toRingHom) (g := e2.symm.toRingHom) h12 h2
    have hcomp : e2.symm.toRingHom.comp ((algebraMap K K').comp e1.toRingHom) =
        (Sp.map (algebraMap K K')).appTop.hom := by
      refine RingHom.ext fun z => ?_
      have hnat : CommRingCat.ofHom (algebraMap K K') ≫ (Scheme.ΓSpecIso (CommRingCat.of K')).inv =
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Sp.map (algebraMap K K')).appTop :=
        Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K K'))
      have hez : (Scheme.ΓSpecIso (CommRingCat.of K)).inv (e1 z) = z :=
        congrArg (fun φ => φ.hom z) (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id
      have happ := congrArg (fun φ : CommRingCat.of K ⟶ Γ(Sp K', ⊤) => φ.hom (e1 z)) hnat
      change e2.symm (algebraMap K K' (e1 z)) = (Sp.map (algebraMap K K')).appTop z
      change (Scheme.ΓSpecIso (CommRingCat.of K')).inv (algebraMap K K' (e1 z)) =
        (Sp.map (algebraMap K K')).appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (e1 z)) at happ
      rwa [hez] at happ
    change ((Sp.map (algebraMap K K')).appLE ⊤ ⊤ e).hom.Smooth
    rw [Scheme.Hom.appLE_top, ← hcomp]
    exact h3

/-- A dominant endomorphism `f : X ⟶ X` of a normal integral quasi-projective surface
`π : X ⟶ Sp K` extended to a dominant rational self-map `R` on a smooth projective integral
resolution `ν : S ⟶ Xbar` of a normal projective compactification `j : X ⟶ Xbar`
(`j ≫ ρXbar = π`, `ν ≫ ρXbar = ρS`, `Birat ν`, `ν` an isomorphism over `SmoothLocusPoints ρXbar`),
possibly after passing to a finite field extension `eK : Sp K' ⟶ Sp K` on which `X` carries a
compatible `K'`-structure `π' : X ⟶ Sp K'` (`π' ≫ eK = π`, `f ≫ π' = π'`, with `j` matching
`ρS'` over `π'` on a dense open `U_j ⊆ X`) and
`ρS' : S ⟶ Sp K'` is smooth, projective, and geometrically integral (`ρS' ≫ eK = ρS`), with
`R.dom` containing all height-1 points of `S`, recording the dense open `U₀ ⊆ X` on which
`u₀ ≫ R.dom.ι ≫ ν = g₀ ≫ j` and `u₀ ≫ R.fDom ≫ ν = g₀ ≫ f ≫ j` hold as morphisms
`U₀.toScheme ⟶ Xbar`, together with morphism-level graph compatibility `p_W ≫ R.fDom = wι ≫ R.q`. -/
structure RationalCompactificationExtension
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) (f : X ⟶ X) where
  K' : Type
  [fieldK' : Field K']
  [charZeroK' : CharZero K']
  eK : Sp K' ⟶ Sp K
  [finite_eK : IsFinite eK]
  π' : X ⟶ Sp K'
  hπ' : π' ≫ eK = π
  hf_π' : f ≫ π' = π'
  Xbar : Scheme.{0}
  [integralXbar : AlgebraicGeometry.IsIntegral Xbar]
  ρXbar : Xbar ⟶ Sp K
  [projectiveXbar : IsProjective ρXbar]
  normalXbar : ∀ y : Xbar, IsIntegrallyClosed (Xbar.Os y)
  j : X ⟶ Xbar
  [openImm_j : IsOpenImmersion j]
  hj : j ≫ ρXbar = π
  S : Scheme.{0}
  [integralS : AlgebraicGeometry.IsIntegral S]
  ρS : S ⟶ Sp K
  [projectiveS : IsProjective ρS]
  [smoothS : Smooth ρS]
  ρS' : S ⟶ Sp K'
  [projectiveS' : IsProjective ρS']
  [smoothS' : Smooth ρS']
  [geomIntegralS' : GeometricallyIntegral ρS']
  hρS' : ρS' ≫ eK = ρS
  open_over_S' : ∃ (U_j : X.Opens) (g_j : U_j.toScheme ⟶ S),
    (U_j : Set X).Nonempty ∧ IsOpenImmersion g_j ∧
    g_j ≫ ν = U_j.ι ≫ j ∧ g_j ≫ ρS' = U_j.ι ≫ π'
  dimS : topologicalKrullDim S = 2
  ν : S ⟶ Xbar
  birat_ν : Birat ν
  hν : ν ≫ ρXbar = ρS
  ν_iso_smooth : ∀ y : Xbar, y ∈ SmoothLocusPoints ρXbar → y ∈ isoLocus ν
  R : DML.RationalSurface.DominantRationalSurfaceMap ρS'
  dom_contains_height_one : ∀ s : S, Order.height s = 1 → s ∈ R.dom
  U₀ : X.Opens
  nonempty_U₀ : (U₀ : Set X).Nonempty
  u₀ : U₀.toScheme ⟶ R.dom.toScheme
  g₀ : U₀.toScheme ⟶ X
  [openImm_g₀ : IsOpenImmersion g₀]
  [openImm_u₀ : IsOpenImmersion (u₀ ≫ R.dom.ι)]
  u₀_fac : u₀ ≫ R.dom.ι ≫ ν = g₀ ≫ j
  f_compat_mor : u₀ ≫ R.fDom ≫ ν = g₀ ≫ f ≫ j
  graph_compat_mor : ∀ (W : Scheme.{0}) [AlgebraicGeometry.IsIntegral W] [Nonempty W]
    (wι : W ⟶ R.X') [IsOpenImmersion wι] [IsDominant wι] [IsDominant (wι ≫ R.p)]
    (p_W : W ⟶ R.dom.toScheme),
    p_W ≫ R.dom.ι = wι ≫ R.p → p_W ≫ R.fDom = wι ≫ R.q

attribute [instance] RationalCompactificationExtension.fieldK'
  RationalCompactificationExtension.charZeroK'
  RationalCompactificationExtension.finite_eK
  RationalCompactificationExtension.integralXbar
  RationalCompactificationExtension.projectiveXbar
  RationalCompactificationExtension.openImm_j
  RationalCompactificationExtension.integralS
  RationalCompactificationExtension.projectiveS
  RationalCompactificationExtension.smoothS
  RationalCompactificationExtension.projectiveS'
  RationalCompactificationExtension.smoothS'
  RationalCompactificationExtension.geomIntegralS'
  RationalCompactificationExtension.openImm_g₀
  RationalCompactificationExtension.openImm_u₀

/-- Morphism-level compatibility `u₀ ≫ R.fDom ≫ ν = g₀ ≫ f ≫ j` extends by separatedness of
`Xbar` to every point `s ∈ R.dom` with `ν s ∈ isoLocus ν` and `ν s = j x`. -/
private theorem RationalCompactificationExtension.compat
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} {f : X ⟶ X} (hf : f ≫ π = π)
    (E : RationalCompactificationExtension π f)
    (s : E.S) (hs : s ∈ E.R.dom) (x : X)
    (hνs_iso : E.ν s ∈ isoLocus E.ν) (hjx : E.ν s = E.j x) :
    E.ν (E.R.fDom ⟨s, hs⟩) = E.j (f x) := by
  have := IsProjective.isProper E.ρXbar
  have := IsProjective.isProper E.ρS
  have : IsProper (E.ν ≫ E.ρXbar) := by rw [E.hν]; infer_instance
  have : IsProper E.ν := IsProper.of_comp E.ν E.ρXbar
  have : IsDominant E.ν := E.birat_ν.isDominant
  have : Nonempty E.U₀.toScheme := E.nonempty_U₀.to_subtype
  have : AlgebraicGeometry.IsIntegral E.U₀.toScheme := isIntegral_of_isOpenImmersion E.U₀.ι
  have : IsDominant E.g₀ := isDominant_of_isOpenImmersion E.g₀
  have : IsDominant (E.u₀ ≫ E.R.dom.ι) := isDominant_of_isOpenImmersion (E.u₀ ≫ E.R.dom.ι)
  have : IsDominant E.j := isDominant_of_isOpenImmersion E.j
  have : Nonempty E.R.dom.toScheme := ⟨⟨s, hs⟩⟩
  have : AlgebraicGeometry.IsIntegral E.R.dom.toScheme := isIntegral_of_isOpenImmersion E.R.dom.ι
  have : IsDominant E.R.dom.ι := isDominant_of_isOpenImmersion E.R.dom.ι
  let W_X : E.Xbar.Opens := ⟨Set.range E.j, E.j.isOpenEmbedding.isOpen_range⟩
  let V : E.Xbar.Opens := isoLocus E.ν ⊓ W_X
  let U_S : E.S.Opens := E.ν ⁻¹ᵁ V
  have hs_US : s ∈ U_S := ⟨hνs_iso, ⟨x, hjx.symm⟩⟩
  let D' : E.R.dom.toScheme.Opens := E.R.dom.ι ⁻¹ᵁ U_S
  let s_dom : E.R.dom.toScheme := ⟨s, hs⟩
  have hs_D' : s_dom ∈ D' := hs_US
  have : Nonempty D'.toScheme := ⟨⟨s_dom, hs_D'⟩⟩
  have : AlgebraicGeometry.IsIntegral D'.toScheme := isIntegral_of_isOpenImmersion D'.ι
  have : IsDominant D'.ι := isDominant_of_isOpenImmersion D'.ι
  have : IsIso (E.ν ∣_ V) := by
    rw [isIso_restrict_iff]
    intro y hy
    exact hy.1
  let e_V : (E.ν ⁻¹ᵁ V).toScheme ≅ V.toScheme := asIso (E.ν ∣_ V)
  have he_V_fac : e_V.hom ≫ V.ι = (E.ν ⁻¹ᵁ V).ι ≫ E.ν := morphismRestrict_ι E.ν V
  let j_inv : V.toScheme ⟶ X :=
    IsOpenImmersion.lift E.j V.ι (by rintro _ ⟨⟨y, hy⟩, rfl⟩; exact hy.2)
  have hj_inv_fac : j_inv ≫ E.j = V.ι :=
    IsOpenImmersion.lift_fac E.j V.ι _
  let d_US : D'.toScheme ⟶ (E.ν ⁻¹ᵁ V).toScheme :=
    IsOpenImmersion.lift (E.ν ⁻¹ᵁ V).ι (D'.ι ≫ E.R.dom.ι) (by
      rintro _ ⟨d, rfl⟩; exact ⟨⟨(D'.ι ≫ E.R.dom.ι) d, d.2⟩, rfl⟩)
  have hd_US_fac : d_US ≫ (E.ν ⁻¹ᵁ V).ι = D'.ι ≫ E.R.dom.ι :=
    IsOpenImmersion.lift_fac (E.ν ⁻¹ᵁ V).ι (D'.ι ≫ E.R.dom.ι) _
  let f₁ : D'.toScheme ⟶ E.Xbar := D'.ι ≫ E.R.fDom ≫ E.ν
  let f₂ : D'.toScheme ⟶ E.Xbar := d_US ≫ e_V.hom ≫ j_inv ≫ f ≫ E.j
  have hf_over : f₁ ≫ E.ρXbar = f₂ ≫ E.ρXbar := by
    have h1 : (E.ν ⁻¹ᵁ V).ι ≫ E.ρS = e_V.hom ≫ V.ι ≫ E.ρXbar := by
      calc (E.ν ⁻¹ᵁ V).ι ≫ E.ρS
          = ((E.ν ⁻¹ᵁ V).ι ≫ E.ν) ≫ E.ρXbar := by rw [Category.assoc, E.hν]
        _ = e_V.hom ≫ V.ι ≫ E.ρXbar := by rw [← he_V_fac, Category.assoc]
    dsimp only [f₁, f₂]
    calc D'.ι ≫ E.R.fDom ≫ E.ν ≫ E.ρXbar
        = D'.ι ≫ E.R.fDom ≫ E.ρS := by rw [E.hν]
      _ = D'.ι ≫ (E.R.fDom ≫ E.ρS') ≫ E.eK := by rw [← E.hρS']; rfl
      _ = (D'.ι ≫ E.R.dom.ι) ≫ E.ρS := by rw [E.R.fDom_over, Category.assoc, E.hρS']; rfl
      _ = (d_US ≫ (E.ν ⁻¹ᵁ V).ι) ≫ E.ρS := by rw [← hd_US_fac]
      _ = d_US ≫ ((E.ν ⁻¹ᵁ V).ι ≫ E.ρS) := by rw [Category.assoc]
      _ = d_US ≫ e_V.hom ≫ V.ι ≫ E.ρXbar := by rw [h1]
      _ = d_US ≫ e_V.hom ≫ j_inv ≫ f ≫ E.j ≫ E.ρXbar := by
          have hV : V.ι ≫ E.ρXbar = j_inv ≫ f ≫ E.j ≫ E.ρXbar := by
            calc V.ι ≫ E.ρXbar
                = (j_inv ≫ E.j) ≫ E.ρXbar := by rw [hj_inv_fac]
              _ = j_inv ≫ (E.j ≫ E.ρXbar) := by rw [Category.assoc]
              _ = j_inv ≫ π := by rw [E.hj]
              _ = j_inv ≫ (f ≫ π) := by rw [hf]
              _ = j_inv ≫ f ≫ (E.j ≫ E.ρXbar) := by rw [E.hj, ← Category.assoc]
              _ = j_inv ≫ f ≫ E.j ≫ E.ρXbar := rfl
          calc d_US ≫ e_V.hom ≫ V.ι ≫ E.ρXbar
              = (d_US ≫ e_V.hom) ≫ (V.ι ≫ E.ρXbar) := by simp only [Category.assoc]
            _ = (d_US ≫ e_V.hom) ≫ (j_inv ≫ f ≫ E.j ≫ E.ρXbar) := by rw [hV]
            _ = d_US ≫ e_V.hom ≫ j_inv ≫ f ≫ E.j ≫ E.ρXbar := by simp only [Category.assoc]
  have hgen_D' : genericPoint E.R.dom.toScheme ∈ D' :=
    (genericPoint_specializes s_dom).mem_open D'.isOpen hs_D'
  let U₀' : E.U₀.toScheme.Opens := E.u₀ ⁻¹ᵁ D'
  have hgen_U₀' : genericPoint E.U₀.toScheme ∈ U₀' := by
    change E.u₀ (genericPoint E.U₀.toScheme) ∈ D'
    have h1 : (E.u₀ ≫ E.R.dom.ι) (genericPoint E.U₀.toScheme) = genericPoint E.S :=
      (E.u₀ ≫ E.R.dom.ι).genericPoint_map
    have h2 : E.R.dom.ι (E.u₀ (genericPoint E.U₀.toScheme)) =
        E.R.dom.ι (genericPoint E.R.dom.toScheme) :=
      (Scheme.Hom.comp_apply E.u₀ E.R.dom.ι _).symm.trans (h1.trans E.R.dom.ι.genericPoint_map.symm)
    have heq : E.u₀ (genericPoint E.U₀.toScheme) = genericPoint E.R.dom.toScheme :=
      E.R.dom.ι.isEmbedding.injective h2
    rw [heq]; exact hgen_D'
  have : Nonempty U₀'.toScheme := ⟨⟨genericPoint E.U₀.toScheme, hgen_U₀'⟩⟩
  have : AlgebraicGeometry.IsIntegral U₀'.toScheme := isIntegral_of_isOpenImmersion (Scheme.Opens.ι U₀')
  have h1_u₀ : IsOpenImmersion (U₀'.ι ≫ E.u₀ ≫ E.R.dom.ι) :=
    MorphismProperty.comp_mem (W := @IsOpenImmersion) U₀'.ι (E.u₀ ≫ E.R.dom.ι) inferInstance inferInstance
  have h2_u₀ : IsOpenImmersion ((U₀'.ι ≫ E.u₀) ≫ E.R.dom.ι) := by rwa [Category.assoc]
  have : IsOpenImmersion (U₀'.ι ≫ E.u₀) :=
    IsOpenImmersion.of_comp (U₀'.ι ≫ E.u₀) E.R.dom.ι
  let u₀' : U₀'.toScheme ⟶ D'.toScheme :=
    IsOpenImmersion.lift D'.ι (U₀'.ι ≫ E.u₀) (by
      rintro _ ⟨u, rfl⟩; exact ⟨⟨(U₀'.ι ≫ E.u₀) u, u.2⟩, rfl⟩)
  have hu₀'_fac : u₀' ≫ D'.ι = U₀'.ι ≫ E.u₀ :=
    IsOpenImmersion.lift_fac D'.ι (U₀'.ι ≫ E.u₀) _
  have : IsOpenImmersion u₀' := by
    have h1 : IsOpenImmersion (U₀'.ι ≫ E.u₀) := inferInstance
    have h2 : IsOpenImmersion (u₀' ≫ D'.ι) := by rw [hu₀'_fac]; exact h1
    exact IsOpenImmersion.of_comp u₀' D'.ι
  have : IsDominant u₀' := isDominant_of_isOpenImmersion u₀'
  have hu₀'_eq : u₀' ≫ f₁ = u₀' ≫ f₂ := by
    have h1 : u₀' ≫ f₁ = U₀'.ι ≫ E.g₀ ≫ f ≫ E.j := by
      calc u₀' ≫ f₁
          = (u₀' ≫ D'.ι) ≫ E.R.fDom ≫ E.ν := by dsimp only [f₁]; simp only [Category.assoc]
        _ = U₀'.ι ≫ E.u₀ ≫ E.R.fDom ≫ E.ν := by rw [hu₀'_fac, Category.assoc]
        _ = U₀'.ι ≫ E.g₀ ≫ f ≫ E.j := by rw [E.f_compat_mor]
    have h2 : (u₀' ≫ d_US ≫ e_V.hom ≫ j_inv) ≫ E.j = (U₀'.ι ≫ E.g₀) ≫ E.j := by
      calc (u₀' ≫ d_US ≫ e_V.hom ≫ j_inv) ≫ E.j
          = (u₀' ≫ d_US ≫ e_V.hom) ≫ (j_inv ≫ E.j) := by simp only [Category.assoc]
        _ = (u₀' ≫ d_US ≫ e_V.hom) ≫ V.ι := by rw [hj_inv_fac]
        _ = u₀' ≫ d_US ≫ (e_V.hom ≫ V.ι) := by simp only [Category.assoc]
        _ = u₀' ≫ (d_US ≫ (E.ν ⁻¹ᵁ V).ι) ≫ E.ν := by rw [he_V_fac]; simp only [Category.assoc]
        _ = (u₀' ≫ D'.ι) ≫ E.R.dom.ι ≫ E.ν := by rw [hd_US_fac]; simp only [Category.assoc]
        _ = U₀'.ι ≫ E.u₀ ≫ E.R.dom.ι ≫ E.ν := by rw [hu₀'_fac, Category.assoc]
        _ = U₀'.ι ≫ E.g₀ ≫ E.j := by rw [E.u₀_fac]
    have h3 : u₀' ≫ d_US ≫ e_V.hom ≫ j_inv = U₀'.ι ≫ E.g₀ := by
      rw [← cancel_mono E.j]
      exact h2
    rw [h1]
    dsimp only [f₂]
    calc U₀'.ι ≫ E.g₀ ≫ f ≫ E.j
        = (u₀' ≫ d_US ≫ e_V.hom ≫ j_inv) ≫ f ≫ E.j := by rw [h3]; simp only [Category.assoc]
      _ = u₀' ≫ d_US ≫ e_V.hom ≫ j_inv ≫ f ≫ E.j := by simp only [Category.assoc]
  have hfg_eq : f₁ = f₂ := by
    apply ext_of_isDominant_of_isSeparated E.ρXbar hf_over u₀' hu₀'_eq
  let d_pt : D'.toScheme := ⟨s_dom, hs_D'⟩
  have h12 : f₁ d_pt = f₂ d_pt := by rw [hfg_eq]
  have hL : f₁ d_pt = E.ν (E.R.fDom ⟨s, hs⟩) := by
    have ha : f₁ d_pt = E.ν (E.R.fDom (D'.ι d_pt)) := by
      dsimp only [f₁]; rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have hb : D'.ι d_pt = ⟨s, hs⟩ := rfl
    rw [ha, hb]
  have hR_pt : j_inv (e_V.hom (d_US d_pt)) = x := by
    apply E.j.isEmbedding.injective
    have h1 := Scheme.Hom.comp_apply j_inv E.j (e_V.hom (d_US d_pt))
    rw [hj_inv_fac] at h1
    change V.ι (e_V.hom (d_US d_pt)) = E.j (j_inv (e_V.hom (d_US d_pt))) at h1
    rw [← h1]
    have h2 : V.ι (e_V.hom (d_US d_pt)) = E.ν s := by
      have h3 := Scheme.Hom.comp_apply e_V.hom V.ι (d_US d_pt)
      rw [he_V_fac] at h3
      change E.ν ((E.ν ⁻¹ᵁ V).ι (d_US d_pt)) = V.ι (e_V.hom (d_US d_pt)) at h3
      have h4 : (E.ν ⁻¹ᵁ V).ι (d_US d_pt) = s := by
        change (d_US ≫ (E.ν ⁻¹ᵁ V).ι) d_pt = s
        rw [hd_US_fac]; rfl
      rw [h4] at h3; exact h3.symm
    rw [h2, hjx]
  have hR : f₂ d_pt = E.j (f x) := by
    dsimp only [f₂]
    simp only [Scheme.Hom.comp_apply]
    rw [hR_pt]
  rw [← hL, h12, hR]

/-- Extending a dominant non-birational endomorphism `f : X ⟶ X` of an integral quasi-projective
surface to a dominant rational self-map `R` on a smooth projective resolution of a normal
projective compactification preserves higher generic degree: `1 < coverDegree R.q`. -/
theorem one_lt_coverDegree_of_extension
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π]
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hb : ¬ Birat f)
    (E : RationalCompactificationExtension π f) :
    1 < coverDegree E.R.q := by
  have := IsProjective.isProper E.ρS
  have := IsProjective.isProper E.ρXbar
  have : IsProper (E.ν ≫ E.ρXbar) := by rw [E.hν]; infer_instance
  have : IsProper E.ν := IsProper.of_comp E.ν E.ρXbar
  have : IsDominant E.ν := E.birat_ν.isDominant
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have : LocallyOfFiniteType (f ≫ π) := by rw [hf]; infer_instance
  have : IsSeparated (f ≫ π) := by rw [hf]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  have : IsSeparated f := IsSeparated.of_comp f π
  have : IsDominant E.R.p := E.R.birat_p.isDominant
  have : Nonempty E.U₀.toScheme := E.nonempty_U₀.to_subtype
  have : AlgebraicGeometry.IsIntegral E.U₀.toScheme := isIntegral_of_isOpenImmersion E.U₀.ι
  have : IsDominant E.g₀ := isDominant_of_isOpenImmersion E.g₀
  have : IsDominant (E.u₀ ≫ E.R.dom.ι) := isDominant_of_isOpenImmersion (E.u₀ ≫ E.R.dom.ι)
  have : IsDominant E.j := isDominant_of_isOpenImmersion E.j
  have : IsDominant ((E.u₀ ≫ E.R.dom.ι) ≫ E.ν) := inferInstance
  have : IsDominant (E.u₀ ≫ E.R.dom.ι ≫ E.ν) := by simpa [Category.assoc] using ‹IsDominant ((E.u₀ ≫ E.R.dom.ι) ≫ E.ν)›
  have : IsDominant (E.g₀ ≫ E.j) := inferInstance
  have : IsDominant (E.g₀ ≫ f) := inferInstance
  have : IsDominant (E.g₀ ≫ f ≫ E.j) := by
    simpa [Category.assoc] using (inferInstance : IsDominant ((E.g₀ ≫ f) ≫ E.j))
  have : IsDominant (E.u₀ ≫ E.R.fDom ≫ E.ν) := by
    rw [E.f_compat_mor]; exact ‹IsDominant (E.g₀ ≫ f ≫ E.j)›
  have h1 : 1 ≤ coverDegree E.R.q := one_le_coverDegree E.R
  have hne1 : coverDegree E.R.q ≠ 1 := by
    intro heq1
    obtain ⟨s₀, hs₀⟩ := E.R.dom_nonempty
    have hgen_S_mem : genericPoint E.S ∈ E.R.dom :=
      (genericPoint_specializes s₀).mem_open E.R.dom.isOpen hs₀
    have : Nonempty E.R.dom.toScheme := ⟨⟨genericPoint E.S, hgen_S_mem⟩⟩
    have : IsDominant E.R.dom.ι := isDominant_of_isOpenImmersion E.R.dom.ι
    have : AlgebraicGeometry.IsIntegral E.R.dom.toScheme :=
      isIntegral_of_isOpenImmersion E.R.dom.ι
    obtain ⟨U, i, hi_open, hi_dom, hif_open, hif_dom⟩ := E.R.birat_p
    have : Nonempty U := hi_dom.denseRange.nonempty
    have : AlgebraicGeometry.IsIntegral U := isIntegral_of_isOpenImmersion i
    have : IsDominant (i ≫ E.R.p) := hif_dom
    let W : U.Opens := ⟨(⇑(i ≫ E.R.p)) ⁻¹' (E.R.dom : Set E.S),
      E.R.dom.isOpen.preimage (i ≫ E.R.p).continuous⟩
    have hgen_p : E.R.p (genericPoint E.R.X') = genericPoint E.S := E.R.p.genericPoint_map
    have hgen_i : i (genericPoint U) = genericPoint E.R.X' := i.genericPoint_map
    have hgen_W : genericPoint U ∈ W := by
      change (i ≫ E.R.p) (genericPoint U) ∈ E.R.dom
      rw [Scheme.Hom.comp_apply, hgen_i, hgen_p]; exact hgen_S_mem
    have : Nonempty W.toScheme := ⟨⟨genericPoint U, hgen_W⟩⟩
    have : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    have : IsDominant W.ι := isDominant_of_isOpenImmersion W.ι
    let p_W : W.toScheme ⟶ E.R.dom.toScheme :=
      IsOpenImmersion.lift E.R.dom.ι (W.ι ≫ i ≫ E.R.p) (by
        rintro _ ⟨w, rfl⟩; exact ⟨⟨(W.ι ≫ i ≫ E.R.p) w, w.2⟩, rfl⟩)
    have hp_W_fac : p_W ≫ E.R.dom.ι = W.ι ≫ i ≫ E.R.p :=
      IsOpenImmersion.lift_fac E.R.dom.ι (W.ι ≫ i ≫ E.R.p) _
    have : IsOpenImmersion p_W := by
      have : IsOpenImmersion (p_W ≫ E.R.dom.ι) := by rw [hp_W_fac]; infer_instance
      exact IsOpenImmersion.of_comp p_W E.R.dom.ι
    have : IsDominant p_W := isDominant_of_isOpenImmersion p_W
    have hp_W_q : p_W ≫ E.R.fDom = W.ι ≫ i ≫ E.R.q :=
      E.graph_compat_mor W.toScheme (W.ι ≫ i) p_W (by rw [Category.assoc, hp_W_fac])
    have hR_dom : IsDominant E.R.fDom := by
      have hWq : IsDominant (p_W ≫ E.R.fDom) := by rw [hp_W_q]; exact inferInstance
      exact IsDominant.of_comp p_W E.R.fDom
    have hdom_bij : Function.Bijective E.R.dom.ι.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion E.R.dom.ι)
    let eDom : E.S.Fn ≃+* E.R.dom.toScheme.Fn := RingEquiv.ofBijective E.R.dom.ι.mapFn hdom_bij
    have hp_bij : Function.Bijective E.R.p.mapFn := Birat.bijective_mapFn E.R.birat_p
    let eP : E.S.Fn ≃+* E.R.X'.Fn := RingEquiv.ofBijective E.R.p.mapFn hp_bij
    have hi_bij : Function.Bijective i.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion i)
    have hW_bij : Function.Bijective W.ι.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion W.ι)
    have hrel1 : ∀ a : E.S.Fn, E.R.q.mapFn a = eP (eDom.symm (E.R.fDom.mapFn a)) := by
      intro a; set a' : E.S.Fn := eDom.symm (E.R.fDom.mapFn a)
      have ha' : E.R.dom.ι.mapFn a' = E.R.fDom.mapFn a := eDom.apply_symm_apply _
      have : IsDominant (i ≫ E.R.q) := inferInstance
      have hW_eq : W.ι.mapFn (i.mapFn (E.R.q.mapFn a)) = W.ι.mapFn (i.mapFn (eP a')) := by
        have h1 : (p_W ≫ E.R.fDom).mapFn a = (W.ι ≫ i ≫ E.R.q).mapFn a :=
          mapFn_congr hp_W_q a
        rw [Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp,
          RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply] at h1
        have h2 : (p_W ≫ E.R.dom.ι).mapFn a' = (W.ι ≫ i ≫ E.R.p).mapFn a' :=
          mapFn_congr hp_W_fac a'
        rw [Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp,
          RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ha'] at h2
        exact h1.symm.trans h2
      exact hi_bij.1 (hW_bij.1 hW_eq)
    let _ := E.ρS'.spFn.toAlgebra; let _ := E.R.π'.spFn.toAlgebra; let _ := E.R.q.mapFn.toAlgebra
    have hfin : Module.Finite E.S.Fn E.R.X'.Fn := by
      have htS : Algebra.trdeg E.K' E.S.Fn = 2 := DML.RapidDML.scheme_trdeg E.ρS' E.dimS
      have htX' : Algebra.trdeg E.K' E.R.X'.Fn = 2 := DML.RapidDML.scheme_trdeg E.R.π' E.R.dim'
      have : IsScalarTower E.K' E.S.Fn E.R.X'.Fn := IsScalarTower.of_algebraMap_eq fun z => by
        change E.R.π'.spFn z = E.R.q.mapFn (E.ρS'.spFn z); rw [← E.R.q.spFn_comp, E.R.q_over]
      have hadd := trdeg_add_eq E.K' E.S.Fn (A := E.R.X'.Fn); rw [htS, htX'] at hadd
      have htr0 : Algebra.trdeg E.S.Fn E.R.X'.Fn = 0 := by
        obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt (le_add_self.trans_eq hadd) (by simp))
        rw [hn, show (2 : Cardinal) = ((2 : ℕ) : Cardinal) from rfl, ← Nat.cast_add] at hadd
        have hn0 : n = 0 := by norm_cast at hadd; omega
        rw [hn, hn0, Nat.cast_zero]
      have halg : Algebra.IsAlgebraic E.S.Fn E.R.X'.Fn := trdeg_eq_zero_iff.mp htr0
      have _ : Algebra.EssFiniteType E.K' E.R.X'.Fn := E.R.π'.essFiniteType_spFn
      obtain ⟨σ₀, hσ₀⟩ := (Algebra.essFiniteType_iff (R := E.S.Fn) (S := E.R.X'.Fn)).mp
        (Algebra.EssFiniteType.of_comp E.K' E.S.Fn E.R.X'.Fn)
      let F : IntermediateField E.S.Fn E.R.X'.Fn :=
        IntermediateField.adjoin E.S.Fn (σ₀ : Set E.R.X'.Fn)
      have hF_top : F = ⊤ := by
        rw [eq_top_iff]; intro x _
        by_cases hx : x = 0
        · rw [hx]; exact F.zero_mem
        · obtain ⟨t, htF, ht_unit, hxt⟩ := hσ₀ x
          have hle : Algebra.adjoin E.S.Fn (σ₀ : Set E.R.X'.Fn) ≤ F.toSubalgebra :=
            Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin E.S.Fn _ hy
          rw [show x = (x * t) * t⁻¹ by field_simp [ht_unit.ne_zero]]
          exact F.mul_mem (hle hxt) (F.inv_mem (hle htF))
      have : FiniteDimensional E.S.Fn F :=
        IntermediateField.finiteDimensional_adjoin fun y _ => (halg.isAlgebraic (R := E.S.Fn) y).isIntegral
      exact Module.Finite.equiv
        ((IntermediateField.equivOfEq hF_top).trans IntermediateField.topEquiv).toLinearEquiv
    have hfr1 : Module.finrank E.S.Fn E.R.X'.Fn = 1 := heq1
    have hq_bij : Function.Bijective E.R.q.mapFn :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfr1
    have hfDom_surj : Function.Surjective E.R.fDom.mapFn := by
      intro z; obtain ⟨a, ha⟩ := hq_bij.2 (eP (eDom.symm z))
      exact ⟨a, eDom.symm.injective (eP.injective ((hrel1 a).symm.trans ha))⟩
    have hν_bij : Function.Bijective E.ν.mapFn := Birat.bijective_mapFn E.birat_ν
    let eν : E.Xbar.Fn ≃+* E.S.Fn := RingEquiv.ofBijective E.ν.mapFn hν_bij
    have hj_bij : Function.Bijective E.j.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion E.j)
    let eJ : E.Xbar.Fn ≃+* X.Fn := RingEquiv.ofBijective E.j.mapFn hj_bij
    have hdom_u₀ : IsDominant (E.u₀ ≫ E.R.dom.ι) := inferInstance
    have : IsDominant E.u₀ := ⟨dense_iff_inter_open.mpr fun V hV hVne => by
      obtain ⟨v, hvV⟩ := hVne
      have hW_ne : ((E.R.dom.ι '' (V : Set E.R.dom.toScheme)) : Set E.S).Nonempty :=
        ⟨E.R.dom.ι v, v, hvV, rfl⟩
      obtain ⟨_, ⟨v', hv'V, rfl⟩, u, hu_eq⟩ :=
        dense_iff_inter_open.mp hdom_u₀.denseRange (E.R.dom.ι '' (V : Set E.R.dom.toScheme))
          (E.R.dom.ι.isOpenMap _ hV) hW_ne
      exact ⟨E.u₀ u, E.R.dom.ι.isEmbedding.injective hu_eq ▸ hv'V, u, rfl⟩⟩
    have hu₀_bij : Function.Bijective E.u₀.mapFn := by
      have h1 : Function.Bijective (E.u₀ ≫ E.R.dom.ι).mapFn :=
        Birat.bijective_mapFn (Birat.of_isOpenImmersion (E.u₀ ≫ E.R.dom.ι))
      rw [Scheme.Hom.mapFn_comp] at h1
      refine ⟨fun x y hxy => ?_, fun z => ?_⟩
      · obtain ⟨a, rfl⟩ := hdom_bij.2 x
        obtain ⟨b, rfl⟩ := hdom_bij.2 y
        exact congrArg (Scheme.Hom.mapFn E.R.dom.ι) (h1.1 hxy)
      · obtain ⟨a, ha⟩ := h1.2 z
        exact ⟨Scheme.Hom.mapFn E.R.dom.ι a, ha⟩
    let eU0 : E.R.dom.toScheme.Fn ≃+* E.U₀.toScheme.Fn := RingEquiv.ofBijective E.u₀.mapFn hu₀_bij
    have hg₀_bij : Function.Bijective E.g₀.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion E.g₀)
    let eG0 : X.Fn ≃+* E.U₀.toScheme.Fn := RingEquiv.ofBijective E.g₀.mapFn hg₀_bij
    let T : E.Xbar.Fn ≃+* E.U₀.toScheme.Fn := eν.trans (eDom.trans eU0)
    have hT_eq : ∀ w : E.Xbar.Fn, T w = eG0 (eJ w) := fun w => by
      have h1 : (E.u₀ ≫ E.R.dom.ι ≫ E.ν).mapFn w = (E.g₀ ≫ E.j).mapFn w := mapFn_congr E.u₀_fac w
      simp only [Scheme.Hom.mapFn_comp, RingHom.comp_apply] at h1
      exact h1
    let σ : E.S.Fn →+* E.S.Fn := eDom.symm.toRingHom.comp E.R.fDom.mapFn
    have hσ_surj : Function.Surjective σ := eDom.symm.surjective.comp hfDom_surj
    have hf_conj : ∀ w : E.Xbar.Fn, eν.symm (σ (eν w)) = eJ.symm (f.mapFn (eJ w)) := by
      intro w
      apply T.injective
      have h1 : (E.u₀ ≫ E.R.fDom ≫ E.ν).mapFn w = (E.g₀ ≫ f ≫ E.j).mapFn w :=
        mapFn_congr E.f_compat_mor w
      simp only [Scheme.Hom.mapFn_comp, RingHom.comp_apply] at h1
      have hsymm : ∀ z : E.R.dom.toScheme.Fn, eDom.symm.toRingHom z = eDom.symm z := fun _ => rfl
      have hL : T (eν.symm (σ (eν w))) = E.u₀.mapFn (E.R.fDom.mapFn (E.ν.mapFn w)) := by
        dsimp only [σ]
        rw [RingHom.comp_apply, hsymm]
        change eU0 (eDom (eν (eν.symm (eDom.symm (E.R.fDom.mapFn (eν w)))))) = _
        rw [eν.apply_symm_apply, eDom.apply_symm_apply]
        rfl
      calc T (eν.symm (σ (eν w)))
          = E.u₀.mapFn (E.R.fDom.mapFn (E.ν.mapFn w)) := hL
        _ = E.g₀.mapFn (f.mapFn (E.j.mapFn w)) := h1
        _ = eG0 (eJ (eJ.symm (f.mapFn (eJ w)))) := by rw [eJ.apply_symm_apply]; rfl
        _ = T (eJ.symm (f.mapFn (eJ w))) := (hT_eq _).symm
    have hf_surj : Function.Surjective f.mapFn := fun y => by
      obtain ⟨s, hs⟩ := hσ_surj (eν (eJ.symm y))
      refine ⟨eJ (eν.symm s), ?_⟩
      have h2 := hf_conj (eν.symm s)
      rw [eν.apply_symm_apply, hs, eν.symm_apply_apply] at h2
      have h3 : eJ (eJ.symm y) = eJ (eJ.symm (f.mapFn (eJ (eν.symm s)))) := congrArg eJ h2
      rw [eJ.apply_symm_apply, eJ.apply_symm_apply] at h3
      exact h3.symm
    exact hb (birat_iff_bijective_mapFn.mpr ⟨RingHom.injective f.mapFn, hf_surj⟩)
  omega

/-- Normal compactification + smooth resolution orbit & target-closure transfer (`main.tex`
lines 4318–4321): if a dominant `f : X ⟶ X` extends to a dominant rational self-map `E.R` on a
smooth projective resolution `E.ν : E.S ⟶ E.Xbar` of a normal projective compactification
`E.j : X ⟶ E.Xbar` satisfying `RationalFieldDML E.R`, then `FieldDML π f hf`. -/
theorem fieldDML_of_rationalExtension
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (E : RationalCompactificationExtension π f)
    (hR : DML.RationalSurface.RationalFieldDML E.R) :
    FieldDML π f hf := by
  have := IsProjective.isProper E.ρS
  have := IsProjective.isProper E.ρXbar
  have : IsProper (E.ν ≫ E.ρXbar) := by rw [E.hν]; infer_instance
  have : IsProper E.ν := IsProper.of_comp E.ν E.ρXbar
  have : IsDominant E.ν := E.birat_ν.isDominant
  have : Nonempty X := ⟨E.nonempty_U₀.choose⟩
  have : IsDominant E.j := isDominant_of_isOpenImmersion E.j
  have hdimXbar : topologicalKrullDim E.Xbar = 2 := (dim_open E.ρXbar E.j).symm.trans hdim
  -- Step 1: The singular locus `Z₁` and indeterminacy locus `Z₂` on `Xbar` are finite.
  let Z₁ : Set E.Xbar := (SmoothLocusPoints E.ρXbar)ᶜ
  have hZ₁_cl : IsClosed Z₁ := by
    have := IsProjective.isQuasiProjective E.ρXbar
    have := IsQuasiProjective.locallyOfFiniteType E.ρXbar
    have : LocallyOfFinitePresentation E.ρXbar :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    exact E.ρXbar.smoothLocus.isOpen.isClosed_compl
  have hZ₁_fin : Z₁.Finite := finite_of_isClosed_forall_height_ne_one E.ρXbar hdimXbar hZ₁_cl
    fun y hy hy1 => hy (height_one_mem_smoothLocus E.ρXbar hdimXbar E.normalXbar hy1)
  let Z₂ : Set E.Xbar := (⇑E.ν) '' ((E.R.dom : Set E.S)ᶜ)
  have hZ₂_cl : IsClosed Z₂ := by
    have hcl_S : IsClosed ((E.R.dom : Set E.S)ᶜ) := E.R.dom.isOpen.isClosed_compl
    exact E.ν.isProperMap.isClosedMap _ hcl_S
  let V_iso : E.Xbar.Opens := isoLocus E.ν
  let U_iso : E.S.Opens := E.ν ⁻¹ᵁ V_iso
  have : Nonempty V_iso.toScheme := ⟨⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩⟩
  have : AlgebraicGeometry.IsIntegral V_iso.toScheme := isIntegral_of_isOpenImmersion V_iso.ι
  have : IsDominant V_iso.ι := isDominant_of_isOpenImmersion V_iso.ι
  let e_iso : U_iso.toScheme ≅ V_iso.toScheme := asIso (E.ν ∣_ V_iso)
  have he_iso_fac : e_iso.hom ≫ V_iso.ι = U_iso.ι ≫ E.ν := morphismRestrict_ι E.ν V_iso
  let g_iso : V_iso.toScheme ⟶ E.S := e_iso.inv ≫ U_iso.ι
  have : IsIso e_iso.inv := inferInstance
  have : IsOpenImmersion e_iso.inv := MorphismProperty.of_isIso (@IsOpenImmersion) e_iso.inv
  have : IsOpenImmersion g_iso :=
    MorphismProperty.comp_mem (W := @IsOpenImmersion) e_iso.inv U_iso.ι inferInstance inferInstance
  have : IsDominant g_iso := by
    rw [isDominant_iff]
    exact g_iso.isOpenMap.isOpen_range.dense
      ⟨g_iso ⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩,
        ⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩, rfl⟩
  have hg_iso_comp : g_iso ≫ E.ν = V_iso.ι := by
    dsimp only [g_iso]; rw [Category.assoc, ← he_iso_fac, Iso.inv_hom_id_assoc]
  have hZ₂_fin : Z₂.Finite := finite_of_isClosed_forall_height_ne_one E.ρXbar hdimXbar hZ₂_cl
    fun y ⟨s, hs_not_dom, hs_eq⟩ hy1 => by
      have hy_sm : y ∈ SmoothLocusPoints E.ρXbar :=
        height_one_mem_smoothLocus E.ρXbar hdimXbar E.normalXbar hy1
      have hy_iso : y ∈ V_iso := E.ν_iso_smooth y hy_sm
      let yV : V_iso.toScheme := ⟨y, hy_iso⟩
      let s' : E.S := g_iso yV
      have hs'_eq : E.ν s' = y := by
        have h1 := Scheme.Hom.comp_apply g_iso E.ν yV
        rw [hg_iso_comp] at h1; exact h1.symm
      have hs'_ht : Order.height s' = 1 :=
        (E.ρS.height_eq_of_isOpenImmersion g_iso yV).trans
          ((E.ρXbar.height_eq_of_isOpenImmersion V_iso.ι yV).symm.trans hy1)
      have hs'_dom : s' ∈ E.R.dom := E.dom_contains_height_one s' hs'_ht
      have hs_eq_s' : s = s' := by
        have hmem : s ∈ (⇑E.ν) ⁻¹' {E.ν s'} := Set.mem_preimage.mpr (hs_eq.trans hs'_eq.symm)
        rw [DML.Extension.fibre_singleton_of_isoLocus E.ν s' (hs'_eq.symm ▸ hy_iso)] at hmem
        exact Set.mem_singleton_iff.mp hmem
      exact hs_not_dom (hs_eq_s' ▸ hs'_dom)
  let B : Set X := (⇑E.j) ⁻¹' Z₁ ∪ (⇑E.j) ⁻¹' Z₂
  have hB_fin : B.Finite :=
    (hZ₁_fin.preimage E.j.isEmbedding.injective.injOn).union
      (hZ₂_fin.preimage E.j.isEmbedding.injective.injOn)
  -- Every point of `B` is a closed point of `X` (in particular `genericPoint E.Xbar ∉ Z₁ ∪ Z₂`).
  have hgen_not_Z1 : genericPoint E.Xbar ∉ Z₁ := not_not.mpr (genericPoint_mem_smoothLocus E.ρXbar)
  have hgen_S_mem : genericPoint E.S ∈ E.R.dom :=
    (genericPoint_specializes E.R.dom_nonempty.choose).mem_open E.R.dom.isOpen E.R.dom_nonempty.choose_spec
  have hgen_not_Z2 : genericPoint E.Xbar ∉ Z₂ := by
    rintro ⟨s, hs_not_dom, hs_eq⟩
    have hgen_iso : E.ν (genericPoint E.S) ∈ isoLocus E.ν := by
      rw [E.ν.genericPoint_map]; exact E.birat_ν.genericPoint_mem_isoLocus
    have hmem : s ∈ (⇑E.ν) ⁻¹' {E.ν (genericPoint E.S)} :=
      Set.mem_preimage.mpr (hs_eq.trans E.ν.genericPoint_map.symm)
    rw [DML.Extension.fibre_singleton_of_isoLocus E.ν (genericPoint E.S) hgen_iso] at hmem
    have hs_eq_gen : s = genericPoint E.S := Set.mem_singleton_iff.mp hmem
    exact hs_not_dom (hs_eq_gen ▸ hgen_S_mem)
  have hB_closed : ∀ b ∈ B, IsClosed ({b} : Set X) := by
    intro b hb
    have hcl_Xbar : IsClosed ({E.j b} : Set E.Xbar) := by
      rcases hb with hb1 | hb2
      · exact isClosed_singleton_of_mem_finite_bad E.ρXbar hdimXbar
          (fun hgen => hgen_not_Z1 (hgen ▸ hb1))
          (fun h1 => hb1 (height_one_mem_smoothLocus E.ρXbar hdimXbar E.normalXbar h1))
      · exact isClosed_singleton_of_mem_finite_bad E.ρXbar hdimXbar
          (fun hgen => hgen_not_Z2 (hgen ▸ hb2))
          (fun h1 => by
            obtain ⟨s, hs_not_dom, hs_eq⟩ := hb2
            have hy_sm : E.j b ∈ SmoothLocusPoints E.ρXbar :=
              height_one_mem_smoothLocus E.ρXbar hdimXbar E.normalXbar h1
            have hy_iso : E.j b ∈ V_iso := E.ν_iso_smooth _ hy_sm
            let yV : V_iso.toScheme := ⟨E.j b, hy_iso⟩
            let s' : E.S := g_iso yV
            have hs'_eq : E.ν s' = E.j b := by
              have h := Scheme.Hom.comp_apply g_iso E.ν yV
              rw [hg_iso_comp] at h; exact h.symm
            have hs'_ht : Order.height s' = 1 :=
              (E.ρS.height_eq_of_isOpenImmersion g_iso yV).trans
                ((E.ρXbar.height_eq_of_isOpenImmersion V_iso.ι yV).symm.trans h1)
            have hs_eq_s' : s = s' := by
              have hmem : s ∈ (⇑E.ν) ⁻¹' {E.ν s'} := Set.mem_preimage.mpr (hs_eq.trans hs'_eq.symm)
              rw [DML.Extension.fibre_singleton_of_isoLocus E.ν s' (hs'_eq.symm ▸ hy_iso)] at hmem
              exact Set.mem_singleton_iff.mp hmem
            exact hs_not_dom (hs_eq_s' ▸ E.dom_contains_height_one s' hs'_ht))
    have hpre : ({b} : Set X) = (⇑E.j) ⁻¹' ({E.j b} : Set E.Xbar) := by
      ext z; simp [E.j.isEmbedding.injective.eq_iff]
    rw [hpre]; exact hcl_Xbar.preimage E.j.continuous
  -- Step 2: Build the open immersions `g₁ : (j ⁻¹ᵁ isoLocus ν) ⟶ S` and `i₀ : U_open ⟶ S`,
  -- extending `i₀ ≫ E.ρS' = iX ≫ E.π'` from the dense open `iX ⁻¹ᵁ U_j` to all of `U_open`.
  obtain ⟨U_j, g_j, hU_j_ne, hg_j_open, (hg_j_comp_ν : g_j ≫ E.ν = U_j.ι ≫ E.j), hg_j_over'⟩ := E.open_over_S'
  have : IsOpenImmersion g_j := hg_j_open
  let U₁ : X.Opens := E.j ⁻¹ᵁ V_iso
  have : Nonempty U₁.toScheme := ⟨⟨genericPoint X, by
    change E.j (genericPoint X) ∈ isoLocus E.ν
    rw [E.j.genericPoint_map]; exact E.birat_ν.genericPoint_mem_isoLocus⟩⟩
  have : AlgebraicGeometry.IsIntegral U₁.toScheme := isIntegral_of_isOpenImmersion U₁.ι
  let g₁ : U₁.toScheme ⟶ E.S := (E.j ∣_ V_iso) ≫ e_iso.inv ≫ U_iso.ι
  have : IsOpenImmersion g₁ :=
    MorphismProperty.comp_mem (W := @IsOpenImmersion) _ _
      inferInstance (MorphismProperty.comp_mem (W := @IsOpenImmersion) _ _ inferInstance inferInstance)
  have hg₁_comp_ν : g₁ ≫ E.ν = U₁.ι ≫ E.j := by
    dsimp only [g₁]
    rw [Category.assoc, Category.assoc, ← he_iso_fac, Iso.inv_hom_id_assoc, morphismRestrict_ι]
  have hg₁_over : g₁ ≫ E.ρS = U₁.ι ≫ π := by
    rw [← E.hν, ← Category.assoc, hg₁_comp_ν, Category.assoc, E.hj]
  let U_open : U₁.toScheme.Opens := g₁ ⁻¹ᵁ E.R.dom
  let i₀ : U_open.toScheme ⟶ E.S := U_open.ι ≫ g₁
  let iX : U_open.toScheme ⟶ X := U_open.ι ≫ U₁.ι
  have : IsOpenImmersion i₀ :=
    MorphismProperty.comp_mem (W := @IsOpenImmersion) U_open.ι g₁ inferInstance inferInstance
  have : IsOpenImmersion iX :=
    MorphismProperty.comp_mem (W := @IsOpenImmersion) U_open.ι U₁.ι inferInstance inferInstance
  have hi₀_over : i₀ ≫ E.ρS = iX ≫ π := by
    dsimp only [i₀, iX]; rw [Category.assoc, hg₁_over, ← Category.assoc]
  have hi₀_comp_ν : i₀ ≫ E.ν = iX ≫ E.j := by
    dsimp only [i₀, iX]; rw [Category.assoc, hg₁_comp_ν, ← Category.assoc]
  have hgen_V_pt : g_iso ⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩ = genericPoint E.S := by
    have hν_eq : E.ν (g_iso ⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩) =
        E.ν (genericPoint E.S) := by
      have h1 := Scheme.Hom.comp_apply g_iso E.ν ⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩
      rw [hg_iso_comp] at h1
      exact h1.symm.trans E.ν.genericPoint_map.symm
    have hmem : g_iso ⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩ ∈
        (⇑E.ν) ⁻¹' {E.ν (genericPoint E.S)} := Set.mem_preimage.mpr hν_eq
    have hgen_iso : E.ν (genericPoint E.S) ∈ isoLocus E.ν := by
      rw [E.ν.genericPoint_map]; exact E.birat_ν.genericPoint_mem_isoLocus
    rw [DML.Extension.fibre_singleton_of_isoLocus E.ν (genericPoint E.S) hgen_iso] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hU_open_nonempty : (U_open : Set U₁.toScheme).Nonempty := by
    have hgen_X_mem : genericPoint X ∈ U₁ := by
      change E.j (genericPoint X) ∈ isoLocus E.ν
      rw [E.j.genericPoint_map]; exact E.birat_ν.genericPoint_mem_isoLocus
    refine ⟨⟨genericPoint X, hgen_X_mem⟩, ?_⟩
    change g₁ ⟨genericPoint X, hgen_X_mem⟩ ∈ E.R.dom
    let xV : V_iso.toScheme := ⟨genericPoint E.Xbar, E.birat_ν.genericPoint_mem_isoLocus⟩
    have hg₁_eq : g₁ ⟨genericPoint X, hgen_X_mem⟩ = g_iso xV := by
      have h1 : E.ν (g₁ ⟨genericPoint X, hgen_X_mem⟩) = genericPoint E.Xbar := by
        have h := Scheme.Hom.comp_apply g₁ E.ν ⟨genericPoint X, hgen_X_mem⟩
        rw [hg₁_comp_ν] at h
        change E.j (genericPoint X) = E.ν (g₁ ⟨genericPoint X, hgen_X_mem⟩) at h
        exact h.symm.trans E.j.genericPoint_map
      have h2 : E.ν (g_iso xV) = genericPoint E.Xbar := by
        have h := Scheme.Hom.comp_apply g_iso E.ν xV
        rw [hg_iso_comp] at h; exact h.symm
      have hmem : g₁ ⟨genericPoint X, hgen_X_mem⟩ ∈ (⇑E.ν) ⁻¹' {E.ν (g_iso xV)} :=
        Set.mem_preimage.mpr (h1.trans h2.symm)
      have hxV_iso : E.ν (g_iso xV) ∈ isoLocus E.ν := h2.symm ▸ E.birat_ν.genericPoint_mem_isoLocus
      rw [DML.Extension.fibre_singleton_of_isoLocus E.ν (g_iso xV) hxV_iso] at hmem
      exact Set.mem_singleton_iff.mp hmem
    rw [hg₁_eq, hgen_V_pt]; exact hgen_S_mem
  have : Nonempty U_open.toScheme := hU_open_nonempty.to_subtype
  have : AlgebraicGeometry.IsIntegral U_open.toScheme := isIntegral_of_isOpenImmersion U_open.ι
  have : IsDominant i₀ := isDominant_of_isOpenImmersion i₀
  have hi₀_over' : i₀ ≫ E.ρS' = iX ≫ E.π' := by
    have hover_K : (i₀ ≫ E.ρS') ≫ E.eK = (iX ≫ E.π') ≫ E.eK := by
      dsimp only [iX]
      rw [Category.assoc, E.hρS', hi₀_over]; simp only [Category.assoc, E.hπ']; rfl
    have : IsDominant iX := isDominant_of_isOpenImmersion iX
    have hgen_Uj : genericPoint X ∈ U_j :=
      (genericPoint_specializes hU_j_ne.choose).mem_open U_j.isOpen hU_j_ne.choose_spec
    let W_j : U_open.toScheme.Opens := iX ⁻¹ᵁ U_j
    have hgen_Wj : genericPoint U_open.toScheme ∈ W_j := by
      change iX (genericPoint U_open.toScheme) ∈ U_j
      rw [iX.genericPoint_map]; exact hgen_Uj
    have : Nonempty W_j.toScheme := ⟨⟨genericPoint U_open.toScheme, hgen_Wj⟩⟩
    have : AlgebraicGeometry.IsIntegral W_j.toScheme := isIntegral_of_isOpenImmersion W_j.ι
    have : IsDominant W_j.ι := isDominant_of_isOpenImmersion W_j.ι
    let w_Uj : W_j.toScheme ⟶ U_j.toScheme :=
      IsOpenImmersion.lift U_j.ι (W_j.ι ≫ iX) (by rintro _ ⟨w, rfl⟩; exact ⟨⟨(W_j.ι ≫ iX) w, w.2⟩, rfl⟩)
    have hw_Uj_fac : w_Uj ≫ U_j.ι = W_j.ι ≫ iX := IsOpenImmersion.lift_fac U_j.ι (W_j.ι ≫ iX) _
    have h_on_Wj : W_j.ι ≫ (i₀ ≫ E.ρS') = W_j.ι ≫ (iX ≫ E.π') := by
      have h_eq_ν : W_j.ι ≫ i₀ = w_Uj ≫ g_j := by
        have h2 : (W_j.ι ≫ i₀) ≫ E.ν = (w_Uj ≫ g_j) ≫ E.ν := by
          calc (W_j.ι ≫ i₀) ≫ E.ν
              = (W_j.ι ≫ iX) ≫ E.j := by simp only [Category.assoc, hi₀_comp_ν]
            _ = (w_Uj ≫ U_j.ι) ≫ E.j := by rw [hw_Uj_fac]
            _ = (w_Uj ≫ g_j) ≫ E.ν := by simp only [Category.assoc, hg_j_comp_ν]
        have hmem1 : ∀ w : W_j.toScheme, (W_j.ι ≫ i₀) w ∈ U_iso := fun w => by
          change E.ν (i₀ (W_j.ι w)) ∈ V_iso
          have ha : E.ν ((W_j.ι ≫ i₀) w) = E.j ((W_j.ι ≫ iX) w) := by
            have := Scheme.Hom.comp_apply (W_j.ι ≫ i₀) E.ν w
            rw [Category.assoc, hi₀_comp_ν] at this
            exact this.symm
          change E.ν ((W_j.ι ≫ i₀) w) ∈ V_iso
          rw [ha]; exact (W_j.ι w).1.2
        have hmem2 : ∀ w : W_j.toScheme, (w_Uj ≫ g_j) w ∈ U_iso := fun w => by
          change E.ν (g_j (w_Uj w)) ∈ V_iso
          have ha : E.ν ((w_Uj ≫ g_j) w) = E.j ((W_j.ι ≫ iX) w) := by
            calc E.ν ((w_Uj ≫ g_j) w) = ((w_Uj ≫ g_j) ≫ E.ν) w := (Scheme.Hom.comp_apply _ _ _).symm
              _ = (w_Uj ≫ (g_j ≫ E.ν)) w := by rw [Category.assoc]
              _ = ((W_j.ι ≫ iX) ≫ E.j) w := by rw [hg_j_comp_ν, ← Category.assoc, hw_Uj_fac]
              _ = E.j ((W_j.ι ≫ iX) w) := Scheme.Hom.comp_apply _ _ _
          change E.ν ((w_Uj ≫ g_j) w) ∈ V_iso
          rw [ha]; exact (W_j.ι w).1.2
        let a_iso : W_j.toScheme ⟶ U_iso.toScheme :=
          IsOpenImmersion.lift U_iso.ι (W_j.ι ≫ i₀) (by rintro _ ⟨w, rfl⟩; exact ⟨⟨(W_j.ι ≫ i₀) w, hmem1 w⟩, rfl⟩)
        let b_iso : W_j.toScheme ⟶ U_iso.toScheme :=
          IsOpenImmersion.lift U_iso.ι (w_Uj ≫ g_j) (by rintro _ ⟨w, rfl⟩; exact ⟨⟨(w_Uj ≫ g_j) w, hmem2 w⟩, rfl⟩)
        have ha_fac : a_iso ≫ U_iso.ι = W_j.ι ≫ i₀ := IsOpenImmersion.lift_fac U_iso.ι _ _
        have hb_fac : b_iso ≫ U_iso.ι = w_Uj ≫ g_j := IsOpenImmersion.lift_fac U_iso.ι _ _
        have hab_iso : a_iso ≫ (U_iso.ι ≫ E.ν) = b_iso ≫ (U_iso.ι ≫ E.ν) := by
          rw [← Category.assoc, ← Category.assoc, ha_fac, hb_fac]; exact h2
        have hιν : IsOpenImmersion (U_iso.ι ≫ E.ν) := by
          rw [← morphismRestrict_ι E.ν V_iso]; infer_instance
        have hab : a_iso = b_iso := (cancel_mono (U_iso.ι ≫ E.ν)).mp hab_iso
        rw [← ha_fac, ← hb_fac, hab]
      rw [← Category.assoc, h_eq_ν, Category.assoc, hg_j_over', ← Category.assoc, hw_Uj_fac, Category.assoc]
    exact ext_of_isDominant_of_isSeparated E.eK hover_K W_j.ι h_on_Wj
  -- Step 3: Transfer `FieldDML π f hf` via the finite bad set `B`.
  intro L _ P z Y hY
  let zL : Sp L := Classical.ofNonempty
  let e : Sp L ⟶ Sp K := P ≫ π
  let x : ℕ → X := fun n => (P ≫ morphismIterate f n) zL
  have hx_step : ∀ n : ℕ, f (x n) = x (n + 1) := fun n => by
    dsimp only [x]
    have hiter : morphismIterate f (n + 1) = morphismIterate f n ≫ f := by
      simp only [morphismIterate]
    rw [hiter]
    exact (Scheme.Hom.comp_apply (P ≫ morphismIterate f n) f zL).symm
  -- Split on whether the orbit eventually avoids the finite bad set `B`.
  by_cases havoid : ∃ N : ℕ, ∀ n ≥ N, x n ∉ B
  · -- Case 1: Eventually avoids `B`, so the tail lifts to a `StepByStepOrbit` on `E.S`.
    obtain ⟨N, hN⟩ := havoid
    have hmem_U₁ : ∀ k : ℕ, x (N + k) ∈ U₁ := fun k => by
      have hnotB := hN (N + k) (Nat.le_add_right N k)
      have hnotZ1 : E.j (x (N + k)) ∉ Z₁ := fun h => hnotB (Or.inl h)
      exact E.ν_iso_smooth _ (not_not.mp hnotZ1)
    have hmem_Uopen : ∀ k : ℕ, (⟨x (N + k), hmem_U₁ k⟩ : U₁.toScheme) ∈ U_open := fun k => by
      have hnotB := hN (N + k) (Nat.le_add_right N k)
      have hnotZ2 : E.j (x (N + k)) ∉ Z₂ := fun h => hnotB (Or.inr h)
      by_contra hnot_dom
      apply hnotZ2
      refine ⟨g₁ ⟨x (N + k), hmem_U₁ k⟩, hnot_dom, ?_⟩
      have h1 := Scheme.Hom.comp_apply g₁ E.ν ⟨x (N + k), hmem_U₁ k⟩
      rw [hg₁_comp_ν] at h1
      exact h1.symm
    let pts : ℕ → E.S := fun k => g₁ ⟨x (N + k), hmem_U₁ k⟩
    have hpts_in : ∀ k : ℕ, pts k ∈ E.R.dom := hmem_Uopen
    have hpts_ν : ∀ k : ℕ, E.ν (pts k) = E.j (x (N + k)) := fun k => by
      have h1 := Scheme.Hom.comp_apply g₁ E.ν ⟨x (N + k), hmem_U₁ k⟩
      rw [hg₁_comp_ν] at h1; exact h1.symm
    have hpts_step : ∀ k : ℕ, E.R.fDom ⟨pts k, hpts_in k⟩ = pts (k + 1) := fun k => by
      have hcomp : E.ν (E.R.fDom ⟨pts k, hpts_in k⟩) = E.j (x (N + (k + 1))) := by
        rw [show N + (k + 1) = (N + k) + 1 from by omega, ← hx_step (N + k)]
        exact E.compat hf (pts k) (hpts_in k) (x (N + k)) ((hpts_ν k).symm ▸ hmem_U₁ k) (hpts_ν k)
      let y' : E.Xbar := E.j (x (N + (k + 1)))
      have hy' : y' ∈ V_iso := hmem_U₁ (k + 1)
      have hpt_iso : E.ν (pts (k + 1)) ∈ V_iso := (hpts_ν (k + 1)).symm ▸ hy'
      have hcomp' : E.ν (E.R.fDom ⟨pts k, hpts_in k⟩) = y' := hcomp
      have hs'_mem : E.R.fDom ⟨pts k, hpts_in k⟩ ∈ U_iso := by
        show E.ν (E.R.fDom ⟨pts k, hpts_in k⟩) ∈ V_iso
        exact hcomp'.symm ▸ hy'
      have hs2_mem : pts (k + 1) ∈ U_iso := by
        show E.ν (pts (k + 1)) ∈ V_iso
        exact hpt_iso
      let s1 : U_iso.toScheme := ⟨E.R.fDom ⟨pts k, hpts_in k⟩, hs'_mem⟩
      let s2 : U_iso.toScheme := ⟨pts (k + 1), hs2_mem⟩
      have he_eq : e_iso.hom s1 = e_iso.hom s2 := by
        apply V_iso.ι.isEmbedding.injective
        have h1 := Scheme.Hom.comp_apply e_iso.hom V_iso.ι s1
        have h2 := Scheme.Hom.comp_apply e_iso.hom V_iso.ι s2
        rw [he_iso_fac] at h1 h2
        change E.ν s1.1 = V_iso.ι (e_iso.hom s1) at h1
        change E.ν s2.1 = V_iso.ι (e_iso.hom s2) at h2
        exact h1.symm.trans ((hcomp.trans (hpts_ν (k + 1)).symm).trans h2)
      have hs12 : s1 = s2 := e_iso.hom.injective he_eq
      exact congrArg Subtype.val hs12
    let j₀_dom : U_open.toScheme ⟶ E.R.dom.toScheme :=
      IsOpenImmersion.lift E.R.dom.ι i₀ (by
        rintro _ ⟨u, rfl⟩
        exact ⟨⟨i₀ u, u.2⟩, rfl⟩)
    have hj₀_dom_fac : j₀_dom ≫ E.R.dom.ι = i₀ :=
      IsOpenImmersion.lift_fac E.R.dom.ι i₀ _
    have hj₀_dom_open : IsOpenImmersion j₀_dom := by
      have hi : IsOpenImmersion (j₀_dom ≫ E.R.dom.ι) := by rw [hj₀_dom_fac]; infer_instance
      exact IsOpenImmersion.of_comp j₀_dom E.R.dom.ι
    have : Nonempty E.U₀.toScheme := E.nonempty_U₀.to_subtype
    have : IsDominant iX := isDominant_of_isOpenImmersion iX
    have : IsDominant E.g₀ := isDominant_of_isOpenImmersion E.g₀
    have : IsSeparated E.ν := IsSeparated.of_comp E.ν E.ρXbar
    let W₀ : E.U₀.toScheme.Opens := E.g₀ ⁻¹ᵁ U₁
    have hgen_W₀ : genericPoint E.U₀.toScheme ∈ W₀ := by
      change E.g₀ (genericPoint E.U₀.toScheme) ∈ U₁
      rw [E.g₀.genericPoint_map]
      change E.j (genericPoint X) ∈ isoLocus E.ν
      rw [E.j.genericPoint_map]; exact E.birat_ν.genericPoint_mem_isoLocus
    let W_open : U_open.toScheme.Opens :=
      ⟨(⇑iX) ⁻¹' ((⇑E.g₀) '' ((W₀ : E.U₀.toScheme.Opens) : Set E.U₀.toScheme)),
        (E.g₀.isOpenEmbedding.isOpenMap _ W₀.isOpen).preimage iX.continuous⟩
    have hW_open_nonempty : (W_open : Set U_open.toScheme).Nonempty := by
      refine ⟨genericPoint U_open.toScheme, ?_⟩
      change iX (genericPoint U_open.toScheme) ∈
        (⇑E.g₀) '' ((W₀ : E.U₀.toScheme.Opens) : Set E.U₀.toScheme)
      rw [iX.genericPoint_map, ← E.g₀.genericPoint_map]
      exact ⟨genericPoint E.U₀.toScheme, hgen_W₀, rfl⟩
    have : Nonempty W_open.toScheme := hW_open_nonempty.to_subtype
    have : AlgebraicGeometry.IsIntegral W_open.toScheme := isIntegral_of_isOpenImmersion W_open.ι
    have : IsDominant W_open.ι := isDominant_of_isOpenImmersion W_open.ι
    let w_g : W_open.toScheme ⟶ E.U₀.toScheme :=
      IsOpenImmersion.lift E.g₀ (W_open.ι ≫ iX) (by
        rintro _ ⟨w, rfl⟩
        obtain ⟨u₀, _, hu₀_eq⟩ := w.2
        exact ⟨u₀, hu₀_eq⟩)
    have hw_g_fac : w_g ≫ E.g₀ = W_open.ι ≫ iX :=
      IsOpenImmersion.lift_fac E.g₀ (W_open.ι ≫ iX) _
    have hw_eq_dom : W_open.ι ≫ j₀_dom = w_g ≫ E.u₀ := by
      have h_over_ν : (W_open.ι ≫ j₀_dom ≫ E.R.dom.ι) ≫ E.ν =
          (w_g ≫ E.u₀ ≫ E.R.dom.ι) ≫ E.ν := by
        calc (W_open.ι ≫ j₀_dom ≫ E.R.dom.ι) ≫ E.ν
            = W_open.ι ≫ (j₀_dom ≫ E.R.dom.ι) ≫ E.ν := by simp only [Category.assoc]
          _ = (W_open.ι ≫ iX) ≫ E.j := by
                rw [hj₀_dom_fac, hi₀_comp_ν]; simp only [Category.assoc]
          _ = w_g ≫ (E.g₀ ≫ E.j) := by rw [← hw_g_fac]; simp only [Category.assoc]
          _ = (w_g ≫ E.u₀ ≫ E.R.dom.ι) ≫ E.ν := by rw [← E.u₀_fac]; simp only [Category.assoc]
      have hU_iso_mem : ∀ w : W_open.toScheme, (W_open.ι ≫ i₀) w ∈ U_iso := fun w => by
        change E.ν (i₀ (W_open.ι w)) ∈ V_iso
        have h1 : (W_open.ι ≫ i₀ ≫ E.ν) w = E.ν (i₀ (W_open.ι w)) :=
          (Scheme.Hom.comp_apply W_open.ι i₀ w) ▸ rfl
        have h2 : (W_open.ι ≫ i₀ ≫ E.ν) w = E.j (iX (W_open.ι w)) := by
          have h3 : W_open.ι ≫ i₀ ≫ E.ν = W_open.ι ≫ iX ≫ E.j := by rw [hi₀_comp_ν]
          rw [h3, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        rw [← h1, h2]; exact (W_open.ι w).1.2
      have hW_u₀_mem : ∀ w : W_open.toScheme, (w_g ≫ E.u₀ ≫ E.R.dom.ι) w ∈ U_iso := fun w => by
        change E.ν ((E.u₀ ≫ E.R.dom.ι) (w_g w)) ∈ V_iso
        have h3 : w_g ≫ (E.u₀ ≫ E.R.dom.ι) ≫ E.ν = W_open.ι ≫ iX ≫ E.j := by
          calc w_g ≫ (E.u₀ ≫ E.R.dom.ι) ≫ E.ν
              = (w_g ≫ E.u₀) ≫ (E.R.dom.ι ≫ E.ν) := by simp only [Category.assoc]
            _ = w_g ≫ (E.u₀ ≫ E.R.dom.ι ≫ E.ν) := by simp only [Category.assoc]
            _ = (w_g ≫ E.g₀) ≫ E.j := by rw [E.u₀_fac]; simp only [Category.assoc]
            _ = (W_open.ι ≫ iX) ≫ E.j := by rw [hw_g_fac]
            _ = W_open.ι ≫ iX ≫ E.j := by simp only [Category.assoc]
        have h1 : ((E.u₀ ≫ E.R.dom.ι) ≫ E.ν) (w_g w) = (W_open.ι ≫ iX ≫ E.j) w := by
          have ht := Scheme.Hom.comp_apply w_g ((E.u₀ ≫ E.R.dom.ι) ≫ E.ν) w
          rw [h3] at ht; exact ht.symm
        have h2 : ((E.u₀ ≫ E.R.dom.ι) ≫ E.ν) (w_g w) = E.ν ((E.u₀ ≫ E.R.dom.ι) (w_g w)) := rfl
        have h4 : (W_open.ι ≫ iX ≫ E.j) w = E.j (iX (W_open.ι w)) :=
          (Scheme.Hom.comp_apply W_open.ι (iX ≫ E.j) w).trans (Scheme.Hom.comp_apply iX E.j (W_open.ι w))
        rw [← h2, h1, h4]; exact (W_open.ι w).1.2
      let a_dom : W_open.toScheme ⟶ U_iso.toScheme :=
        IsOpenImmersion.lift U_iso.ι (W_open.ι ≫ j₀_dom ≫ E.R.dom.ι) (by
          rintro _ ⟨w, rfl⟩
          exact ⟨⟨(W_open.ι ≫ i₀) w, hU_iso_mem w⟩, by
            change i₀ (W_open.ι w) = (j₀_dom ≫ E.R.dom.ι) (W_open.ι w)
            rw [hj₀_dom_fac]⟩)
      let b_dom : W_open.toScheme ⟶ U_iso.toScheme :=
        IsOpenImmersion.lift U_iso.ι (w_g ≫ E.u₀ ≫ E.R.dom.ι) (by
          rintro _ ⟨w, rfl⟩; exact ⟨⟨(w_g ≫ E.u₀ ≫ E.R.dom.ι) w, hW_u₀_mem w⟩, rfl⟩)
      have ha_fac : a_dom ≫ U_iso.ι = W_open.ι ≫ j₀_dom ≫ E.R.dom.ι :=
        IsOpenImmersion.lift_fac U_iso.ι _ _
      have hb_fac : b_dom ≫ U_iso.ι = w_g ≫ E.u₀ ≫ E.R.dom.ι :=
        IsOpenImmersion.lift_fac U_iso.ι _ _
      have hab_iso : a_dom ≫ (U_iso.ι ≫ E.ν) = b_dom ≫ (U_iso.ι ≫ E.ν) := by
        rw [← Category.assoc, ← Category.assoc, ha_fac, hb_fac]; exact h_over_ν
      have hιν : IsOpenImmersion (U_iso.ι ≫ E.ν) := by
        rw [← morphismRestrict_ι E.ν V_iso]; infer_instance
      have hab : a_dom = b_dom := (cancel_mono (U_iso.ι ≫ E.ν)).mp hab_iso
      exact (cancel_mono E.R.dom.ι).mp (by rw [Category.assoc, Category.assoc, ← ha_fac, ← hb_fac, hab])
    have h_compat_Uopen : j₀_dom ≫ E.R.fDom ≫ E.ν = iX ≫ f ≫ E.j := by
      have h_over_ρ : (j₀_dom ≫ E.R.fDom ≫ E.ν) ≫ E.ρXbar = (iX ≫ f ≫ E.j) ≫ E.ρXbar := by
        calc (j₀_dom ≫ E.R.fDom ≫ E.ν) ≫ E.ρXbar
            = j₀_dom ≫ (E.R.fDom ≫ E.ρS) := by
                rw [Category.assoc, Category.assoc, E.hν]
          _ = (j₀_dom ≫ E.R.dom.ι) ≫ E.ρS := by
                calc j₀_dom ≫ (E.R.fDom ≫ E.ρS)
                    = j₀_dom ≫ ((E.R.fDom ≫ E.ρS') ≫ E.eK) := by rw [← E.hρS']; rfl
                  _ = (j₀_dom ≫ E.R.dom.ι) ≫ E.ρS := by
                        rw [E.R.fDom_over, Category.assoc, E.hρS']
                        simp only [Category.assoc]
          _ = iX ≫ π := by rw [hj₀_dom_fac, hi₀_over]
          _ = (iX ≫ f) ≫ (E.j ≫ E.ρXbar) := by
                rw [E.hj, Category.assoc iX f, hf]
          _ = (iX ≫ f ≫ E.j) ≫ E.ρXbar := by simp only [Category.assoc]
      have h_on_W : W_open.ι ≫ (j₀_dom ≫ E.R.fDom ≫ E.ν) = W_open.ι ≫ (iX ≫ f ≫ E.j) := by
        calc W_open.ι ≫ j₀_dom ≫ E.R.fDom ≫ E.ν
            = (W_open.ι ≫ j₀_dom) ≫ E.R.fDom ≫ E.ν := by simp only [Category.assoc]
          _ = w_g ≫ E.u₀ ≫ E.R.fDom ≫ E.ν := by rw [hw_eq_dom, Category.assoc]
          _ = w_g ≫ E.g₀ ≫ f ≫ E.j := by rw [E.f_compat_mor]
          _ = W_open.ι ≫ iX ≫ f ≫ E.j := by rw [← Category.assoc, hw_g_fac, Category.assoc]
      exact ext_of_isDominant_of_isSeparated E.ρXbar h_over_ρ W_open.ι h_on_W
    let P_lift : ℕ → (Sp L ⟶ U_open.toScheme) := fun k =>
      IsOpenImmersion.lift iX (P ≫ morphismIterate f (N + k)) (by
        rintro _ ⟨w, rfl⟩
        refine ⟨⟨⟨x (N + k), hmem_U₁ k⟩, hmem_Uopen k⟩, ?_⟩
        rw [Subsingleton.elim w zL]; rfl)
    have hPlift_fac : ∀ k : ℕ, P_lift k ≫ iX = P ≫ morphismIterate f (N + k) := fun k =>
      IsOpenImmersion.lift_fac iX (P ≫ morphismIterate f (N + k)) _
    let P_S : ℕ → (Sp L ⟶ E.S) := fun k => P_lift k ≫ i₀
    have hPS : ∀ k : ℕ, P_S k ≫ E.ρS = e := fun k => by
      dsimp only [P_S, e]
      rw [Category.assoc, hi₀_over, ← Category.assoc, hPlift_fac k,
        Category.assoc, iterate_over f π hf (N + k)]
    let P_dom : ℕ → (Sp L ⟶ E.R.dom.toScheme) := fun k => P_lift k ≫ j₀_dom
    have horb : DML.RationalSurface.IsBaseChangeOrbit E.R.fDom e P_S := fun k => by
      refine ⟨P_dom k, ?_, ?_⟩
      · dsimp only [P_dom, P_S]; rw [Category.assoc, hj₀_dom_fac]
      · have h_comp_ν : (P_dom k ≫ E.R.fDom) ≫ E.ν = P_S (k + 1) ≫ E.ν := by
          dsimp only [P_dom, P_S]
          calc (P_lift k ≫ j₀_dom) ≫ E.R.fDom ≫ E.ν
              = P_lift k ≫ (j₀_dom ≫ E.R.fDom ≫ E.ν) := by simp only [Category.assoc]
            _ = P_lift k ≫ iX ≫ f ≫ E.j := by rw [h_compat_Uopen]
            _ = (P ≫ morphismIterate f (N + k)) ≫ f ≫ E.j := by
                rw [← Category.assoc, hPlift_fac k, Category.assoc]
            _ = (P ≫ morphismIterate f (N + (k + 1))) ≫ E.j := by
                have hiter : morphismIterate f (N + k) ≫ f = morphismIterate f (N + (k + 1)) := by
                  have hidx : N + (k + 1) = (N + k) + 1 := by omega
                  rw [hidx]; simp only [morphismIterate]
                rw [Category.assoc P (morphismIterate f (N + k)),
                  ← Category.assoc (morphismIterate f (N + k)) f, hiter, ← Category.assoc]
            _ = (P_lift (k + 1) ≫ iX) ≫ E.j := by rw [hPlift_fac (k + 1)]
            _ = P_lift (k + 1) ≫ i₀ ≫ E.ν := by rw [Category.assoc, ← hi₀_comp_ν, Category.assoc]
        have hPdom_pt_eq : P_dom k zL = ⟨pts k, hpts_in k⟩ := by
          apply E.R.dom.ι.isEmbedding.injective
          have h1 := Scheme.Hom.comp_apply (P_dom k) E.R.dom.ι zL
          dsimp only [P_dom]
          rw [Category.assoc, hj₀_dom_fac] at h1
          have h2 : P_S k zL = pts k := by
            dsimp only [P_S, pts]
            rw [Scheme.Hom.comp_apply]
            have h3 : P_lift k zL = ⟨⟨x (N + k), hmem_U₁ k⟩, hmem_Uopen k⟩ := by
              apply iX.isEmbedding.injective
              have h4 := Scheme.Hom.comp_apply (P_lift k) iX zL
              rw [hPlift_fac k] at h4; exact h4.symm
            rw [h3]; rfl
          change P_S k zL = (P_dom k zL).1 at h1
          rw [h2] at h1; exact h1.symm
        have hPdom_step : (P_dom k ≫ E.R.fDom) zL = pts (k + 1) := by
          rw [Scheme.Hom.comp_apply, hPdom_pt_eq]; exact hpts_step k
        have hPS_step : P_S (k + 1) zL = pts (k + 1) := by
          dsimp only [P_S, pts]
          rw [Scheme.Hom.comp_apply]
          have h3 : P_lift (k + 1) zL = ⟨⟨x (N + (k + 1)), hmem_U₁ (k + 1)⟩, hmem_Uopen (k + 1)⟩ := by
            apply iX.isEmbedding.injective
            have h4 := Scheme.Hom.comp_apply (P_lift (k + 1)) iX zL
            rw [hPlift_fac (k + 1)] at h4; exact h4.symm
          rw [h3]; rfl
        have h1_iso : (P_dom k ≫ E.R.fDom) zL ∈ U_iso := by
          show E.ν ((P_dom k ≫ E.R.fDom) zL) ∈ V_iso
          rw [hPdom_step, hpts_ν (k + 1)]; exact hmem_U₁ (k + 1)
        have h2_iso : P_S (k + 1) zL ∈ U_iso := by
          show E.ν (P_S (k + 1) zL) ∈ V_iso
          rw [hPS_step, hpts_ν (k + 1)]; exact hmem_U₁ (k + 1)
        let a_iso : Sp L ⟶ U_iso.toScheme :=
          IsOpenImmersion.lift U_iso.ι (P_dom k ≫ E.R.fDom) (by
            rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w zL]
            exact ⟨⟨(P_dom k ≫ E.R.fDom) zL, h1_iso⟩, rfl⟩)
        let b_iso : Sp L ⟶ U_iso.toScheme :=
          IsOpenImmersion.lift U_iso.ι (P_S (k + 1)) (by
            rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w zL]
            exact ⟨⟨P_S (k + 1) zL, h2_iso⟩, rfl⟩)
        have ha_fac : a_iso ≫ U_iso.ι = P_dom k ≫ E.R.fDom :=
          IsOpenImmersion.lift_fac U_iso.ι (P_dom k ≫ E.R.fDom) _
        have hb_fac : b_iso ≫ U_iso.ι = P_S (k + 1) :=
          IsOpenImmersion.lift_fac U_iso.ι (P_S (k + 1)) _
        have hab_iso : a_iso ≫ (U_iso.ι ≫ E.ν) = b_iso ≫ (U_iso.ι ≫ E.ν) := by
          rw [← Category.assoc, ← Category.assoc, ha_fac, hb_fac, h_comp_ν]
        have hab : a_iso = b_iso := by
          have hιν : IsOpenImmersion (U_iso.ι ≫ E.ν) := by
            rw [← morphismRestrict_ι E.ν V_iso]; infer_instance
          exact (cancel_mono (U_iso.ι ≫ E.ν)).mp hab_iso
        rw [← ha_fac, ← hb_fac, hab]
    -- Descend from `e : Sp L ⟶ Sp K` to `e' := P ≫ E.π' : Sp L ⟶ Sp E.K'`.
    let e' : Sp L ⟶ Sp E.K' := P ≫ E.π'
    have he'_eK : e' ≫ E.eK = e := by
      dsimp only [e', e]; rw [Category.assoc, E.hπ']
    have hPX' : ∀ k : ℕ, (P ≫ morphismIterate f (N + k)) ≫ E.π' = e' := fun k => by
      dsimp only [e']
      rw [Category.assoc, iterate_over f E.π' E.hf_π' (N + k)]
    have hPS' : ∀ k : ℕ, P_S k ≫ E.ρS' = e' := fun k => by
      dsimp only [P_S, e']
      rw [Category.assoc, hi₀_over', ← Category.assoc, hPlift_fac k,
        Category.assoc, iterate_over f E.π' E.hf_π' (N + k)]
    -- Pullback open immersions over `e'` via `W_pb = pullback i₀ (pullback.fst E.ρS' e')`.
    -- Pullback open immersions over `e'` via `W_pb = pullback iX (pullback.fst E.π' e')`.
    let W_pb : Scheme.{0} := pullback iX (pullback.fst E.π' e')
    let p₁ : W_pb ⟶ U_open.toScheme := pullback.fst iX (pullback.fst E.π' e')
    let p₂ : W_pb ⟶ (pullback E.π' e' : Scheme.{0}) := pullback.snd iX (pullback.fst E.π' e')
    have hsq_p₂ : IsPullback p₁ p₂ iX (pullback.fst E.π' e') := .of_hasPullback ..
    let j_S : W_pb ⟶ (pullback E.ρS' e' : Scheme.{0}) :=
      pullback.lift (p₁ ≫ i₀) (p₂ ≫ pullback.snd E.π' e') (by
        calc (p₁ ≫ i₀) ≫ E.ρS'
            = p₁ ≫ (i₀ ≫ E.ρS') := Category.assoc _ _ _
          _ = p₁ ≫ (iX ≫ E.π') := by rw [hi₀_over']
          _ = (p₁ ≫ iX) ≫ E.π' := (Category.assoc _ _ _).symm
          _ = (p₂ ≫ pullback.fst E.π' e') ≫ E.π' := by rw [pullback.condition]
          _ = (p₂ ≫ pullback.snd E.π' e') ≫ e' := by rw [Category.assoc, pullback.condition, Category.assoc])
    have hj_S_fst : j_S ≫ pullback.fst E.ρS' e' = p₁ ≫ i₀ := pullback.lift_fst _ _ _
    have hj_S_snd : j_S ≫ pullback.snd E.ρS' e' = p₂ ≫ pullback.snd E.π' e' := pullback.lift_snd _ _ _
    have hp₂_fst : p₂ ≫ pullback.fst E.π' e' = p₁ ≫ iX := pullback.condition.symm
    have hp₂_snd : p₂ ≫ pullback.snd E.π' e' = j_S ≫ pullback.snd E.ρS' e' := hj_S_snd.symm
    have hsq_S : IsPullback p₁ j_S i₀ (pullback.fst E.ρS' e') := by
      have hinner : ∀ s : PullbackCone i₀ (pullback.fst E.ρS' e'),
          (s.fst ≫ iX) ≫ E.π' = (s.snd ≫ pullback.snd E.ρS' e') ≫ e' := fun s => by
        calc (s.fst ≫ iX) ≫ E.π'
            = s.fst ≫ (iX ≫ E.π') := Category.assoc _ _ _
          _ = s.fst ≫ (i₀ ≫ E.ρS') := by rw [hi₀_over']
          _ = (s.fst ≫ i₀) ≫ E.ρS' := (Category.assoc _ _ _).symm
          _ = (s.snd ≫ pullback.fst E.ρS' e') ≫ E.ρS' := by rw [s.condition]
          _ = (s.snd ≫ pullback.snd E.ρS' e') ≫ e' := by
              rw [Category.assoc, pullback.condition, Category.assoc]
      refine IsPullback.mk (toCommSq := ⟨hj_S_fst.symm⟩) (isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s => pullback.lift s.fst
          (pullback.lift (s.fst ≫ iX) (s.snd ≫ pullback.snd E.ρS' e') (hinner s))
          (pullback.lift_fst _ _ _).symm)
        (fun s => pullback.lift_fst _ _ _)
        (fun s => by
          apply pullback.hom_ext
          · rw [Category.assoc, hj_S_fst, ← Category.assoc, pullback.lift_fst, s.condition]
          · rw [Category.assoc, hj_S_snd, ← Category.assoc, pullback.lift_snd, pullback.lift_snd])
        (fun s m hm1 hm2 => by
          have hm_p₂ : m ≫ p₂ = pullback.lift (s.fst ≫ iX) (s.snd ≫ pullback.snd E.ρS' e') (hinner s) := by
            apply pullback.hom_ext
            · rw [Category.assoc, hp₂_fst, ← Category.assoc, hm1, pullback.lift_fst]
            · rw [Category.assoc, hp₂_snd, ← Category.assoc, hm2, pullback.lift_snd]
          apply pullback.hom_ext
          · rw [hm1, pullback.lift_fst]
          · rw [hm_p₂, pullback.lift_snd])⟩)
    have hj_S_open : IsOpenImmersion j_S := MorphismProperty.of_isPullback hsq_S inferInstance
    let u_Y : (pullback E.π' e' : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
      pullback.lift (pullback.fst E.π' e') (pullback.snd E.π' e')
        (calc pullback.fst E.π' e' ≫ π
            = (pullback.fst E.π' e' ≫ E.π') ≫ E.eK := by rw [Category.assoc, E.hπ']
          _ = (pullback.snd E.π' e' ≫ e') ≫ E.eK := by rw [pullback.condition]
          _ = pullback.snd E.π' e' ≫ e := by rw [Category.assoc, he'_eK])
    let YS' : Set (pullback E.ρS' e' : Scheme.{0}) := closure ((⇑j_S) '' ((⇑(p₂ ≫ u_Y)) ⁻¹' Y))
    have hYS'_cl : IsClosed YS' := isClosed_closure
    have hYS'_pre : (⇑j_S) ⁻¹' YS' = (⇑(p₂ ≫ u_Y)) ⁻¹' Y := by
      have h1 := j_S.isOpenEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image
        (s := (⇑(p₂ ≫ u_Y)) ⁻¹' Y)
      have hcl_Y : IsClosed ((⇑(p₂ ≫ u_Y)) ⁻¹' Y) := hY.preimage (p₂ ≫ u_Y).continuous
      rw [hcl_Y.closure_eq] at h1
      exact h1.symm
    obtain ⟨p, hp, hper⟩ := hR L e' P_S hPS' horb YS' hYS'_cl
    let w_pb : ℕ → (Sp L ⟶ W_pb) := fun k =>
      pullback.lift (P_lift k)
        (DML.RationalSurface.stepPoint E.π' e' (P ≫ morphismIterate f (N + k)) (hPX' k))
        (by rw [hPlift_fac k, DML.RationalSurface.stepPoint, pullback.lift_fst])
    have hw_jS : ∀ k : ℕ,
        w_pb k ≫ j_S = DML.RationalSurface.stepPoint E.ρS' e' (P_S k) (hPS' k) := fun k => by
      apply pullback.hom_ext
      · rw [Category.assoc, hj_S_fst, ← Category.assoc, pullback.lift_fst]
        dsimp only [P_S, DML.RationalSurface.stepPoint]
        rw [pullback.lift_fst]
      · rw [Category.assoc, hj_S_snd, ← Category.assoc, pullback.lift_snd]
        dsimp only [DML.RationalSurface.stepPoint]
        rw [pullback.lift_snd, pullback.lift_snd]
    have hw_p₂ : ∀ k : ℕ,
        w_pb k ≫ p₂ = DML.RationalSurface.stepPoint E.π' e' (P ≫ morphismIterate f (N + k)) (hPX' k) :=
      fun k => pullback.lift_snd _ _ _
    have hiff : ∀ k : ℕ,
        (DML.RationalSurface.stepPoint E.ρS' e' (P_S k) (hPS' k) zL ∈ YS' ↔
          Extension.iteratePoint π f hf P (N + k) z ∈ Y) := fun k => by
      have hpt_S : DML.RationalSurface.stepPoint E.ρS' e' (P_S k) (hPS' k) zL =
          j_S (w_pb k zL) := by
        rw [← Scheme.Hom.comp_apply, hw_jS k]
      have hpt_p₂ : w_pb k zL ∈ (⇑p₂) ⁻¹' ((⇑u_Y) ⁻¹' Y) ↔
          DML.RationalSurface.stepPoint E.π' e' (P ≫ morphismIterate f (N + k)) (hPX' k) zL ∈
            (⇑u_Y) ⁻¹' Y := by
        simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, hw_p₂ k]
      have hpt_Y : DML.RationalSurface.stepPoint E.π' e' (P ≫ morphismIterate f (N + k)) (hPX' k) zL ∈
          (⇑u_Y) ⁻¹' Y ↔ Extension.iteratePoint π f hf P (N + k) z ∈ Y := by
        rw [Set.mem_preimage, ← Scheme.Hom.comp_apply]
        have hstep_uY :
            DML.RationalSurface.stepPoint E.π' e' (P ≫ morphismIterate f (N + k)) (hPX' k) ≫ u_Y =
              Extension.iteratePoint π f hf P (N + k) := by
          apply pullback.hom_ext
          · dsimp only [DML.RationalSurface.stepPoint, u_Y, Extension.iteratePoint]
            rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
          · dsimp only [DML.RationalSurface.stepPoint, u_Y, Extension.iteratePoint]
            rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
        rw [hstep_uY, Subsingleton.elim zL z]
      rw [hpt_S, ← Set.mem_preimage (f := j_S), hYS'_pre, Set.mem_preimage]
      exact hpt_p₂.trans hpt_Y
    have hper_shift : DML.PeriodicTail (fun k => Extension.iteratePoint π f hf P (N + k) z ∈ Y) := by
      refine ⟨p, hp, ?_⟩
      filter_upwards [hper] with k hk
      exact (hiff (k + p)).symm.trans (hk.trans (hiff k))
    exact DML.PeriodicTail.of_shift N (by simpa only [Nat.add_comm N] using hper_shift)
  · -- Case 2: Hits `B` infinitely often. Every point of `B` is closed, so `SB` is finite;
    -- pigeonhole on an infinite strictly-increasing sequence hitting `B` gives a collision
    -- `P ≫ f^[m] = P ≫ f^[k]` (`m < k`), forcing eventual periodicity of `iteratePoint`!
    push Not at havoid
    have hex_hit : ∃ n₀ : ℕ, x n₀ ∈ B := by
      obtain ⟨n₀, _, hn₀⟩ := havoid 0; exact ⟨n₀, hn₀⟩
    obtain ⟨n₀, _⟩ := hex_hit
    let SB : Set (Sp L ⟶ X) :=
      ⋃ b ∈ B, {Q : Sp L ⟶ X | Q zL = b ∧ Q ≫ π = e}
    have hSB_fin : SB.Finite := hB_fin.biUnion fun b hb =>
      finite_morphisms_to_closed_point π e (hB_closed b hb)
    let P_iter : ℕ → (Sp L ⟶ X) := fun n => P ≫ morphismIterate f n
    let nextHit : ℕ → ℕ := fun M => (havoid M).choose
    have hnext_ge : ∀ M : ℕ, M ≤ nextHit M := fun M => (havoid M).choose_spec.1
    have hnext_B : ∀ M : ℕ, x (nextHit M) ∈ B := fun M => (havoid M).choose_spec.2
    let seq : ℕ → ℕ := Nat.rec (nextHit n₀) (fun _ prev => nextHit (prev + 1))
    have hseq_B : ∀ i : ℕ, x (seq i) ∈ B := fun i => by
      cases i with
      | zero => exact hnext_B n₀
      | succ i => exact hnext_B (seq i + 1)
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun i => by
      have hge := hnext_ge (seq i + 1)
      change seq i < nextHit (seq i + 1)
      omega
    have hseq_in : ∀ i : ℕ, P_iter (seq i) ∈ SB := fun i =>
      Set.mem_biUnion (hseq_B i) ⟨rfl, by
        dsimp only [P_iter, e]; rw [Category.assoc, iterate_over f π hf (seq i)]⟩
    have hfin_range : (Set.range (fun i : ℕ => P_iter (seq i))).Finite :=
      hSB_fin.subset (by rintro _ ⟨i, rfl⟩; exact hseq_in i)
    have : Finite (Set.range (fun i : ℕ => P_iter (seq i))) := hfin_range.to_subtype
    obtain ⟨i₁, i₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => (⟨P_iter (seq i), ⟨i, rfl⟩⟩ : Set.range (fun j => P_iter (seq j))))
    have hcol_mor : ∃ m k : ℕ, m < k ∧ P ≫ morphismIterate f m = P ≫ morphismIterate f k := by
      have hP_eq : P_iter (seq i₁) = P_iter (seq i₂) := congrArg Subtype.val heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨seq i₁, seq i₂, hseq_mono hlt, hP_eq⟩
      · exact ⟨seq i₂, seq i₁, hseq_mono hgt, hP_eq.symm⟩
    obtain ⟨m, k, hmk, hP_eq⟩ := hcol_mor
    let p : ℕ := k - m
    have hp : 0 < p := Nat.sub_pos_of_lt hmk
    have hP_per : ∀ d : ℕ, P ≫ morphismIterate f (m + d + p) = P ≫ morphismIterate f (m + d) := by
      intro d
      induction d with
      | zero =>
        have hmk_eq : m + 0 + p = k := by omega
        rw [hmk_eq, Nat.add_zero]; exact hP_eq.symm
      | succ d ih =>
        have h1 : m + (d + 1) + p = (m + d + p) + 1 := by omega
        have h2 : m + (d + 1) = (m + d) + 1 := by omega
        rw [h1, h2]
        have hiter : ∀ n : ℕ, morphismIterate f (n + 1) = morphismIterate f n ≫ f := fun n => by
          simp only [morphismIterate]
        rw [hiter, hiter, ← Category.assoc, ih, Category.assoc]
    refine ⟨p, hp, Filter.eventually_atTop.mpr ⟨m, fun n hn => ?_⟩⟩
    have hmor_eq : Extension.iteratePoint π f hf P (n + p) = Extension.iteratePoint π f hf P n := by
      have hPn := hP_per (n - m)
      have h1 : m + (n - m) + p = n + p := by omega
      have h2 : m + (n - m) = n := by omega
      rw [h1, h2] at hPn
      apply pullback.hom_ext
      · rw [Extension.iteratePoint, pullback.lift_fst, hPn, Extension.iteratePoint, pullback.lift_fst]
      · rw [Extension.iteratePoint, pullback.lift_snd, Extension.iteratePoint, pullback.lift_snd]
    dsimp only
    rw [hmor_eq]

/-- Regular compactification restriction via `fieldDML_of_open_immersion_restriction`. -/
theorem fieldDML_of_regular_compactification_extension
    {K : Type} [Field K] {U S : Scheme.{0}}
    (πU : U ⟶ Sp K) (πS : S ⟶ Sp K)
    (j : U ⟶ S) [IsOpenImmersion j] (hj : j ≫ πS = πU)
    (fU : U ⟶ U) (fS : S ⟶ S) (hfU : fU ≫ πU = πU) (hfS : fS ≫ πS = πS)
    (hcomm : fU ≫ j = j ≫ fS) (hDML : FieldDML πS fS hfS) :
    FieldDML πU fU hfU :=
  fieldDML_of_open_immersion_restriction πU πS j hj fU fS hfU hfS hcomm hDML

/-- Discharging the `λ ≥ δ` branch of Theorem 1.1 from Theorem 1.3(1) & 1.3(3) (`main.tex` 4318–4321). -/
theorem fieldDML_of_rationalExtension_lam_ge_delta
    (B : Theorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hb : ¬ Birat f)
    (E : RationalCompactificationExtension π f)
    (hge : (coverDegree E.R.q : ℝ) ≤ E.R.lam) :
    FieldDML π f hf := by
  have hdeg : 1 < coverDegree E.R.q := one_lt_coverDegree_of_extension π f hf hb E
  have hR : DML.RationalSurface.RationalFieldDML E.R := by
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact theorem_1_3_rational_field_dml B E.R (.lam_gt_delta hgt)
    · exact theorem_1_3_rational_field_dml B E.R (.lam_eq_delta_gt_one heq.symm hdeg)
  exact fieldDML_of_rationalExtension π hdim f hf E hR

/-- Direct `λ < δ` discharge when Theorem 1.3(2) applies to `E.R` itself. -/
theorem fieldDML_of_rationalExtension_lam_lt_delta_of_expanding
    (B : Theorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (E : RationalCompactificationExtension π f)
    (hlt : E.R.lam < (coverDegree E.R.q : ℝ)) :
    FieldDML π f hf :=
  fieldDML_of_rationalExtension π hdim f hf E (theorem_1_3_rational_field_dml B E.R (.lam_lt_delta hlt))

/-- Geometric compactification input (`main.tex` line 4317): every dominant non-birational
endomorphism `f : X ⟶ X` of a normal integral quasi-projective surface (`dim = 2`) over a
finitely generated characteristic-zero field extends (possibly after passing to a finite field
extension `K' / K` on which the smooth projective resolution is geometrically integral) to a
dominant rational self-map `R` on a smooth projective resolution `ν : S ⟶ Xbar` of a normal
projective compactification `j : X ⟶ Xbar`. -/
def NormalCompactificationExtensionProperty : Prop :=
  ∀ {K : Type} [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∀ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X = 2 → (∀ x : X, IsIntegrallyClosed (X.Os x)) →
      ∀ (f : X ⟶ X) [IsDominant f], f ≫ π = π → ¬ Birat f →
        Nonempty (RationalCompactificationExtension π f)

/-- Discharging `HigherDegreeNormalSurfaceDML` directly from `Theorem13Bridges` and
`NormalCompactificationExtensionProperty` (`main.tex` 4316–4326): the `λ < δ` expanding branch
is discharged directly by `Theorem13Bridges.expanding` without a separate redundant open-surface
collision bridge. -/
theorem higherDegreeNormalSurfaceDML_of_theorem13
    (B : Theorem13Bridges)
    (hExt : NormalCompactificationExtensionProperty) :
    HigherDegreeNormalSurfaceDML := by
  intro K _ _ hfg X _ π _ hdim hnorm f _ hf hb
  obtain ⟨E⟩ := hExt hfg π hdim hnorm f hf hb
  rcases lt_or_ge E.R.lam (coverDegree E.R.q : ℝ) with hlt | hge
  · exact fieldDML_of_rationalExtension_lam_lt_delta_of_expanding B π hdim f hf E hlt
  · exact fieldDML_of_rationalExtension_lam_ge_delta B π hdim f hf hb E hge

/-- Minimal Theorem 1.1 bridge constructor from `SmoothPicardCompactificationProperty`,
`Theorem13Bridges`, and `NormalCompactificationExtensionProperty`. -/
theorem theorem11Bridges_of_smoothPicard_and_theorem13
    (hpic : SmoothPicardCompactificationProperty)
    (B : Theorem13Bridges)
    (hExt : NormalCompactificationExtensionProperty) :
    QuasiProjectiveSurfaceBridges where
  smoothPicard := hpic
  higherDegNormal := higherDegreeNormalSurfaceDML_of_theorem13 B hExt

end Theorem13ToTheorem11

/-! ## Part 2: Unified Bridge Bundle (`FullPaperBridges`, `SharpFullPaperBridges`) -/

section UnifiedBridges

/-- Sharp unified bridge bundle across Theorems 1.1–1.5 (with `SharpTheorem13Bridges` and
§10–§11 `RuledSurfaceReduction` + `NegativeSectionDML` inputs). -/
structure SharpFullPaperBridges : Prop where
  smoothPicard : SmoothPicardCompactificationProperty
  thm13Sharp : SharpTheorem13Bridges
  normalCompactification : NormalCompactificationExtensionProperty
  castelnuovo : CastelnuovoContractibility
  enriquesManin : EnriquesManinClassification
  curveAutFiniteOrder : CurveAutFiniteOrder
  p1BundleNoNegativeIsProduct : P1BundleNoNegativeIsProduct
  ellipticCoverLift : EllipticCoverEndomorphismLift
  negativeCanonicalIsP1 : NegativeCanonicalIsP1
  negativeSectionAffineComplement : NegativeSectionAffineComplementDML
  ampleGapNoChainField : AmpleGapNoChainFieldDML
  eigenValuation : EigenValuationExistence
  affinePlane : AffinePlaneDML

/-- Canonical unified bridge bundle across Theorems 1.1–1.5 (with `Theorem13Bridges`). -/
structure FullPaperBridges : Prop where
  smoothPicard : SmoothPicardCompactificationProperty
  thm13 : Theorem13Bridges
  normalCompactification : NormalCompactificationExtensionProperty
  castelnuovo : CastelnuovoContractibility
  enriquesManin : EnriquesManinClassification
  curveAutFiniteOrder : CurveAutFiniteOrder
  p1BundleNoNegativeIsProduct : P1BundleNoNegativeIsProduct
  ellipticCoverLift : EllipticCoverEndomorphismLift
  negativeCanonicalIsP1 : NegativeCanonicalIsP1
  negativeSectionAffineComplement : NegativeSectionAffineComplementDML
  ampleGapNoChainField : AmpleGapNoChainFieldDML
  eigenValuation : EigenValuationExistence
  affinePlane : AffinePlaneDML

theorem SharpFullPaperBridges.toFullPaperBridges (B : SharpFullPaperBridges) :
    FullPaperBridges where
  smoothPicard := B.smoothPicard; thm13 := B.thm13Sharp.toBridges
  normalCompactification := B.normalCompactification
  castelnuovo := B.castelnuovo; enriquesManin := B.enriquesManin
  curveAutFiniteOrder := B.curveAutFiniteOrder
  p1BundleNoNegativeIsProduct := B.p1BundleNoNegativeIsProduct
  ellipticCoverLift := B.ellipticCoverLift; negativeCanonicalIsP1 := B.negativeCanonicalIsP1
  negativeSectionAffineComplement := B.negativeSectionAffineComplement
  ampleGapNoChainField := B.ampleGapNoChainField
  eigenValuation := B.eigenValuation; affinePlane := B.affinePlane

theorem FullPaperBridges.toMinimalSurfaceExpanding (B : FullPaperBridges) :
    MinimalSurfaceExpandingDML :=
  minimalSurfaceExpandingDML_of_inputs
    B.curveAutFiniteOrder B.p1BundleNoNegativeIsProduct B.ellipticCoverLift
    B.negativeCanonicalIsP1 B.negativeSectionAffineComplement B.ampleGapNoChainField
    B.eigenValuation B.affinePlane

theorem FullPaperBridges.toQuasiProjectiveBridges (B : FullPaperBridges) :
    QuasiProjectiveSurfaceBridges :=
  theorem11Bridges_of_smoothPicard_and_theorem13
    B.smoothPicard B.thm13 B.normalCompactification

end UnifiedBridges

/-! ## Part 3: Master Paper Theorems 1.1–1.6 and Corollary `cor:pcfall` -/

section MasterPaperTheorems

/-- **Theorem 1.1 (`th:qp`) — Quasi-Projective Surfaces** (`HigherDegreeNormalSurfaceDML`
discharged from Theorem 1.3). -/
theorem paper_theorem_1_1 (B : FullPaperBridges) :
    (DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML) ∧
    (∀ (K : Type) [Field K] [CharZero K], DML.QuasiProjectiveDML K) :=
  ⟨⟨thm1_1_surfaceTheorem_of_bridges B.toQuasiProjectiveBridges,
    thm1_1_allQuasiProjectiveDML_of_bridges B.toQuasiProjectiveBridges⟩,
   fun K _ _ => thm1_1_quasiProjectiveDML_of_bridges B.toQuasiProjectiveBridges K⟩

/-- **Theorem 1.1 (`th:qp`) — Sharp-bridge form**. -/
theorem paper_theorem_1_1_of_sharpBridges (B : SharpFullPaperBridges) :
    (DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML) ∧
    (∀ (K : Type) [Field K] [CharZero K], DML.QuasiProjectiveDML K) :=
  paper_theorem_1_1 B.toFullPaperBridges

/-- **Theorem 1.2 (`th:birmor`) — Birational Self-Morphisms of Quasi-Projective Surfaces**. -/
theorem paper_theorem_1_2 (hpic : SmoothPicardCompactificationProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨birat_morphism_field_dml_of_smoothPicard hpic π hdim f hf hb,
   birat_morphism_scheme_dml_of_smoothPicard hpic π hdim f hf hb⟩

/-- **Theorem 1.3 (`th:rat`) — Dominant Rational Self-Maps of Smooth Projective Surfaces**. -/
theorem paper_theorem_1_3 (B : Theorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (R : DML.RationalSurface.DominantRationalSurfaceMap π)
    (hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam) :
    DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R :=
  ⟨theorem_1_3_rational_field_dml B R hcase, theorem_1_3_rational_scheme_dml B R hcase⟩

/-- **Theorem 1.3 (`th:rat`) — Sharp-bridge form**. -/
theorem paper_theorem_1_3_of_sharpBridges (B : SharpTheorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (R : DML.RationalSurface.DominantRationalSurfaceMap π)
    (hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam) :
    DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R :=
  paper_theorem_1_3 B.toBridges π R hcase

/-- **Theorem 1.3 (`th:rat`) — Complete All-Cases Summary**. -/
theorem paper_theorem_1_3_all_cases (B : Theorem13Bridges) :
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
      (R : DML.RationalSurface.DominantRationalSurfaceMap π),
      (∀ n : ℕ, 1 ≤ R.degSeq n) →
      ¬ (coverDegree R.q = 1 ∧ R.lam = 1 ∧ ¬ DML.RationalSurface.IsBoundedOrQuadraticGrowth R.degSeq) →
      DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      ∀ (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π),
      IsProjective f → ∀ {H : X.Line}, H.IsAmple → ∀ {lam : ℝ},
      EndoDynDegTendsto π dim f hf H lam → 1 < coverDegree f →
      FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
      (R : DML.RationalSurface.DominantRationalSurfaceMap π),
      coverDegree R.q = 1 → 1 < R.lam →
      DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 1 → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X ≤ 1 → FieldDML π f hf) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X = 2 → (IsPCF f ∨ IsGeomPCF π f hf) →
        FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → Birat f → FieldDML π f hf ∧ DML.SchemeDML f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := theorem_1_3_all_cases_summary B
  refine ⟨h1, ?_, h3, h4, h5, h6, h7, h8, h9⟩
  intro K _ _ X _ π _ _ _ dim f _ hf hf_proj H hH lam hlam hdeg
  exact h2 π dim f hf hf_proj hH hlam hdeg

/-- **Theorem 1.4 (`th:surface`) — Smooth Projective Surfaces (wired with §10–§11)**. -/
theorem paper_theorem_1_4
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  smooth_projective_surface_dml_of_inputs hCast hEM hAutFin hP1Prod hEllLift hNegP1 hAff
    hGapField hEigen hAffPlane π dim f hf

/-- **Theorem 1.4 (`th:surface`) — Surjective endomorphism form**. -/
theorem paper_theorem_1_4_surjective
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  smooth_projective_surface_surjective_dml_of_inputs hCast hEM hAutFin hP1Prod hEllLift hNegP1
    hAff hGapField hEigen hAffPlane π dim f hf hsurj

/-- **Corollary `cor:pcfall` — Unconditional PCF DML for All Smooth Projective Surfaces**. -/
theorem paper_corollary_pcfall {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ DML.SchemeDML f :=
  pcf_all_surfaces_cor π dim f hf

/-- **Corollary `cor:pcfall` — Finite surjective form** (`IsPCF ↔ IsGeomPCF` + `FieldDML` & `SchemeDML`). -/
theorem paper_corollary_pcfall_surjective {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧
    (IsPCF f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (IsGeomPCF π f hf → FieldDML π f hf ∧ DML.SchemeDML f) :=
  pcf_all_surfaces_surjective_cor π dim f hf hsurj

/-- **Corollary `cor:pcfall` — `ℙ²` form**. -/
theorem paper_corollary_pcfall_plane {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (e : X ≅ space K) (he : e.hom ≫ base K = π)
    (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsPCF f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  pcf_all_surfaces_minimal_plane_cor π e he f hf hpcf

/-- **Theorem 1.5 (`th:plane`) — Projective Plane DML & Uniformity `(U)`**. -/
theorem paper_theorem_1_5
    (heigen : EigenValuationExistence) (haff : AffinePlaneDML) :
    (∀ {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K),
      FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
    (∀ {E : Type} [Field E] [CharZero E], (⊤ : IntermediateField ℚ E).FG →
      ∀ (f : space E ⟶ space E) (hf : f ≫ base E = base E) {d : ℕ}, 1 < d →
      (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d) →
      ¬ IsGeomPCF (base E) f hf → NoInvariantLines (geomPlane f hf) →
      ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y) := by
  refine ⟨fun f hf => DML.ProjectivePlane.plane_dml_of_eigen_and_affine heigen haff f hf, ?_⟩
  intro E _ _ fg f hf d hd hp hnp hn Y hY
  exact DML.ProjectivePlane.plane_uniform_dml_of_eigen heigen fg f hf hd hp hnp hn Y hY

/-- **Theorem 1.6 (`th:G`) — Unconditional PCF Polarized Surfaces**. -/
theorem paper_theorem_1_6 {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧
    (IsPCF f → FieldDML π f hf) ∧ (IsGeomPCF π f hf → FieldDML π f hf) ∧
    (IsPCF f → Confined X f) ∧
    (IsPCF f → DML.SchemeDML f) ∧ (IsGeomPCF π f hf → DML.SchemeDML f) :=
  pcf_polarized_surface_theorem π dim f hf hH hd hpol

end MasterPaperTheorems

/-! ## Part 4: Complete Unconditional Paper Summary (Zero Bridge Hypotheses) -/

section UnconditionalSummary

/-- **Complete Unconditional Summary across the Entire Paper** (zero bridge assumptions). -/
theorem paper_all_unconditional_summary :
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 1 → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 1 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      ¬ IsDominant f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 2 → ∀ (x : X), DML.hull (⇑f) x ≠ Set.univ →
      ∀ Y : Set X, IsClosed Y → DML.Visits (⇑f) x Y) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π) [IsIso f],
      FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      Birat f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      Birat f → [LocallyQuasiFinite f] → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
      (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π),
      coverDegree f ≤ 1 → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X = 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X = 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π)
      {H : X.Line}, H.IsAmple → ∀ {d : ℕ}, 1 < d →
      (f.lineMap H).Isomorphic (H ^ (d : ℤ)) →
      (IsPCF f ↔ IsGeomPCF π f hf) ∧
      (IsPCF f → FieldDML π f hf) ∧ (IsGeomPCF π f hf → FieldDML π f hf) ∧
      (IsPCF f → Confined X f) ∧
      (IsPCF f → DML.SchemeDML f) ∧ (IsGeomPCF π f hf → DML.SchemeDML f)) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IrreducibleSpace X]
      (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      Confined X f → FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K),
      (¬ IsDominant f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (∀ [IsIso f], FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (IsPCF f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (IsGeomPCF (base K) f hf → FieldDML (base K) f hf ∧ DML.SchemeDML f)) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      ((additiveBase K).SectionDML ↔ (additiveBase K).SecondOrderDML) ∧
      (∀ (q : K) (hq : q ≠ 0) (hi : Injective (fun n : ℕ => q ^ n)),
        (multiplicativeBase q hq hi).SectionDML ↔ (multiplicativeBase q hq hi).SecondOrderDML) ∧
      (∀ [DecidableEq K] (W : WeierstrassCurve.Affine K) (P : W.Point)
        (hp : ¬ IsOfFinAddOrder P),
        (Elliptic.ellipticBase hp).SectionDML ↔ (Elliptic.ellipticBase hp).SecondOrderDML)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ f hdim; exact theorem_1_3_unconditional_curve_scheme_dml hdim f
  · intro K _ _ X π _ hd f hf; exact thm1_1_unconditional_dim_le_one π hd f hf
  · intro K _ _ X _ π _ hd f hf hnd; exact thm1_1_unconditional_nondominant π hd f hf hnd
  · intro X _ _ f hdim x hnd Y hY; exact theorem_1_3_unconditional_nondense_visits hdim f x hnd Y hY
  · intro K _ _ X π _ hd f hf _; exact thm1_1_unconditional_automorphism π hd f hf
  · intro K _ _ X π _ hd f hf hb; exact thm1_1_unconditional_projective_birat π hd f hf hb
  · intro K _ _ X π _ hd f hf hb _; exact thm1_1_unconditional_quasiFinite_birat π hd f hf hb
  · intro K _ _ X _ π _ _ _ f _ _ hf hdeg; exact thm1_1_unconditional_smooth_projective_degree_le_one π f hf hdeg
  · intro K _ _ X π _ _ _ dim f hf hpcf; exact paper_corollary_pcfall π dim f hf hpcf
  · intro K _ _ X π _ _ _ dim f hf H hH d hd hpol; exact paper_theorem_1_6 π dim f hf hH hd hpol
  · intro K _ _ X _ π _ _ hd f hf hc; exact thm1_1_unconditional_smooth_quasiProjective_confined π hd f hf hc
  · intro K _ _ f hf
    have h := thm1_1_unconditional_plane_cases f hf
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro K _ _
    obtain ⟨h1, h2, h3⟩ := thm1_1_skew_linear_all_three_bases
    exact ⟨h1 K, h2 K, h3 K⟩

end UnconditionalSummary

end DML.FullPaper
