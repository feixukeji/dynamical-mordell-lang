module

public import ContractedJacobian
public import Normalize
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.RingTheory.QuasiFinite.Weakly
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.Artinian.Ring
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
public import OAI.NumberTheory.Transcendence.Shared.Serre
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-! Purely algebraic étale cancellation on stalks and the invariant étale
stratum for finite dominant self-morphisms of normal projective varieties
in arbitrary dimension, together with normalization of periodic subvarieties. -/
@[expose] public noncomputable section
namespace DML.EtaleStratum

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function TopologicalSpace
open IsLocalRing OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped TensorProduct KaehlerDifferential

section LocalAlgebra

private lemma perfectField_of_charZero (K : Type) [Field K] [CharZero K] : PerfectField K :=
  PerfectField.ofCharZero

/-- An injective integral extension preserves Krull dimension. -/
private lemma ringKrullDim_eq_of_isIntegral_of_injective
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  let _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  apply le_antisymm
  · refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    let mono : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := fun _ _ h =>
      Ideal.IsIntegral.under_lt_under h
    rw [← LTSeries.map_length l _ mono]
    exact le_iSup (fun p => (p.length : ℕ∞)) (l.map _ mono)
  · refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective R S l.head
    have : P.asIdeal.LiesOver l.head.asIdeal := ⟨by simpa [PrimeSpectrum.ext_iff] using hP.symm⟩
    obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
    exact le_iSup_of_le L (by simp [hlen])

/-- A finite `A`-algebra `B` over a Noetherian ring `A` that is formally smooth is flat. -/
private lemma flat_of_finite_of_formallySmooth
    {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A]
    [Algebra A B] [Module.Finite A B] [Algebra.FormallySmooth A B] :
    Module.Flat A B := by
  have : Algebra.FiniteType A B := inferInstance
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).mp
    inferInstance
  exact Algebra.FormallySmooth.flat_of_algHom_of_isNoetherianRing f hf

/-- Every regular local ring is a normal domain. -/
private lemma isIntegrallyClosed_of_isRegularLocalRing
    (A : Type) [CommRing A] [IsRegularLocalRing A] :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have : IsDomain A := IsRegularLocalRing.isDomain A
  have : UniqueFactorizationMonoid A := IsRegularLocalRing.uniqueFactorizationMonoid A
  exact ⟨inferInstance, inferInstance⟩

/-- Fast characteristic-zero transfer along an injective ring homomorphism between `CommRing`s. -/
private lemma charZero_of_injective_ringHom'
    {R S : Type} [CommRing R] [CommRing S] [CharZero R] (f : R →+* S)
    (hf : Function.Injective f) : CharZero S :=
  ⟨fun a b h => Nat.cast_injective (R := R) (hf (by rw [map_natCast, map_natCast]; exact h))⟩

/-- If `A → B` is a finite local homomorphism of local rings, then `ResidueField B`
is finite over `ResidueField A`. -/
private lemma finite_residueField_of_finite
    {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B] :
    Module.Finite (ResidueField A) (ResidueField B) := by
  classical
  have hint : Algebra.IsIntegral (ResidueField A) (ResidueField B) := by
    rw [Algebra.isIntegral_def]
    intro y
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨p.map (IsLocalRing.residue A), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (ResidueField A) (ResidueField B)).comp (IsLocalRing.residue A) =
        (IsLocalRing.residue B).comp (algebraMap A B) := by
      ext a; rfl
    rw [hcomp, ← Polynomial.hom_eval₂]
    have hp0 : Polynomial.eval₂ (algebraMap A B) b p = 0 := hp_eval
    rw [hp0, map_zero]
  have hft : Algebra.FiniteType (ResidueField A) (ResidueField B) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
    refine ⟨⟨s.image (IsLocalRing.residue B), ?_⟩⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    have hb : b ∈ Algebra.adjoin A (s : Set B) := by
      have hsp : Submodule.span A (s : Set B) ≤ (Algebra.adjoin A (s : Set B)).toSubmodule :=
        Submodule.span_le.mpr (fun a ha => Algebra.subset_adjoin ha)
      exact hsp (hs.symm ▸ Submodule.mem_top)
    have hmap : ∀ z ∈ Algebra.adjoin A (s : Set B),
        IsLocalRing.residue B z ∈
          Algebra.adjoin (ResidueField A) ((IsLocalRing.residue B) '' (s : Set B)) := by
      intro z hz
      refine Algebra.adjoin_induction
        (fun a ha => Algebra.subset_adjoin ⟨a, ha, rfl⟩)
        (fun a => by
          have h1 : IsLocalRing.residue B (algebraMap A B a) =
              algebraMap (ResidueField A) (ResidueField B) (IsLocalRing.residue A a) := rfl
          rw [h1]
          exact Subalgebra.algebraMap_mem _ (IsLocalRing.residue A a))
        (fun _ _ _ _ hx hy => add_mem hx hy)
        (fun _ _ _ _ hx hy => mul_mem hx hy) hz
    rw [Finset.coe_image]
    exact hmap b hb
  exact Algebra.IsIntegral.finite

/-- For an integral local extension `B → C`, the closed fiber `C ⧸ m_B C` has Krull dimension 0. -/
private lemma ringKrullDim_fiber_eq_zero_of_isIntegral
    {B C : Type} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    [Algebra B C] [IsLocalHom (algebraMap B C)] [Algebra.IsIntegral B C] :
    ringKrullDim (C ⧸ (maximalIdeal B).map (algebraMap B C)) = 0 := by
  classical
  let I : Ideal C := (maximalIdeal B).map (algebraMap B C)
  have hI_ne_top : I ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal C).ne_top (map_maximalIdeal_le (algebraMap B C))
  have : Nontrivial (C ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have : IsLocalRing (C ⧸ I) :=
    IsLocalRing.of_surjective' (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let kB := B ⧸ maximalIdeal B
  let _ : Field kB := Ideal.Quotient.field (maximalIdeal B)
  let qB : B →+* kB := Ideal.Quotient.mk (maximalIdeal B)
  let πB : B →+* (C ⧸ I) := (Ideal.Quotient.mk I).comp (algebraMap B C)
  let f_k : kB →+* (C ⧸ I) :=
    Ideal.Quotient.lift (maximalIdeal B) πB (fun b hb => by
      change Ideal.Quotient.mk I (algebraMap B C b) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap B C) hb))
  let _ : Algebra kB (C ⧸ I) := f_k.toAlgebra
  have hint_k : Algebra.IsIntegral kB (C ⧸ I) := by
    rw [Algebra.isIntegral_def]
    intro y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := B) c
    refine ⟨p.map qB, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap kB (C ⧸ I)).comp qB = (Ideal.Quotient.mk I).comp (algebraMap B C) := by
      ext b; rfl
    rw [hcomp, ← Polynomial.hom_eval₂]
    change Ideal.Quotient.mk I (Polynomial.eval₂ (algebraMap B C) c p) = 0
    rw [hpe, map_zero]
  have hprime_eq_max : ∀ q : PrimeSpectrum (C ⧸ I), q.asIdeal = maximalIdeal (C ⧸ I) := by
    intro q
    have : IsDomain ((C ⧸ I) ⧸ q.asIdeal) := Ideal.Quotient.isDomain q.asIdeal
    have hint_q : Algebra.IsIntegral kB ((C ⧸ I) ⧸ q.asIdeal) := by
      rw [Algebra.isIntegral_def]
      intro z
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := kB) d
      refine ⟨p, hpm, ?_⟩
      change Polynomial.eval₂ ((Ideal.Quotient.mk q.asIdeal).comp (algebraMap kB (C ⧸ I)))
        (Ideal.Quotient.mk q.asIdeal d) p = 0
      rw [← Polynomial.hom_eval₂]
      change Ideal.Quotient.mk q.asIdeal (Polynomial.eval₂ (algebraMap kB (C ⧸ I)) d p) = 0
      rw [hpe, map_zero]
    have hinj_q : Function.Injective (algebraMap kB ((C ⧸ I) ⧸ q.asIdeal)) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hmem : algebraMap kB (C ⧸ I) (Ideal.Quotient.mk (maximalIdeal B) b) ∈ q.asIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp ha
      have hb_mem : b ∈ maximalIdeal B := by
        by_contra hnm
        have huB : IsUnit b := by
          by_contra hnu
          exact hnm ((IsLocalRing.mem_maximalIdeal b).mpr hnu)
        have hu_kB : IsUnit (Ideal.Quotient.mk (maximalIdeal B) b) := huB.map qB
        have huC : IsUnit (algebraMap kB (C ⧸ I) (Ideal.Quotient.mk (maximalIdeal B) b)) :=
          hu_kB.map (algebraMap kB (C ⧸ I))
        exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem huC)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hb_mem
    have hfield_q : IsField ((C ⧸ I) ⧸ q.asIdeal) :=
      (Algebra.IsIntegral.isField_iff_isField (R := kB) (S := (C ⧸ I) ⧸ q.asIdeal) hinj_q).mp
        (Field.toIsField kB)
    have hq_max : q.asIdeal.IsMaximal := Ideal.Quotient.maximal_of_isField q.asIdeal hfield_q
    exact hq_max.eq_of_le (maximalIdeal.isMaximal (C ⧸ I)).ne_top (le_maximalIdeal q.isPrime.ne_top)
  have hsub : Subsingleton (PrimeSpectrum (C ⧸ I)) :=
    ⟨fun p₁ p₂ => PrimeSpectrum.ext ((hprime_eq_max p₁).trans (hprime_eq_max p₂).symm)⟩
  have hge0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ I) := by
    rw [ringKrullDim]; exact Order.krullDim_nonneg
  refine le_antisymm ?_ hge0
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
  have h0 : l.length = 0 := by
    by_contra hne
    let i0 : Fin (l.length + 1) := ⟨0, by omega⟩
    let il : Fin (l.length + 1) := ⟨l.length, by omega⟩
    have hlt : l i0 < l il := l.strictMono (by show (0 : ℕ) < l.length; omega)
    exact hlt.ne (hsub.elim (l i0) (l il))
  rw [h0]
  exact le_rfl

/-- For a prime `p` of `MvPolynomial (Fin n) A` over a local ring `A` lying under a local
localization `Localization.AtPrime p`, the residue field extension is essentially of finite type. -/
private lemma essFiniteType_residueField_atPrime
    {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) A)) [p.IsPrime]
    [IsLocalHom (algebraMap A (Localization.AtPrime p))] :
    (ResidueField.map (algebraMap A (Localization.AtPrime p))).EssFiniteType := by
  let P := Localization.AtPrime p
  let kA := ResidueField A
  let πM : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) kA :=
    MvPolynomial.map (IsLocalRing.residue A)
  have hπM_sur : Function.Surjective πM :=
    MvPolynomial.map_surjective (IsLocalRing.residue A) IsLocalRing.residue_surjective
  let pbar : Ideal (MvPolynomial (Fin n) kA) := p.map πM
  have hker_le : RingHom.ker πM ≤ p := by
    have heq : RingHom.ker πM = (maximalIdeal A).map (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) := by
      ext h
      rw [RingHom.mem_ker]
      constructor
      · intro hh
        have hcoeff : ∀ d ∈ h.support, h.coeff d ∈ maximalIdeal A := fun d hd => by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          have := congrArg (fun q : MvPolynomial (Fin n) kA => q.coeff d) hh
          simp only [πM, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at this
          have hres0 : IsLocalRing.residue A (h.coeff d) = 0 := this
          have hu_res : IsUnit (IsLocalRing.residue A (h.coeff d)) := hu.map (IsLocalRing.residue A)
          exact hu_res.ne_zero hres0
        rw [MvPolynomial.as_sum h]
        refine Ideal.sum_mem _ fun d hd => ?_
        have : MvPolynomial.monomial d (h.coeff d) = MvPolynomial.C (h.coeff d) * MvPolynomial.monomial d 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoeff d hd))
      · intro hh
        refine Submodule.span_induction
          (p := fun q _ => πM q = 0)
          (fun q hq => by
            rcases hq with ⟨a, ha, rfl⟩
            simp [πM, (IsLocalRing.residue_eq_zero_iff a).mpr ha])
          (map_zero πM)
          (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
          (fun q₁ q₂ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hh
    have hp_comap : (maximalIdeal A).map (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) ≤ p := by
      have hunder : maximalIdeal A ≤ p.comap (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) := by
        intro a ha
        have h1 : algebraMap A P a ∈ maximalIdeal P :=
          Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (algebraMap A P)) ha
        have hC : algebraMap A P a = algebraMap (MvPolynomial (Fin n) A) P (MvPolynomial.C a) :=
          (IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) P a).symm
        rw [hC] at h1
        have h2 : algebraMap (MvPolynomial (Fin n) A) P (MvPolynomial.C a) ∈ maximalIdeal P ↔ MvPolynomial.C a ∈ p :=
          Set.ext_iff.mp (congrArg SetLike.coe (IsLocalization.AtPrime.under_maximalIdeal P p)) (MvPolynomial.C a)
        exact h2.mp h1
      exact Ideal.map_le_iff_le_comap.mpr hunder
    rw [heq]
    exact hp_comap
  have hpbar : pbar.IsPrime :=
    Ideal.map_isPrime_of_surjective hπM_sur hker_le
  let LocP := Localization pbar.primeCompl
  have hft_LocP : Algebra.EssFiniteType kA LocP :=
    Algebra.EssFiniteType.comp kA (MvPolynomial (Fin n) kA) LocP
  let φ_raw : MvPolynomial (Fin n) A →+* ResidueField P :=
    (IsLocalRing.residue P).comp (algebraMap (MvPolynomial (Fin n) A) P)
  have hφ_raw_wd : ∀ g ∈ RingHom.ker πM, φ_raw g = 0 := fun g hg => by
    change IsLocalRing.residue P (algebraMap (MvPolynomial (Fin n) A) P g) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (Set.ext_iff.mp (congrArg SetLike.coe (IsLocalization.AtPrime.under_maximalIdeal P p)) g).mpr (hker_le hg)
  let eM := (RingHom.quotientKerEquivOfSurjective hπM_sur).symm
  let φ : MvPolynomial (Fin n) kA →+* ResidueField P :=
    (Ideal.Quotient.lift (RingHom.ker πM) φ_raw hφ_raw_wd).comp eM.toRingHom
  have hφ_πM : ∀ g : MvPolynomial (Fin n) A, φ (πM g) = φ_raw g := fun g => by
    change Ideal.Quotient.lift (RingHom.ker πM) φ_raw hφ_raw_wd (eM (πM g)) = φ_raw g
    have he : eM (πM g) = Ideal.Quotient.mk (RingHom.ker πM) g :=
      eM.apply_symm_apply (Ideal.Quotient.mk (RingHom.ker πM) g)
    rw [he]
    rfl
  have hφ_ker : pbar ≤ RingHom.ker φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    change φ (πM g) = 0
    rw [hφ_πM g]
    change IsLocalRing.residue P (algebraMap (MvPolynomial (Fin n) A) P g) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (Set.ext_iff.mp (congrArg SetLike.coe (IsLocalization.AtPrime.under_maximalIdeal P p)) g).mpr hg
  have hker_eq : RingHom.ker φ = pbar := by
    refine le_antisymm ?_ hφ_ker
    intro f hf
    obtain ⟨g, rfl⟩ := hπM_sur f
    rw [RingHom.mem_ker, hφ_πM g] at hf
    change IsLocalRing.residue P (algebraMap (MvPolynomial (Fin n) A) P g) = 0 at hf
    rw [IsLocalRing.residue_eq_zero_iff] at hf
    have hg_p : g ∈ p :=
      (Set.ext_iff.mp (congrArg SetLike.coe (IsLocalization.AtPrime.under_maximalIdeal P p)) g).mp hf
    exact Ideal.mem_map_of_mem πM hg_p
  have hφ_units : ∀ y : pbar.primeCompl, IsUnit (φ y.1) := fun y => by
    have hy : y.1 ∉ pbar := y.2
    have hφy_ne : φ y.1 ≠ 0 := fun h0 => hy (by
      have hmem : y.1 ∈ RingHom.ker φ := RingHom.mem_ker.mpr h0
      rwa [hker_eq] at hmem)
    exact isUnit_iff_ne_zero.mpr hφy_ne
  let ψ : LocP →+* ResidueField P := IsLocalization.lift (M := pbar.primeCompl) hφ_units
  have hψ_surj : Function.Surjective ψ := fun z => by
    obtain ⟨q0, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl q0
    have hπs_nmem : πM s ∉ pbar := fun hmem => by
      obtain ⟨s0, hs0p, hs0eq⟩ := (Ideal.mem_map_iff_of_surjective πM hπM_sur).mp hmem
      have hdiff : s - s0 ∈ RingHom.ker πM := by rw [RingHom.mem_ker, map_sub, hs0eq, sub_self]
      have hs_eq : s = s0 + (s - s0) := by ring
      exact hs (hs_eq ▸ p.add_mem hs0p (hker_le hdiff))
    refine ⟨IsLocalization.mk' LocP (πM a) (⟨πM s, hπs_nmem⟩ : pbar.primeCompl), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    rw [hφ_πM a, hφ_πM s]
    have hmk : algebraMap (MvPolynomial (Fin n) A) P a =
        algebraMap (MvPolynomial (Fin n) A) P s * IsLocalization.mk' P a ⟨s, hs⟩ := by
      have h1 := IsLocalization.mk'_spec P a ⟨s, hs⟩
      rw [mul_comm] at h1
      exact h1.symm
    simp only [φ_raw, RingHom.comp_apply, hmk, map_mul]
  have hψ_ft : ψ.EssFiniteType := by
    let _ : Algebra LocP (ResidueField P) := ψ.toAlgebra
    exact RingHom.essFiniteType_algebraMap.mpr
      (Algebra.EssFiniteType.of_surjective { toRingHom := ψ, commutes' := fun _ => rfl } hψ_surj)
  let ψ_kA : kA →+* ResidueField P := ψ.comp (algebraMap kA LocP)
  have hψ_alg : ψ_kA.EssFiniteType :=
    RingHom.EssFiniteType.comp (RingHom.essFiniteType_algebraMap.mpr hft_LocP) hψ_ft
  let ψ_q : (A ⧸ maximalIdeal A) →+* ResidueField P := ψ_kA
  have hcomp : ResidueField.map (algebraMap A P) = ψ_q := by
    ext x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue P (algebraMap A P a) =
      (IsLocalization.lift hφ_units)
        (algebraMap (MvPolynomial (Fin n) kA) LocP (MvPolynomial.C (IsLocalRing.residue A a)))
    rw [IsLocalization.lift_eq (M := pbar.primeCompl) hφ_units]
    change IsLocalRing.residue P (algebraMap A P a) = φ (MvPolynomial.C (IsLocalRing.residue A a))
    rw [← MvPolynomial.map_C (IsLocalRing.residue A) a, hφ_πM]
    rfl
  change (ResidueField.map (algebraMap A P)).EssFiniteType
  rw [hcomp]
  exact hψ_alg

/-- An essentially of finite type local homomorphism `A → B` between regular local rings with
perfect residue field `k_A`, separable residue extension, `m_A B = m_B`, `dim B = dim A`, and
algebraic residue field extension is formally étale. -/
private lemma formallyEtale_of_essFiniteType_of_formallyUnramified
    {A B : Type} [CommRing A] [CommRing B]
    [IsRegularLocalRing A] [IsRegularLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    (hdimB : ringKrullDim B = ringKrullDim A)
    (htr_res : (ResidueField.map (algebraMap A B)).trdegENat = 0) :
    Algebra.FormallyEtale A B := by
  classical
  obtain ⟨n, p, hp, g, hsur⟩ := Algebra.EssFiniteType.exists_local_presentation A B
  let P := Localization.AtPrime p
  let r : A →+* P := algebraMap A P
  have hr_loc : IsLocalHom (algebraMap A P) := by
    refine ⟨fun {a} hu => ?_⟩
    have huB : IsUnit (algebraMap A B a) := by
      have h1 := hu.map g.toRingHom
      rwa [show g.toRingHom (algebraMap A P a) = algebraMap A B a from g.commutes a] at h1
    exact (inferInstance : IsLocalHom (algebraMap A B)).map_nonunit a huB
  have : IsLocalHom r := hr_loc
  have hX : r.FormalChart ((algebraMap (MvPolynomial (Fin n) A) P) ∘ MvPolynomial.X) := by
    rw [show r = _ from IsScalarTower.algebraMap_eq A (MvPolynomial (Fin n) A) P]
    exact (RingHom.formalChart_X A (Fin n)).postcomp (RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization p.primeCompl))
  have hr_sm : r.FormallySmooth := hX.formallySmooth
  have hr_ft : r.EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr
      (Algebra.EssFiniteType.comp A (MvPolynomial (Fin n) A) (Localization.AtPrime p))
  have hr_reg : IsRegularLocalRing P := hr_sm.regular hr_ft
  have : IsNoetherianRing P := Algebra.EssFiniteType.isNoetherianRing A (Localization.AtPrime p)
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing A B
  have hrg_eq : g.toRingHom.comp r = algebraMap A B := RingHom.ext fun a => g.commutes a
  have : IsLocalHom g.toRingHom := IsLocalHom.of_surjective g.toRingHom hsur
  have hAB_unram : Algebra.FormallyUnramified A B := inferInstance
  have hrel_r : (maximalIdeal A).height + r.rdim =
      (maximalIdeal P).height + (ResidueField.map r).trdegENat :=
    hr_sm.relative_dimension hr_ft
  let e : ResidueField P ≃+* ResidueField B :=
    RingEquiv.ofBijective (ResidueField.map g.toRingHom)
      ⟨(ResidueField.map g.toRingHom).injective, fun z => by
        obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective z
        obtain ⟨p0, rfl⟩ := hsur b
        exact ⟨IsLocalRing.residue P p0, IsLocalRing.ResidueField.map_residue g.toRingHom p0⟩⟩
  have htr_r : (ResidueField.map r).trdegENat = 0 := by
    have hcomp : (ResidueField.map g.toRingHom).comp (ResidueField.map r) =
        ResidueField.map (algebraMap A B) := by
      ext x
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      rw [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue,
        IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue B) (RingHom.congr_fun hrg_eq a)
    have h1 : (ResidueField.map (algebraMap A B)).trdegENat =
        (ResidueField.map r).trdegENat := by
      rw [← hcomp, RingHom.trdegENat_comp_field, RingHom.trdegENat_of_surjective e.surjective, add_zero]
    exact h1.symm.trans htr_res
  have hdim_A : (maximalIdeal A).height = (embeddingDim A : ℕ∞) :=
    WithBot.coe_injective ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)).trans
      (IsRegularLocalRing.dim_eq A))
  have hdim_B : (maximalIdeal B).height = (embeddingDim B : ℕ∞) :=
    WithBot.coe_injective ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B)).trans
      (IsRegularLocalRing.dim_eq B))
  have hdim_P : (maximalIdeal P).height = (embeddingDim P : ℕ∞) :=
    WithBot.coe_injective ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := P)).trans
      (IsRegularLocalRing.dim_eq P))
  have hemb_P : (maximalIdeal P).height =
      ((RingHom.ker g.toRingHom).cotangentRank : ℕ∞) + (maximalIdeal B).height := by
    rw [hdim_P, hdim_B]
    have h1 : embeddingDim P = (RingHom.ker g.toRingHom).cotangentRank + embeddingDim B :=
      IsLocalRing.embeddingDim_eq g.toRingHom hsur
    rw [h1, Nat.cast_add]
  have hr_rdim_eq : r.rdim = (RingHom.ker g.toRingHom).cotangentRank := by
    have hAB_h : (maximalIdeal A).height = (maximalIdeal B).height :=
      WithBot.coe_injective (by
        rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
          IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hdimB])
    rw [htr_r, add_zero, hemb_P, ← hAB_h] at hrel_r
    have h1 : (maximalIdeal A).height + (r.rdim : ℕ∞) =
        (maximalIdeal A).height + ((RingHom.ker g.toRingHom).cotangentRank : ℕ∞) := by
      rw [hrel_r, add_comm]
    rw [hdim_A] at h1
    exact WithBot.coe_injective (WithTop.add_left_cancel WithTop.coe_ne_top h1)
  obtain ⟨x, hker_x, _⟩ := IsRegularLocalRing.exists_ker_eq_span g.toRingHom hsur
  let d := (RingHom.ker g.toRingHom).cotangentRank
  let kP := ResidueField P
  let _ : Algebra P B := g.toRingHom.toAlgebra
  let _ : Algebra P kP := inferInstance
  let _ : Algebra B kP := (e.symm.toRingHom.comp (IsLocalRing.residue B)).toAlgebra
  have : IsScalarTower P B kP := IsScalarTower.of_algebraMap_eq fun p0 => by
    change IsLocalRing.residue P p0 = e.symm (IsLocalRing.residue B (g p0))
    apply e.injective
    rw [e.apply_symm_apply]
    exact IsLocalRing.ResidueField.map_residue g.toRingHom p0
  have hsub_ΩBA : Subsingleton Ω[B⁄A] := inferInstance
  have hrange_ker : LinearMap.range (KaehlerDifferential.kerCotangentToTensor A P B) = ⊤ := by
    rw [KaehlerDifferential.range_kerCotangentToTensor A P B hsur, eq_top_iff]
    intro y _
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  have hsur_ker : Function.Surjective (KaehlerDifferential.kerCotangentToTensor A P B) :=
    LinearMap.range_eq_top.mp hrange_ker
  let eCancel : kP ⊗[B] (B ⊗[P] Ω[P⁄A]) ≃ₗ[kP] kP ⊗[P] Ω[P⁄A] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange P B kP kP Ω[P⁄A]
  have hsur_B_kP : Function.Surjective (algebraMap B kP) := fun z => by
    obtain ⟨p0, rfl⟩ := IsLocalRing.residue_surjective z
    exact ⟨g p0, by
      change e.symm (IsLocalRing.residue B (g p0)) = IsLocalRing.residue P p0
      apply e.injective
      rw [e.apply_symm_apply]
      exact IsLocalRing.ResidueField.map_residue g.toRingHom p0⟩
  let mkB : B ⊗[P] Ω[P⁄A] →ₗ[B] kP ⊗[B] (B ⊗[P] Ω[P⁄A]) := TensorProduct.mk B kP _ 1
  have hmkB_sur : Function.Surjective mkB := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul c m =>
      obtain ⟨b, rfl⟩ := hsur_B_kP c
      exact ⟨b • m, by rw [map_smul]; simp only [mkB, TensorProduct.mk_apply, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]⟩
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨m₁, hm₁⟩ := ih₁
      obtain ⟨m₂, hm₂⟩ := ih₂
      exact ⟨m₁ + m₂, by rw [map_add, hm₁, hm₂]⟩
  let liftB : kP ⊗[P] (RingHom.ker g.toRingHom).Cotangent →ₗ[kP] kP ⊗[B] (B ⊗[P] Ω[P⁄A]) :=
    (LinearMap.liftBaseChange kP (mkB.restrictScalars P)).comp
      (LinearMap.baseChange kP (KaehlerDifferential.kerCotangentToTensor A P B))
  let f_k : kP ⊗[P] (RingHom.ker g.toRingHom).Cotangent →ₗ[kP] kP ⊗[P] Ω[P⁄A] :=
    eCancel.toLinearMap.comp liftB
  have hsur_fk : Function.Surjective f_k := fun z => by
    obtain ⟨u, hu⟩ := hmkB_sur (eCancel.symm z)
    obtain ⟨m, hm⟩ := hsur_ker u
    refine ⟨(1 : kP) ⊗ₜ[P] m, ?_⟩
    change eCancel (liftB ((1 : kP) ⊗ₜ[P] m)) = z
    simp only [liftB, LinearMap.comp_apply, LinearMap.baseChange_tmul, hm,
      LinearMap.liftBaseChange_tmul, LinearMap.restrictScalars_apply, hu, one_smul,
      LinearEquiv.apply_symm_apply]
  have hspan_Ω : Submodule.span kP (Set.range fun i : Fin d =>
      (1 : kP) ⊗ₜ[P] KaehlerDifferential.D A P (x i).1) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := hsur_fk z
    let mk1 : (RingHom.ker g.toRingHom).Cotangent →ₗ[P] kP ⊗[P] (RingHom.ker g.toRingHom).Cotangent :=
      TensorProduct.mk P kP _ 1
    have hmk1_sur : Function.Surjective mk1 := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul c m =>
        obtain ⟨p0, rfl⟩ := IsLocalRing.residue_surjective c
        exact ⟨p0 • m, by
          rw [map_smul]
          simp only [mk1, TensorProduct.mk_apply]
          rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          rfl⟩
      | add t₁ t₂ ih₁ ih₂ =>
        obtain ⟨m₁, hm₁⟩ := ih₁
        obtain ⟨m₂, hm₂⟩ := ih₂
        exact ⟨m₁ + m₂, by rw [map_add, hm₁, hm₂]⟩
    obtain ⟨m0, rfl⟩ := hmk1_sur w
    let c : Fin d → (RingHom.ker g.toRingHom).Cotangent := fun i =>
      Ideal.toCotangent (RingHom.ker g.toRingHom) ⟨(x i).1, hker_x ▸ Ideal.subset_span (Set.mem_range_self i)⟩
    have hm0 : m0 ∈ Submodule.span P (Set.range c) := by
      have htop : (⊤ : Submodule P (RingHom.ker g.toRingHom).Cotangent) = Submodule.span P (Set.range c) := by
        refine le_antisymm ?_ le_top
        intro u _
        obtain ⟨⟨u0, hu0⟩, rfl⟩ := Ideal.toCotangent_surjective (RingHom.ker g.toRingHom) u
        have hu0' : u0 ∈ Ideal.span (Set.range fun i : Fin d => (x i).1) := hker_x ▸ hu0
        rw [Ideal.mem_span_range_iff_exists_fun] at hu0'
        obtain ⟨a, ha⟩ := hu0'
        have hu_eq : (⟨u0, hu0⟩ : RingHom.ker g.toRingHom) =
            ∑ i : Fin d, a i • ⟨(x i).1, hker_x ▸ Ideal.subset_span (Set.mem_range_self i)⟩ := by
          apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum]
          simp only [SetLike.val_smul]
          exact ha.symm
        rw [hu_eq, map_sum]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      rwa [← htop]
    rw [Submodule.mem_span_range_iff_exists_fun] at hm0
    obtain ⟨a, ha⟩ := hm0
    have hval : f_k (mk1 m0) = ∑ i : Fin d, IsLocalRing.residue P (a i) • ((1 : kP) ⊗ₜ[P] KaehlerDifferential.D A P (x i).1) := by
      rw [← ha, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : mk1 (a i • c i) = IsLocalRing.residue P (a i) • mk1 (c i) := by
        rw [map_smul]
        simp only [mk1, TensorProduct.mk_apply]
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        symm
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [h1, map_smul]
      congr 1
      have hkc : KaehlerDifferential.kerCotangentToTensor A P B (c i) =
          (1 : B) ⊗ₜ[P] KaehlerDifferential.D A P (x i).1 :=
        KaehlerDifferential.kerCotangentToTensor_toCotangent A P B
          ⟨(x i).1, hker_x ▸ Ideal.subset_span (Set.mem_range_self i)⟩
      change eCancel (liftB ((1 : kP) ⊗ₜ[P] c i)) = (1 : kP) ⊗ₜ[P] KaehlerDifferential.D A P (x i).1
      simp only [liftB, LinearMap.comp_apply, LinearMap.baseChange_tmul, hkc,
        LinearMap.liftBaseChange_tmul, LinearMap.restrictScalars_apply, mkB, TensorProduct.mk_apply, one_smul]
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    rw [hval]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hrid_lin : kP ⊗[P] P ≃ₗ[kP] kP :=
    { toAddEquiv := (TensorProduct.rid P kP).toAddEquiv
      map_smul' := fun c t => by
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          change TensorProduct.rid P kP (c • (r ⊗ₜ[P] m)) = c • TensorProduct.rid P kP (r ⊗ₜ[P] m)
          rw [TensorProduct.smul_tmul', TensorProduct.rid_tmul, TensorProduct.rid_tmul,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
        | add t₁ t₂ ih₁ ih₂ =>
          change TensorProduct.rid P kP (c • (t₁ + t₂)) = c • TensorProduct.rid P kP (t₁ + t₂)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) ih₁ ih₂ }
  have hfin_Ω : Module.finrank kP (kP ⊗[P] Ω[P⁄A]) = d := by
    let bP := RingHom.FormalChart.basis (R := A) hX
    let eΩ : kP ⊗[P] Ω[P⁄A] ≃ₗ[kP] (Fin n →₀ kP) :=
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl kP kP) bP.repr).trans
        (TensorProduct.finsuppRight P kP kP P (Fin n))).trans
        (Finsupp.mapRange.linearEquiv hrid_lin)
    rw [LinearEquiv.finrank_eq eΩ, Module.finrank_finsupp, Fintype.card_fin, Module.finrank_self, mul_one]
    have hn : n = d := by
      have h := hX.rdim_eq
      simp only [Nat.card_fin] at h
      exact h.symm.trans hr_rdim_eq
    exact_mod_cast hn
  let eDual : Module.Dual kP (kP ⊗[P] Ω[P⁄A]) ≃ₗ[kP] r.Tangent (IsLocalRing.residue P) :=
    RingHom.Tangent.dualEquiv A P kP
  have hinj_evalPi : Function.Injective (RingHom.Tangent.evalPi r (IsLocalRing.residue P) (fun i : Fin d => (x i).1)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply eDual.symm.injective
    rw [map_zero]
    let φ : kP ⊗[P] Ω[P⁄A] →ₗ[kP] kP := eDual.symm v
    have hφ0 : φ = 0 := by
      apply LinearMap.ext_on (s := Set.range fun i : Fin d => (1 : kP) ⊗ₜ[P] KaehlerDifferential.D A P (x i).1) hspan_Ω
      rintro _ ⟨i, rfl⟩
      have hvi : v (x i).1 = 0 := congrFun hv i
      change φ ((1 : kP) ⊗ₜ[P] KaehlerDifferential.D A P (x i).1) = 0
      rw [show φ ((1 : kP) ⊗ₜ[P] KaehlerDifferential.D A P (x i).1) = v (x i).1 from by
        have hv_eq : v (x i).1 = eDual φ (x i).1 := congrArg (fun t : r.Tangent (IsLocalRing.residue P) => t (x i).1) (eDual.apply_symm_apply v).symm
        rw [hv_eq]
        exact
        (RingHom.Tangent.dualEquiv_apply (R := A) φ (x i).1).symm]
      exact hvi
    exact hφ0
  have hsur_evalPi : Function.Surjective (RingHom.Tangent.evalPi r (IsLocalRing.residue P) (fun i : Fin d => (x i).1)) := by
    let bP := RingHom.FormalChart.basis (R := A) hX
    let eΩ : kP ⊗[P] Ω[P⁄A] ≃ₗ[kP] (Fin n →₀ kP) :=
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl kP kP) bP.repr).trans
        (TensorProduct.finsuppRight P kP kP P (Fin n))).trans
        (Finsupp.mapRange.linearEquiv hrid_lin)
    have : FiniteDimensional kP (kP ⊗[P] Ω[P⁄A]) := Module.Finite.equiv eΩ.symm
    have : FiniteDimensional kP (r.Tangent (IsLocalRing.residue P)) := Module.Finite.equiv eDual
    have hfin_eq : Module.finrank kP (r.Tangent (IsLocalRing.residue P)) = Module.finrank kP (Fin d → kP) := by
      rw [LinearEquiv.finrank_eq eDual.symm, Subspace.dual_finrank_eq, hfin_Ω, Module.finrank_pi, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj_evalPi
  have hcoord_x : r.FormalCoord (fun i : Fin d => (x i).1) :=
    (RingHom.formalCoord_iff_surjective_evalPi hr_sm hr_ft (IsLocalRing.residue P)).mpr hsur_evalPi
  have hAB_sm : Algebra.FormallySmooth A B := by
    have h1 : (g.toRingHom.comp r).FormallySmooth :=
      hcoord_x.formallySmooth_quotient hsur hker_x
    rw [hrg_eq] at h1
    exact RingHom.formallySmooth_algebraMap.mp h1
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨hAB_unram, hAB_sm⟩

private lemma formallyEtale_of_essFiniteType_of_map_maximalIdeal
    {A B : Type} [CommRing A] [CommRing B]
    [IsRegularLocalRing A] [IsRegularLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B] [PerfectField (ResidueField A)]
    [Algebra.IsSeparable (ResidueField A) (ResidueField B)]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hdimB : ringKrullDim B = ringKrullDim A)
    (htr_res : (ResidueField.map (algebraMap A B)).trdegENat = 0) :
    Algebra.FormallyEtale A B := by
  have : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.of_map_maximalIdeal hm
  exact formallyEtale_of_essFiniteType_of_formallyUnramified hdimB htr_res

/-- A finite local `A`-algebra `B` in characteristic zero with `m_A B = m_B`
is formally unramified. -/
private lemma formallyUnramified_of_finite_of_map_maximalIdeal
    {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [CharZero (ResidueField A)]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    Algebra.FormallyUnramified A B := by
  let I : Ideal B := (maximalIdeal A).map (algebraMap A B)
  let e : (B ⧸ I) ≃ₐ[A] ResidueField B := Ideal.quotientEquivAlgOfEq A hm
  have : Module.Finite A (B ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A I).toLinearMap Ideal.Quotient.mk_surjective
  let φA : ResidueField A →+* (B ⧸ I) :=
    Ideal.quotientMap I (algebraMap A B) (by rw [← Ideal.map_le_iff_le_comap])
  let _ : Algebra (ResidueField A) (B ⧸ I) := φA.toAlgebra
  have : IsScalarTower A (ResidueField A) (B ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (ResidueField A) (B ⧸ I) :=
    Module.Finite.of_restrictScalars_finite A _ _
  let eLin : (B ⧸ I) ≃ₗ[ResidueField A] ResidueField B :=
    { toAddEquiv := e.toAddEquiv
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
        rw [Algebra.smul_def, Algebra.smul_def]
        change e (φA (IsLocalRing.residue A a) * x) =
          IsLocalRing.residue B (algebraMap A B a) * e x
        have hφ : φA (IsLocalRing.residue A a) = algebraMap A (B ⧸ I) a := rfl
        rw [hφ, map_mul]
        rfl }
  have : Module.Finite (ResidueField A) (ResidueField B) :=
    Module.Finite.equiv eLin
  have : Algebra.IsSeparable (ResidueField A) (ResidueField B) := inferInstance
  exact Algebra.FormallyUnramified.of_map_maximalIdeal hm

/-- Flatness descent along a faithfully flat extension: if `A → B → C` with `A → C` flat
and `B → C` faithfully flat, then `A → B` is flat. -/
private lemma flat_of_comp_of_faithfullyFlat
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.Flat A C] [Module.FaithfullyFlat B C] :
    Module.Flat A B := by
  rw [Module.Flat.iff_rTensor_injectiveₛ]
  intro P _ _ N
  let f : B ⊗[A] N →ₗ[B] B ⊗[A] P := TensorProduct.AlgebraTensorModule.map LinearMap.id N.subtype
  have hf_inj : Function.Injective f := by
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective (R := B) (M := C) (f := f)]
    let eN : C ⊗[B] (B ⊗[A] N) ≃ₗ[C] C ⊗[A] N :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C N
    let eP : C ⊗[B] (B ⊗[A] P) ≃ₗ[C] C ⊗[A] P :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C P
    have heq : ∀ x : C ⊗[B] (B ⊗[A] N), eP ((f.lTensor C) x) = N.subtype.baseChange C (eN x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul c y =>
        rw [LinearMap.lTensor_tmul]
        induction y using TensorProduct.inductionOn with
        | tmul b n => simp [eN, eP, f]
        | add y₁ y₂ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add, map_add f y₁ y₂, TensorProduct.tmul_add, map_add,
            map_add, map_add, ih₁, ih₂]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    have hinjA : Function.Injective (N.subtype.baseChange C) :=
      Module.Flat.lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective
    intro x₁ x₂ hx
    apply eN.injective
    apply hinjA
    rw [← heq x₁, ← heq x₂, hx]
  have hcomm : (TensorProduct.comm A B P).toLinearMap.comp (f.restrictScalars A) =
      (N.subtype.rTensor B).comp (TensorProduct.comm A B N).toLinearMap := by
    ext b n
    simp [f]
  intro x₁ x₂ hx
  apply (TensorProduct.comm A B N).symm.injective
  change (TensorProduct.comm A B N).symm x₁ = (TensorProduct.comm A B N).symm x₂
  apply hf_inj
  apply (TensorProduct.comm A B P).injective
  have h1 := congrArg (fun L : B ⊗[A] N →ₗ[A] P ⊗[A] B => L ((TensorProduct.comm A B N).symm x₁)) hcomm
  have h2 := congrArg (fun L : B ⊗[A] N →ₗ[A] P ⊗[A] B => L ((TensorProduct.comm A B N).symm x₂)) hcomm
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at h1 h2
  rw [h1, h2, hx]

/-- Left cancellation of maximal-ideal surjectivity: if `A → B → C` are finite local
homomorphisms of Noetherian local rings with `A → C` and `B → C` formally étale, then
`m_A B = m_B`. -/
private lemma map_maximalIdeal_eq_of_comp_formallyEtale_of_etale_right
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)] [IsLocalHom (algebraMap A C)]
    [Module.Finite A B] [Module.Finite B C]
    [Algebra.FormallyEtale A C] [Algebra.FormallyEtale B C] :
    (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
  have : Module.Finite A C := Module.Finite.trans B C
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing B C
  have : Algebra.FormallySmooth B C := inferInstance
  have hflatBC : Module.Flat B C := flat_of_finite_of_formallySmooth
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h1 : ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B C) =
      (maximalIdeal B).map (algebraMap B C) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A B C]
    exact (Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := C)).trans
      (Algebra.FormallyUnramified.map_maximalIdeal (R := B) (S := C)).symm
  exact Ideal.map_injective_of_faithfullyFlat (A := B) (B := C) h1

/-- Pure local algebra étale cancellation: if `A → B → C` are finite local
homomorphisms of Noetherian local rings with `A` and `B` regular, `A → B` injective,
characteristic zero residue field, and `A → C` formally étale, then both `A → B`
and `B → C` are formally étale. -/
theorem formallyEtale_of_comp_formallyEtale
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing C]
    [IsRegularLocalRing A] [IsRegularLocalRing B]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)] [IsLocalHom (algebraMap A C)]
    [Module.Finite A B] [Module.Finite B C]
    [CharZero (ResidueField A)]
    (hα : Function.Injective (algebraMap A B))
    [Algebra.FormallyEtale A C] :
    Algebra.FormallyEtale A B ∧ Algebra.FormallyEtale B C := by
  classical
  have : Module.Finite A C := Module.Finite.trans B C
  have : Algebra.EssFiniteType A B := inferInstance
  have : Algebra.EssFiniteType B C := inferInstance
  have : Algebra.EssFiniteType A C := inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing B C
  have : PerfectField (ResidueField A) := perfectField_of_charZero (ResidueField A)
  have hflatAC : Module.Flat A C := flat_of_finite_of_formallySmooth
  have : Module.FaithfullyFlat A C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinjAC : Function.Injective (algebraMap A C) :=
    (faithfulSMul_iff_algebraMap_injective A C).mp inferInstance
  have hkdim_AC : ringKrullDim A = ringKrullDim C :=
    (ringKrullDim_eq_of_isIntegral_of_injective hinjAC).symm
  have hkdim_BC : ringKrullDim B = ringKrullDim C :=
    (ringKrullDim_eq_of_isIntegral_of_injective hα).trans hkdim_AC
  have hC : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hregC : IsRegularLocalRing C := by
    have hspanC : (maximalIdeal C).spanFinrank ≤ (maximalIdeal A).spanFinrank := by
      obtain ⟨s, hs_card, hs_span⟩ :=
        (IsNoetherian.noetherian (maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
      have hmap_span : Submodule.span C ((s.image (algebraMap A C) : Finset C) : Set C) =
          (maximalIdeal C : Submodule C C) := by
        have h1 : Ideal.map (algebraMap A C) (Ideal.span (s : Set A)) =
            Ideal.span ((s.image (algebraMap A C) : Finset C) : Set C) := by
          rw [Ideal.map_span, ← Finset.coe_image]
        have hs_span' : Ideal.span (s : Set A) = maximalIdeal A := hs_span
        have h2 : Ideal.map (algebraMap A C) (Ideal.span (s : Set A)) = maximalIdeal C := by
          rw [hs_span', hC]
        exact h1.symm.trans h2
      have hle1 : (maximalIdeal C).spanFinrank ≤ (s.image (algebraMap A C)).card := by
        rw [← hmap_span]
        exact (Submodule.spanFinrank_span_le_ncard_of_finite (s.image (algebraMap A C)).finite_toSet).trans_eq
          (Set.ncard_coe_finset _)
      exact hle1.trans (Finset.card_image_le.trans_eq hs_card)
    have hspan : (maximalIdeal C).spanFinrank ≤ ringKrullDim C := by
      have hspanA : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A :=
        IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
      calc ((maximalIdeal C).spanFinrank : WithBot ℕ∞)
          ≤ ((maximalIdeal A).spanFinrank : WithBot ℕ∞) := by exact_mod_cast hspanC
        _ = ringKrullDim A := hspanA
        _ = ringKrullDim C := hkdim_AC
    exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le C hspan
  have hcmC : OAI.NumberTheory.Transcendence.Shared.CohenMacaulay C :=
    OAI.NumberTheory.Transcendence.Shared.CohenMacaulay.of_regular C
  have hkdim_fiber : ringKrullDim (C ⧸ (maximalIdeal B).map (algebraMap B C)) = 0 :=
    ringKrullDim_fiber_eq_zero_of_isIntegral (B := B) (C := C)
  have hdim_ineq : ringKrullDim B + ringKrullDim (C ⧸ (maximalIdeal B).map (algebraMap B C)) ≤
      ringKrullDim C := by
    rw [hkdim_fiber, add_zero, hkdim_BC]
  have hflatBC_hom : (algebraMap B C).Flat :=
    hcmC.miracle (algebraMap B C) hdim_ineq
  have : Module.Flat B C := RingHom.flat_algebraMap_iff.mp hflatBC_hom
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hBC_le : (maximalIdeal B).map (algebraMap B C) ≤ maximalIdeal C :=
    map_maximalIdeal_le (algebraMap B C)
  have hBC_ge : maximalIdeal C ≤ (maximalIdeal B).map (algebraMap B C) := by
    rw [← hC, IsScalarTower.algebraMap_eq A B C, ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le (algebraMap A B))
  have hBC : (maximalIdeal B).map (algebraMap B C) = maximalIdeal C :=
    le_antisymm hBC_le hBC_ge
  have hAB : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    apply Ideal.map_injective_of_faithfullyFlat (A := B) (B := C)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A B C, hC, ← hBC]
  have : Module.Finite (ResidueField A) (ResidueField B) :=
    finite_residueField_of_finite (A := A) (B := B)
  have hAB_et : Algebra.FormallyEtale A B :=
    formallyEtale_of_essFiniteType_of_map_maximalIdeal hAB
      (hkdim_BC.trans hkdim_AC.symm)
      (RingHom.trdegENat_of_finite (RingHom.finite_algebraMap.mpr inferInstance))
  have : Module.Finite (ResidueField B) (ResidueField C) :=
    finite_residueField_of_finite (A := B) (B := C)
  have : CharZero (ResidueField B) := by
    let φ : ResidueField A →+* ResidueField B :=
      Ideal.quotientMap (maximalIdeal B) (algebraMap A B)
        (by rw [← Ideal.map_le_iff_le_comap]; exact map_maximalIdeal_le (algebraMap A B))
    exact charZero_of_injective_ringHom' φ φ.injective
  have : PerfectField (ResidueField B) := perfectField_of_charZero (ResidueField B)
  have hBC_et : Algebra.FormallyEtale B C :=
    formallyEtale_of_essFiniteType_of_map_maximalIdeal hBC hkdim_BC.symm
      (RingHom.trdegENat_of_finite (RingHom.finite_algebraMap.mpr inferInstance))
  exact ⟨hAB_et, hBC_et⟩

/-- Pure local algebra left cancellation of formally étale maps:
if `A → B → C` are finite local homomorphisms of Noetherian local rings in characteristic zero
with `A → C` and `B → C` formally étale, then `A → B` is formally étale. -/
theorem formallyEtale_of_comp_formallyEtale_of_etale_right
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)] [IsLocalHom (algebraMap A C)]
    [Module.Finite A B] [Module.Finite B C]
    [CharZero (ResidueField A)]
    [Algebra.FormallyEtale A C] [Algebra.FormallyEtale B C] :
    Algebra.FormallyEtale A B := by
  have hAB : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B :=
    map_maximalIdeal_eq_of_comp_formallyEtale_of_etale_right (A := A) (B := B) (C := C)
  have : Algebra.FormallyUnramified A B := formallyUnramified_of_finite_of_map_maximalIdeal hAB
  have : Module.Finite A C := Module.Finite.trans B C
  have : Module.Flat A C := flat_of_finite_of_formallySmooth
  have : Module.Flat B C := flat_of_finite_of_formallySmooth
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat A B := flat_of_comp_of_faithfullyFlat (A := A) (B := B) (C := C)
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale A B := Algebra.Etale.of_formallyUnramified_of_flat
  exact inferInstance

/-- If `A → B → C` are local homomorphisms with `m_A C = m_C`, then the closed fiber
`C ⧸ m_B C` has Krull dimension `≤ 0`. -/
private lemma ringKrullDim_fiber_le_zero_of_map_maximalIdeal
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)]
    (hAC : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C) :
    ringKrullDim (C ⧸ (maximalIdeal B).map (algebraMap B C)) ≤ 0 := by
  classical
  let I : Ideal C := (maximalIdeal B).map (algebraMap B C)
  have hmA_le : maximalIdeal C ≤ I := by
    have hcomp_eq : algebraMap A C = (algebraMap B C).comp (algebraMap A B) :=
      IsScalarTower.algebraMap_eq A B C
    rw [← hAC, hcomp_eq, ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le (algebraMap A B))
  by_cases hI_top : I = ⊤
  · have : Subsingleton (C ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hI_top
    change ringKrullDim (C ⧸ I) ≤ 0
    unfold ringKrullDim Order.krullDim
    refine iSup_le fun l => ?_
    have h0 : l.length = 0 := by
      by_contra hne
      let i0 : Fin (l.length + 1) := ⟨0, by omega⟩
      let il : Fin (l.length + 1) := ⟨l.length, by omega⟩
      have hlt : l i0 < l il := l.strictMono (by show (0 : ℕ) < l.length; omega)
      exact hlt.ne (Subsingleton.elim (α := PrimeSpectrum (C ⧸ I)) (l i0) (l il))
    rw [h0]
    exact le_rfl
  · have : Nontrivial (C ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_top
    have hI_eq : I = maximalIdeal C :=
      ((maximalIdeal.isMaximal C).eq_of_le hI_top hmA_le).symm
    have hsub : Subsingleton (PrimeSpectrum (C ⧸ I)) := by
      refine ⟨fun p₁ p₂ => PrimeSpectrum.ext ?_⟩
      have hmax : ∀ p : PrimeSpectrum (C ⧸ I), p.asIdeal = ⊥ := by
        intro p
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hcI : c ∈ I := by
          by_contra hnm
          rw [hI_eq] at hnm
          have huC : IsUnit c := by
            by_contra hnu
            exact hnm ((IsLocalRing.mem_maximalIdeal c).mpr hnu)
          have huQ : IsUnit (Ideal.Quotient.mk I c) := huC.map (Ideal.Quotient.mk I)
          exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy huQ)
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hcI
      rw [hmax p₁, hmax p₂]
    change ringKrullDim (C ⧸ I) ≤ 0
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have h0 : l.length = 0 := by
      by_contra hne
      let i0 : Fin (l.length + 1) := ⟨0, by omega⟩
      let il : Fin (l.length + 1) := ⟨l.length, by omega⟩
      have hlt : l i0 < l il := l.strictMono (by show (0 : ℕ) < l.length; omega)
      exact hlt.ne (hsub.elim (l i0) (l il))
    rw [h0]
    exact le_rfl

/-- An essentially of finite type local homomorphism of local rings induces an essentially of
finite type residue field extension. -/
private lemma essFiniteType_residueField_of_essFiniteType
    {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B] :
    (ResidueField.map (algebraMap A B)).EssFiniteType := by
  classical
  obtain ⟨n, p, hp, g, hsur⟩ := Algebra.EssFiniteType.exists_local_presentation A B
  let P := Localization.AtPrime p
  have hr_loc : IsLocalHom (algebraMap A P) := by
    refine ⟨fun {a} hu => ?_⟩
    have huB : IsUnit (algebraMap A B a) := by
      have h1 := hu.map g.toRingHom
      rwa [show g.toRingHom (algebraMap A P a) = algebraMap A B a from g.commutes a] at h1
    exact (inferInstance : IsLocalHom (algebraMap A B)).map_nonunit a huB
  have : IsLocalHom (algebraMap A P) := hr_loc
  have : IsLocalHom g.toRingHom := IsLocalHom.of_surjective g.toRingHom hsur
  have h1 : (ResidueField.map (algebraMap A P)).EssFiniteType :=
    essFiniteType_residueField_atPrime (A := A) (n := n) p
  have hrg_eq : g.toRingHom.comp (algebraMap A P) = algebraMap A B :=
    RingHom.ext fun a => g.commutes a
  have hcomp : (ResidueField.map g.toRingHom).comp (ResidueField.map (algebraMap A P)) =
      ResidueField.map (algebraMap A B) := by
    ext x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue,
      IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue B) (RingHom.congr_fun hrg_eq a)
  have hg_sur : Function.Surjective (ResidueField.map g.toRingHom) := fun z => by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨p0, rfl⟩ := hsur b
    exact ⟨IsLocalRing.residue P p0, IsLocalRing.ResidueField.map_residue g.toRingHom p0⟩
  let _ : Algebra (ResidueField P) (ResidueField B) := (ResidueField.map g.toRingHom).toAlgebra
  have : Algebra.EssFiniteType (ResidueField P) (ResidueField B) :=
    Algebra.EssFiniteType.of_surjective
      { toRingHom := ResidueField.map g.toRingHom, commutes' := fun _ => rfl } hg_sur
  have hg_ft : (ResidueField.map g.toRingHom).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr this
  rw [← hcomp]
  exact RingHom.EssFiniteType.comp h1 hg_ft

/-- An algebraic essentially of finite type field extension is finite. -/
private lemma finite_of_essFiniteType_of_isAlgebraic
    {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] [Algebra.IsAlgebraic K L] :
    Module.Finite K L := by
  classical
  obtain ⟨n, p, hp, g, hsur⟩ := Algebra.EssFiniteType.exists_local_presentation K L
  let P := Localization.AtPrime p
  let S₀ : Subalgebra K L := Algebra.adjoin K
    (Set.range fun i : Fin n => g (algebraMap (MvPolynomial (Fin n) K) P (MvPolynomial.X i)))
  have hS₀_alg : Algebra.IsAlgebraic K S₀ := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq0, hqx⟩ := (inferInstance : Algebra.IsAlgebraic K L).isAlgebraic x.1
    refine ⟨q, hq0, ?_⟩
    apply Subtype.ext
    have hval : ∀ (p : Polynomial K), S₀.val (Polynomial.aeval x p) = Polynomial.aeval x.1 p := fun p => by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      change S₀.val.toRingHom (Polynomial.eval₂ (algebraMap K S₀) x p) = _
      rw [Polynomial.hom_eval₂]
      rfl
    change S₀.val (Polynomial.aeval x q) = S₀.val 0
    rw [hval q, hqx, map_zero]
  have hS₀_int : Algebra.IsIntegral K S₀ := hS₀_alg.isIntegral
  have hS₀_fin : Module.Finite K S₀ := by
    let gS : Finset S₀ := Finset.univ.image (fun i : Fin n =>
      (⟨g (algebraMap (MvPolynomial (Fin n) K) P (MvPolynomial.X i)),
        Algebra.subset_adjoin ⟨i, rfl⟩⟩ : S₀))
    let T : Subalgebra K S₀ := Algebra.adjoin K (gS : Set S₀)
    have hS₀_le : S₀ ≤ T.map S₀.val := by
      refine Algebra.adjoin_le fun y hy => ?_
      rcases hy with ⟨i, rfl⟩
      exact ⟨(⟨g (algebraMap (MvPolynomial (Fin n) K) P (MvPolynomial.X i)),
          Algebra.subset_adjoin ⟨i, rfl⟩⟩ : S₀),
        Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
    have hT_top : T = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨y, hy⟩ _
      obtain ⟨t, ht, hty⟩ := hS₀_le hy
      have : t = ⟨y, hy⟩ := Subtype.ext hty
      exact this ▸ ht
    have : Algebra.FiniteType K S₀ := ⟨⟨gS, hT_top⟩⟩
    exact Algebra.IsIntegral.finite
  have hS₀_all : ∀ z : L, z ∈ S₀ := by
    intro z
    obtain ⟨q0, rfl⟩ := hsur z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl q0
    have hmap_poly : ∀ f : MvPolynomial (Fin n) K,
        g (algebraMap (MvPolynomial (Fin n) K) P f) ∈ S₀ := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c =>
        have : g (algebraMap (MvPolynomial (Fin n) K) P (MvPolynomial.C c)) = algebraMap K L c := by
          have h1 : algebraMap (MvPolynomial (Fin n) K) P (MvPolynomial.C c) = algebraMap K P c := by
            change (algebraMap (MvPolynomial (Fin n) K) P) (algebraMap K (MvPolynomial (Fin n) K) c) = _
            rw [← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) P]
          rw [h1]
          exact g.commutes c
        rw [this]
        exact Subalgebra.algebraMap_mem S₀ c
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        exact add_mem ih₁ ih₂
      | mul_X f i ih =>
        rw [map_mul, map_mul]
        exact mul_mem ih (Algebra.subset_adjoin ⟨i, rfl⟩)
    have ha_mem : g (algebraMap (MvPolynomial (Fin n) K) P a) ∈ S₀ := hmap_poly a
    have hs_mem : g (algebraMap (MvPolynomial (Fin n) K) P s) ∈ S₀ := hmap_poly s
    let sL : L := g (algebraMap (MvPolynomial (Fin n) K) P s)
    have hs_ne : sL ≠ 0 := by
      intro h0
      have hu : IsUnit (algebraMap (MvPolynomial (Fin n) K) P s) :=
        IsLocalization.map_units P ⟨s, hs⟩
      exact (hu.map g.toRingHom).ne_zero h0
    let sS : S₀ := ⟨sL, hs_mem⟩
    have hsS_ne : sS ≠ 0 := fun h0 => hs_ne (congrArg Subtype.val h0)
    have hsS_int : IsIntegral K sS := Algebra.IsIntegral.isIntegral sS
    have hirr : Irreducible (minpoly K sS) := minpoly.irreducible hsS_int
    have hmin_c0 : (minpoly K sS).coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
      rcases hirr.isUnit_or_isUnit hq with h1 | h2
      · exact Polynomial.not_isUnit_X h1
      · obtain ⟨u, -, hu⟩ := Polynomial.isUnit_iff.mp h2
        have hmon : (minpoly K sS).Monic := minpoly.monic hsS_int
        have hu1 : (u : K) = 1 := by
          have hlc : (minpoly K sS).leadingCoeff = 1 := hmon
          rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, ← hu,
            Polynomial.leadingCoeff_C] at hlc
          exact hlc
        have hFX : minpoly K sS = Polynomial.X := by
          rw [hq, ← hu, hu1, Polynomial.C_1, mul_one]
        have haev := minpoly.aeval K sS
        rw [hFX, Polynomial.aeval_X] at haev
        exact hsS_ne haev
    have hmin_aeval : Polynomial.aeval sL (minpoly K sS) = 0 := by
      have h1 : Polynomial.aeval sS (minpoly K sS) = 0 := minpoly.aeval K sS
      have h2 := congrArg (Subtype.val : S₀ → L) h1
      rw [show (Subtype.val : S₀ → L) (Polynomial.aeval sS (minpoly K sS)) =
        Polynomial.aeval sL (minpoly K sS) by
          rw [Polynomial.aeval_def, Polynomial.aeval_def]
          change S₀.val.toRingHom (Polynomial.eval₂ (algebraMap K S₀) sS (minpoly K sS)) = _
          rw [Polynomial.hom_eval₂]
          rfl] at h2
      simpa using h2
    have hinv_mem : sL⁻¹ ∈ S₀ := by
      let c0 : K := (minpoly K sS).coeff 0
      let T : Polynomial K :=
        ∑ i ∈ Finset.range (minpoly K sS).natDegree,
          Polynomial.C ((minpoly K sS).coeff (i + 1)) * Polynomial.X ^ i
      have hsplit : Polynomial.C c0 + Polynomial.X * T = minpoly K sS := by
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (minpoly K sS), Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        rw [add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']
        ring
      have hrel : algebraMap K L c0 + sL * Polynomial.aeval sL T = 0 := by
        have h1 := congrArg (Polynomial.aeval sL) hsplit
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hmin_aeval] at h1
        exact h1
      have hmul : sL * (algebraMap K L (-c0⁻¹) * Polynomial.aeval sL T) = 1 := by
        calc sL * (algebraMap K L (-c0⁻¹) * Polynomial.aeval sL T)
            = algebraMap K L (-c0⁻¹) * (sL * Polynomial.aeval sL T) := by ring
          _ = algebraMap K L (-c0⁻¹) * (-algebraMap K L c0) := by
              rw [show sL * Polynomial.aeval sL T = -algebraMap K L c0 from eq_neg_of_add_eq_zero_right hrel]
          _ = 1 := by rw [← map_neg, ← map_mul, neg_mul_neg, inv_mul_cancel₀ hmin_c0, map_one]
      have heq_inv : algebraMap K L (-c0⁻¹) * Polynomial.aeval sL T = sL⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [← heq_inv]
      have hT_lt : T.natDegree < (minpoly K sS).natDegree := by
        by_cases hT0 : T = 0
        · rw [hT0, Polynomial.natDegree_zero]; exact minpoly.natDegree_pos hsS_int
        · have h1 : Polynomial.X * T = minpoly K sS - Polynomial.C c0 :=
            eq_sub_of_add_eq' hsplit
          have hXT : (Polynomial.X * T).natDegree ≤ (minpoly K sS).natDegree := by
            rw [h1]
            exact (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl (by simp))
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hT0, Polynomial.natDegree_X] at hXT
          omega
      exact S₀.mul_mem (Subalgebra.algebraMap_mem S₀ _) (by
        rw [Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range' (p := T) (f := algebraMap K L) (x := sL) hT_lt]
        exact S₀.sum_mem fun i _ => S₀.mul_mem (Subalgebra.algebraMap_mem S₀ _) (S₀.pow_mem hs_mem i))
    have hmk_eq : g (IsLocalization.mk' P a ⟨s, hs⟩) =
        g (algebraMap (MvPolynomial (Fin n) K) P a) * sL⁻¹ := by
      have hspec : sL * g (IsLocalization.mk' P a ⟨s, hs⟩) =
          g (algebraMap (MvPolynomial (Fin n) K) P a) := by
        change g (algebraMap (MvPolynomial (Fin n) K) P s) *
            g (IsLocalization.mk' P a ⟨s, hs⟩) = g (algebraMap (MvPolynomial (Fin n) K) P a)
        rw [← map_mul, mul_comm, IsLocalization.mk'_spec]
      calc g (IsLocalization.mk' P a ⟨s, hs⟩)
          = g (IsLocalization.mk' P a ⟨s, hs⟩) * 1 := (mul_one _).symm
        _ = g (IsLocalization.mk' P a ⟨s, hs⟩) * (sL * sL⁻¹) := by rw [mul_inv_cancel₀ hs_ne]
        _ = (sL * g (IsLocalization.mk' P a ⟨s, hs⟩)) * sL⁻¹ := by ring
        _ = g (algebraMap (MvPolynomial (Fin n) K) P a) * sL⁻¹ := by rw [hspec]
    rw [hmk_eq]
    exact S₀.mul_mem ha_mem hinv_mem
  let eS : S₀ ≃ₗ[K] L :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, hS₀_all z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv eS

/-- A field extension of transcendence degree zero is algebraic. -/
private lemma isAlgebraic_of_trdegENat_eq_zero
    {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    (h : (Algebra.trdeg K L).toENat = 0) :
    Algebra.IsAlgebraic K L :=
  trdeg_eq_zero_iff.mp (Cardinal.toENat_eq_zero.mp h)

/-- Essentially of finite type variant of `formallyEtale_of_comp_formallyEtale`:
if `A → B → C` are local homomorphisms of Noetherian regular local rings with
`A → B → C` essentially of finite type, `ringKrullDim B = ringKrullDim A`,
`ringKrullDim C = ringKrullDim A`, `CharZero (ResidueField A)`,
`(ResidueField.map (algebraMap A B)).trdegENat = 0`,
`(ResidueField.map (algebraMap B C)).trdegENat = 0`, and `A → C` formally étale,
then both `A → B` and `B → C` are formally étale. -/
private lemma formallyEtale_of_comp_formallyEtale_essFiniteType
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing C]
    [IsRegularLocalRing A] [IsRegularLocalRing B]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)] [IsLocalHom (algebraMap A C)]
    [Algebra.EssFiniteType A B] [Algebra.EssFiniteType B C]
    [CharZero (ResidueField A)]
    (hkdim_BA : ringKrullDim B = ringKrullDim A)
    (hkdim_CA : ringKrullDim C = ringKrullDim A)
    (htr_AB : (ResidueField.map (algebraMap A B)).trdegENat = 0)
    (htr_BC : (ResidueField.map (algebraMap B C)).trdegENat = 0)
    [Algebra.FormallyEtale A C] :
    Algebra.FormallyEtale A B ∧ Algebra.FormallyEtale B C := by
  classical
  have : Algebra.EssFiniteType A C := Algebra.EssFiniteType.comp A B C
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing A B
  have : IsNoetherianRing C := Algebra.EssFiniteType.isNoetherianRing A C
  have : Algebra.FormallySmooth A C := inferInstance
  have : Module.Flat A C := Algebra.FormallySmooth.flat_of_local A C
  have : Module.FaithfullyFlat A C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsRegularLocalRing C :=
    RingHom.FormallySmooth.regular (R := A) (S := C) (f := algebraMap A C)
      (RingHom.formallySmooth_algebraMap.mpr inferInstance)
      (RingHom.essFiniteType_algebraMap.mpr inferInstance)
  have hkdim_CB : ringKrullDim C = ringKrullDim B := hkdim_CA.trans hkdim_BA.symm
  have hAC : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C :=
    Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := C)
  have hkdim_fiber_le : ringKrullDim (C ⧸ (maximalIdeal B).map (algebraMap B C)) ≤ 0 :=
    ringKrullDim_fiber_le_zero_of_map_maximalIdeal (A := A) (B := B) (C := C) hAC
  have hcmC : OAI.NumberTheory.Transcendence.Shared.CohenMacaulay C :=
    OAI.NumberTheory.Transcendence.Shared.CohenMacaulay.of_regular C
  have hdim_ineq : ringKrullDim B + ringKrullDim (C ⧸ (maximalIdeal B).map (algebraMap B C)) ≤
      ringKrullDim C := by
    calc ringKrullDim B + ringKrullDim (C ⧸ (maximalIdeal B).map (algebraMap B C))
        ≤ ringKrullDim B + 0 := add_le_add_right hkdim_fiber_le _
      _ = ringKrullDim B := add_zero _
      _ = ringKrullDim C := hkdim_CB.symm
  have hflatBC_hom : (algebraMap B C).Flat := hcmC.miracle (algebraMap B C) hdim_ineq
  have : Module.Flat B C := RingHom.flat_algebraMap_iff.mp hflatBC_hom
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hBC_le : (maximalIdeal B).map (algebraMap B C) ≤ maximalIdeal C :=
    map_maximalIdeal_le (algebraMap B C)
  have hBC_ge : maximalIdeal C ≤ (maximalIdeal B).map (algebraMap B C) := by
    rw [← hAC, IsScalarTower.algebraMap_eq A B C, ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le (algebraMap A B))
  have hBC : (maximalIdeal B).map (algebraMap B C) = maximalIdeal C :=
    le_antisymm hBC_le hBC_ge
  have hAB : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    apply Ideal.map_injective_of_faithfullyFlat (A := B) (B := C)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A B C, hAC, ← hBC]
  have : PerfectField (ResidueField A) := perfectField_of_charZero (ResidueField A)
  have hft_AB : (ResidueField.map (algebraMap A B)).EssFiniteType :=
    essFiniteType_residueField_of_essFiniteType (A := A) (B := B)
  have hft_BC : (ResidueField.map (algebraMap B C)).EssFiniteType :=
    essFiniteType_residueField_of_essFiniteType (A := B) (B := C)
  have : Algebra.EssFiniteType (ResidueField A) (ResidueField B) :=
    RingHom.essFiniteType_algebraMap.mp hft_AB
  have : Algebra.IsAlgebraic (ResidueField A) (ResidueField B) :=
    isAlgebraic_of_trdegENat_eq_zero htr_AB
  have : Module.Finite (ResidueField A) (ResidueField B) :=
    finite_of_essFiniteType_of_isAlgebraic (K := ResidueField A) (L := ResidueField B)
  have hAB_et : Algebra.FormallyEtale A B :=
    formallyEtale_of_essFiniteType_of_map_maximalIdeal hAB hkdim_BA htr_AB
  have : CharZero (ResidueField B) :=
    charZero_of_injective_ringHom' (R := ResidueField A) (S := ResidueField B)
      (ResidueField.map (algebraMap A B)) (ResidueField.map (algebraMap A B)).injective
  have : PerfectField (ResidueField B) := perfectField_of_charZero (ResidueField B)
  have : Algebra.EssFiniteType (ResidueField B) (ResidueField C) :=
    RingHom.essFiniteType_algebraMap.mp hft_BC
  have : Algebra.IsAlgebraic (ResidueField B) (ResidueField C) :=
    isAlgebraic_of_trdegENat_eq_zero htr_BC
  have : Module.Finite (ResidueField B) (ResidueField C) :=
    finite_of_essFiniteType_of_isAlgebraic (K := ResidueField B) (L := ResidueField C)
  have hBC_et : Algebra.FormallyEtale B C :=
    formallyEtale_of_essFiniteType_of_map_maximalIdeal hBC hkdim_CB htr_BC
  exact ⟨hAB_et, hBC_et⟩

private lemma isIntegral_prod_iff {B R₁ R₂ : Type*} [CommRing B] [CommRing R₁] [CommRing R₂]
    [Algebra B R₁] [Algebra B R₂] (x : R₁) (y : R₂) :
    IsIntegral B (x, y) ↔ IsIntegral B x ∧ IsIntegral B y := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    have h1 : Polynomial.eval₂ (algebraMap B R₁) x p = 0 := by
      calc Polynomial.eval₂ (algebraMap B R₁) x p
          = Polynomial.eval₂ ((RingHom.fst R₁ R₂).comp (algebraMap B (R₁ × R₂))) ((RingHom.fst R₁ R₂) (x, y)) p := rfl
        _ = (RingHom.fst R₁ R₂) (Polynomial.eval₂ (algebraMap B (R₁ × R₂)) (x, y) p) :=
            (Polynomial.hom_eval₂ p (algebraMap B (R₁ × R₂)) (RingHom.fst R₁ R₂) (x, y)).symm
        _ = 0 := (congrArg (RingHom.fst R₁ R₂) hpe).trans (map_zero _)
    have h2 : Polynomial.eval₂ (algebraMap B R₂) y p = 0 := by
      calc Polynomial.eval₂ (algebraMap B R₂) y p
          = Polynomial.eval₂ ((RingHom.snd R₁ R₂).comp (algebraMap B (R₁ × R₂))) ((RingHom.snd R₁ R₂) (x, y)) p := rfl
        _ = (RingHom.snd R₁ R₂) (Polynomial.eval₂ (algebraMap B (R₁ × R₂)) (x, y) p) :=
            (Polynomial.hom_eval₂ p (algebraMap B (R₁ × R₂)) (RingHom.snd R₁ R₂) (x, y)).symm
        _ = 0 := (congrArg (RingHom.snd R₁ R₂) hpe).trans (map_zero _)
    exact ⟨⟨p, hp, h1⟩, ⟨p, hp, h2⟩⟩
  · rintro ⟨⟨p, hp, hpe⟩, ⟨q, hq, hqe⟩⟩
    refine ⟨p * q, hp.mul hq, ?_⟩
    rw [Polynomial.eval₂_mul]
    let u := Polynomial.eval₂ (algebraMap B (R₁ × R₂)) (x, y) p
    let v := Polynomial.eval₂ (algebraMap B (R₁ × R₂)) (x, y) q
    have hu1 : u.1 = 0 := by
      change RingHom.fst R₁ R₂ (Polynomial.eval₂ (algebraMap B (R₁ × R₂)) (x, y) p) = 0
      rw [Polynomial.hom_eval₂]
      exact hpe
    have hv2 : v.2 = 0 := by
      change RingHom.snd R₁ R₂ (Polynomial.eval₂ (algebraMap B (R₁ × R₂)) (x, y) q) = 0
      rw [Polynomial.hom_eval₂]
      exact hqe
    have hu : u = (0, u.2) := Prod.ext hu1 rfl
    have hv : v = (v.1, 0) := Prod.ext rfl hv2
    change u * v = 0
    rw [hu, hv]
    simp

private def integralClosureProdEquiv (B R₁ R₂ : Type*) [CommRing B] [CommRing R₁] [CommRing R₂]
    [Algebra B R₁] [Algebra B R₂] :
    integralClosure B (R₁ × R₂) ≃ₐ[B] integralClosure B R₁ × integralClosure B R₂ where
  toFun x :=
    (⟨x.1.1, ((isIntegral_prod_iff (B := B) x.1.1 x.1.2).mp x.2).1⟩,
     ⟨x.1.2, ((isIntegral_prod_iff (B := B) x.1.1 x.1.2).mp x.2).2⟩)
  invFun p :=
    ⟨(p.1.1, p.2.1), (isIntegral_prod_iff (B := B) p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def localizationProdFstEquiv {D R' : Type} [CommRing D] [CommRing R']
    (qD : Ideal D) [Ideal.IsPrime qD] :
    Localization.AtPrime (qD.comap (RingHom.fst D R')) ≃+* Localization.AtPrime qD := by
  let p := qD.comap (RingHom.fst D R')
  let Lp := Localization.AtPrime p
  let Lq := Localization.AtPrime qD
  have hfwd : ∀ u : p.primeCompl, IsUnit (((algebraMap D Lq).comp (RingHom.fst D R')) u) := fun u =>
    IsLocalization.map_units Lq (⟨u.1.1, u.2⟩ : qD.primeCompl)
  let toFun : Lp →+* Lq :=
    IsLocalization.lift (M := p.primeCompl) (g := (algebraMap D Lq).comp (RingHom.fst D R')) hfwd
  have h10_mem : ((1 : D), (0 : R')) ∈ p.primeCompl := fun h =>
    (inferInstance : qD.IsPrime).ne_top
      (Ideal.eq_top_of_isUnit_mem qD h (isUnit_one (M := D)))
  have heq : ∀ a b : D × R', (∃ u : p.primeCompl, (u : D × R') * a = (u : D × R') * b) →
      algebraMap (D × R') Lp a = algebraMap (D × R') Lp b := fun a b ⟨u, hu⟩ =>
    (IsLocalization.eq_iff_exists p.primeCompl Lp).mpr ⟨u, hu⟩
  let gD : D →+* Lp :=
    { toFun := fun d => algebraMap (D × R') Lp (d, (0 : R'))
      map_one' := by
        rw [← map_one (algebraMap (D × R') Lp)]
        apply heq; refine ⟨⟨(1, 0), h10_mem⟩, ?_⟩; apply Prod.ext <;> simp
      map_mul' := fun d₁ d₂ => by
        rw [← map_mul (algebraMap (D × R') Lp)]
        apply heq; refine ⟨⟨(1, 0), h10_mem⟩, ?_⟩; apply Prod.ext <;> simp
      map_zero' := by
        rw [← map_zero (algebraMap (D × R') Lp)]
        apply heq; refine ⟨⟨(1, 0), h10_mem⟩, ?_⟩; apply Prod.ext <;> simp
      map_add' := fun d₁ d₂ => by
        rw [← map_add (algebraMap (D × R') Lp)]
        apply heq; refine ⟨⟨(1, 0), h10_mem⟩, ?_⟩; apply Prod.ext <;> simp }
  let invFun : Lq →+* Lp :=
    IsLocalization.lift (M := qD.primeCompl) (g := gD) (fun u =>
      IsLocalization.map_units Lp (⟨(u.1, (0 : R')), u.2⟩ : p.primeCompl))
  have hkill_snd : ∀ r : R', algebraMap (D × R') Lp (0, r) = 0 := fun r => by
    have hu : IsUnit (algebraMap (D × R') Lp ((1 : D), (0 : R'))) :=
      IsLocalization.map_units Lp (⟨((1 : D), (0 : R')), h10_mem⟩ : p.primeCompl)
    apply hu.mul_left_cancel
    rw [mul_zero, ← map_mul]
    have h00 : ((1 : D), (0 : R')) * ((0 : D), r) = 0 := by apply Prod.ext <;> simp
    rw [h00, map_zero]
  have halg_eq : ∀ d : D, ∀ r : R', algebraMap (D × R') Lp (d, r) = gD d := fun d r => by
    have h1 : ((d, r) : D × R') = (d, (0 : R')) + (0, r) := by apply Prod.ext <;> simp
    rw [h1, map_add, hkill_snd r, add_zero]
    rfl
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => ?_
      right_inv := fun x => ?_
      map_mul' := map_mul toFun
      map_add' := map_add toFun }
  · have hcomp : invFun.comp toFun = RingHom.id Lp := by
      apply IsLocalization.ringHom_ext p.primeCompl
      ext ⟨d, r⟩
      simp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun]
      rw [IsLocalization.lift_eq]
      change IsLocalization.lift (M := qD.primeCompl) (g := gD) _
        (algebraMap D Lq d) = algebraMap (D × R') Lp (d, r)
      rw [IsLocalization.lift_eq, halg_eq d r]
    exact RingHom.congr_fun hcomp x
  · have hcomp : toFun.comp invFun = RingHom.id Lq := by
      apply IsLocalization.ringHom_ext qD.primeCompl
      ext d
      simp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun]
      rw [IsLocalization.lift_eq]
      change IsLocalization.lift hfwd (algebraMap (D × R') Lp (d, (0 : R'))) = algebraMap D Lq d
      rw [IsLocalization.lift_eq]
      rfl
    exact RingHom.congr_fun hcomp x

private lemma localizationProdFstEquiv_algebraMap {D R' : Type} [CommRing D] [CommRing R']
    (qD : Ideal D) [qD.IsPrime] (x : D × R') :
    localizationProdFstEquiv qD
      (algebraMap (D × R') (Localization.AtPrime (qD.comap (RingHom.fst D R'))) x) =
      algebraMap D (Localization.AtPrime qD) x.1 := by
  let f : Localization.AtPrime (qD.comap (RingHom.fst D R')) →+* Localization.AtPrime qD :=
    IsLocalization.lift (M := (qD.comap (RingHom.fst D R')).primeCompl)
      (S := Localization.AtPrime (qD.comap (RingHom.fst D R')))
      (P := Localization.AtPrime qD)
      (g := (algebraMap D (Localization.AtPrime qD)).comp (RingHom.fst D R'))
      (fun u => IsLocalization.map_units (Localization.AtPrime qD) (⟨u.1.1, u.2⟩ : qD.primeCompl))
  have heq : (localizationProdFstEquiv qD).toRingHom = f := rfl
  change (localizationProdFstEquiv qD).toRingHom
      (algebraMap (D × R') (Localization.AtPrime (qD.comap (RingHom.fst D R'))) x) = _
  rw [heq]
  exact IsLocalization.lift_eq (M := (qD.comap (RingHom.fst D R')).primeCompl)
    (S := Localization.AtPrime (qD.comap (RingHom.fst D R')))
    (P := Localization.AtPrime qD) _ x

private lemma flat_of_formallyEtale_of_essFiniteType {R S : Type} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyEtale R S] :
    Module.Flat R S := by
  classical
  obtain ⟨s, hloc⟩ := Algebra.EssFiniteType.cond (R := R) (S := S)
  let B : Subalgebra R S := Algebra.adjoin R (s : Set S)
  have hBft : Algebra.FiniteType R B := by
    refine ⟨⟨s.attach.image (fun x => ⟨x.1, Algebra.subset_adjoin x.2⟩), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨b, hb⟩ _
    suffices h : ∀ x (hx : x ∈ B),
        (⟨x, hx⟩ : B) ∈ Algebra.adjoin R (↑(s.attach.image (fun x => (⟨x.1, Algebra.subset_adjoin x.2⟩ : B))) : Set B) from
      h b hb
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      have hys : y ∈ s := by simpa [B] using hy
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨y, hys⟩, Finset.mem_attach _ _, rfl⟩))
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add y z _ _ ihy ihz => exact add_mem ihy ihz
    | mul y z _ _ ihy ihz => exact mul_mem ihy ihz
  obtain ⟨n, p, hp⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := B)).mp hBft
  let M : Submonoid B := Submonoid.comap (algebraMap B S) (IsUnit.submonoid S)
  let N : Submonoid (MvPolynomial (Fin n) R) := M.comap p.toRingHom
  let P := Localization N
  let gP : MvPolynomial (Fin n) R →+* S := (algebraMap B S).comp p.toRingHom
  have hgP : ∀ u : N, IsUnit (gP u) := fun u => u.2
  let fP : P →+* S := IsLocalization.lift (M := N) (S := P) (g := gP) hgP
  let : Algebra P S := fP.toAlgebra
  have hcomm_r : ∀ r : R,
      fP (algebraMap (MvPolynomial (Fin n) R) P (algebraMap R (MvPolynomial (Fin n) R) r)) =
        algebraMap R S r := fun r =>
    (IsLocalization.lift_eq (M := N) (S := P) (g := gP) hgP _).trans
      (congrArg (algebraMap B S) (p.commutes r))
  have : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq fun r => (hcomm_r r).symm
  let fAlg : P →ₐ[R] S := { toRingHom := fP, commutes' := fun r => hcomm_r r }
  have hfSurj : Function.Surjective fAlg := by
    intro z
    obtain ⟨⟨b, ⟨m, hm⟩⟩, hmz⟩ := IsLocalization.surj (M := M) (S := S) z
    dsimp only at hmz
    obtain ⟨a, ha⟩ := hp b
    obtain ⟨u, hu⟩ := hp m
    have huN : u ∈ N := show IsUnit (gP u) by change IsUnit ((algebraMap B S) (p u)); rw [hu]; exact hm
    refine ⟨IsLocalization.mk' P a ⟨u, huN⟩, ?_⟩
    change fP (IsLocalization.mk' P a ⟨u, huN⟩) = z
    have hm_unit : IsUnit ((algebraMap B S) m) := hm
    have hu' : fP (algebraMap (MvPolynomial (Fin n) R) P u) = (algebraMap B S) m := by
      dsimp only [fP]
      rw [IsLocalization.lift_eq (M := N) (S := P) (g := gP) hgP u]
      exact congrArg (algebraMap B S) hu
    have ha' : fP (algebraMap (MvPolynomial (Fin n) R) P a) = (algebraMap B S) b := by
      dsimp only [fP]
      rw [IsLocalization.lift_eq (M := N) (S := P) (g := gP) hgP a]
      exact congrArg (algebraMap B S) ha
    have hmk1 : algebraMap (MvPolynomial (Fin n) R) P u * IsLocalization.mk' P a ⟨u, huN⟩ = algebraMap (MvPolynomial (Fin n) R) P a := by
      rw [mul_comm]
      exact IsLocalization.mk'_spec (S := P) a ⟨u, huN⟩
    apply hm_unit.mul_left_cancel
    have hmulc : IsLocalization.mk' P a ⟨u, huN⟩ * algebraMap (MvPolynomial (Fin n) R) P u = algebraMap (MvPolynomial (Fin n) R) P a := by simp
    rw [mul_comm ((algebraMap B S) m) (fP _), ← hu', ← map_mul, hmulc, ha', hu', mul_comm _ z, hmz]
  exact Algebra.FormallySmooth.flat_of_algHom_of_isNoetherianRing (S := P) fAlg hfSurj

set_option maxHeartbeats 800000 in
/-- Right cancellation of formal étaleness for essentially-of-finite-type
local homomorphisms of Noetherian local rings. -/
private lemma formallyEtale_of_comp_of_formallyEtale_right
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing S] [IsLocalRing T] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsLocalHom (algebraMap S T)]
    [Algebra.EssFiniteType R S] [Algebra.EssFiniteType S T]
    [Algebra.FormallyEtale R T] [Algebra.FormallyEtale S T] :
    Algebra.FormallyEtale R S := by
  have : Algebra.EssFiniteType R T := Algebra.EssFiniteType.comp R S T
  have : Module.Flat R T := flat_of_formallyEtale_of_essFiniteType
  have : Module.Flat S T := flat_of_formallyEtale_of_essFiniteType
  have : Module.FaithfullyFlat S T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat R S := flat_of_comp_of_faithfullyFlat (A := R) (B := S) (C := T)
  have : Subsingleton (Algebra.H1Cotangent R T) :=
    (inferInstance : Algebra.FormallySmooth R T).subsingleton_h1Cotangent
  have : Subsingleton (Algebra.H1Cotangent S T) :=
    (inferInstance : Algebra.FormallySmooth S T).subsingleton_h1Cotangent
  have : Subsingleton Ω[T⁄R] := inferInstance
  have hex1 := Algebra.H1Cotangent.exact_δ_mapBaseChange R S T
  have htriv_kaehler : Subsingleton (T ⊗[S] Ω[S⁄R]) :=
    subsingleton_of_forall_eq 0 fun x => by
      have h0 : KaehlerDifferential.mapBaseChange R S T x = 0 := Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := (hex1 x).mp h0
      rw [Subsingleton.elim y 0, map_zero] at hy
      exact hy.symm
  have : Subsingleton Ω[S⁄R] :=
    Module.FaithfullyFlat.lTensor_reflects_triviality S T Ω[S⁄R]
  have : Algebra.FormallyUnramified R S := ⟨this⟩
  -- Present `S` as a localization of a finite-type `R`-subalgebra `B` at `Q = 𝔪_S ∩ B`.
  let B := Algebra.EssFiniteType.subalgebra R S
  let Q : Ideal B := Ideal.comap (algebraMap B S) (IsLocalRing.maximalIdeal S)
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ_compl : Q.primeCompl = Algebra.EssFiniteType.submonoid R S := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, Q, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not, Algebra.EssFiniteType.submonoid, Submonoid.mem_comap,
      IsUnit.mem_submonoid_iff]
    rfl
  have : IsLocalization.AtPrime S Q := by
    rw [IsLocalization.AtPrime, hQ_compl]
    exact inferInstance
  have : Algebra.IsUnramifiedAt R Q := by
    rw [Algebra.IsUnramifiedAt, Algebra.formallyUnramified_iff]
    have e : Localization.AtPrime Q ≃ₐ[R] S :=
      (IsLocalization.algEquiv Q.primeCompl S (Localization.AtPrime Q)).symm.restrictScalars R
    exact (Algebra.FormallyUnramified.of_equiv e.symm).subsingleton_kaehlerDifferential
  obtain ⟨f, hfQ, P, φ, hφ_surj⟩ :=
    Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) Q
  have hfS_unit : IsUnit (IsScalarTower.toAlgHom R B S f) :=
    IsLocalization.map_units (M := Q.primeCompl) S ⟨f, hfQ⟩
  let ψ_away : Localization.Away f →ₐ[R] S :=
    { toRingHom := IsLocalization.Away.lift f hfS_unit
      commutes' := fun r => by
        change IsLocalization.Away.lift f hfS_unit (algebraMap B (Localization.Away f) (algebraMap R B r)) = _
        rw [IsLocalization.Away.lift_eq]
        rfl }
  have hψ_away_B : ∀ b : B, ψ_away (algebraMap B (Localization.Away f) b) = algebraMap B S b := fun b =>
    IsLocalization.Away.lift_eq (S := Localization.Away f) f hfS_unit b
  let ψ₀ : P.Ring →ₐ[R] S := ψ_away.comp φ
  let 𝔭 : Ideal P.Ring := Ideal.comap ψ₀.toRingHom (IsLocalRing.maximalIdeal S)
  have : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  let P₁ := Localization.AtPrime 𝔭
  have : Algebra.FormallyEtale R P₁ := inferInstance
  have : Algebra.EssFiniteType R P.Ring := inferInstance
  have : Algebra.EssFiniteType R P₁ := Algebra.EssFiniteType.comp R P.Ring P₁
  have : IsNoetherianRing P₁ := Algebra.EssFiniteType.isNoetherianRing R P₁
  have hψ₀_units : ∀ u : 𝔭.primeCompl, IsUnit (ψ₀.toRingHom u) := fun ⟨u, hu⟩ => by
    rw [← IsLocalRing.notMem_maximalIdeal]
    exact hu
  let ψ : P₁ →ₐ[R] S :=
    { toRingHom := IsLocalization.lift (M := 𝔭.primeCompl) (S := P₁) (g := ψ₀.toRingHom) hψ₀_units
      commutes' := fun r => by
        change IsLocalization.lift (M := 𝔭.primeCompl) (S := P₁) (g := ψ₀.toRingHom) hψ₀_units
          (algebraMap P.Ring P₁ (algebraMap R P.Ring r)) = algebraMap R S r
        rw [IsLocalization.lift_eq]
        exact ψ₀.commutes r }
  have hψ_P : ∀ p : P.Ring, ψ (algebraMap P.Ring P₁ p) = ψ₀ p := fun p =>
    IsLocalization.lift_eq (M := 𝔭.primeCompl) (S := P₁) (g := ψ₀.toRingHom) hψ₀_units p
  have hψ_surj : Function.Surjective ψ := by
    intro s
    obtain ⟨⟨b, ⟨t, ht⟩⟩, hs⟩ := IsLocalization.surj Q.primeCompl s
    obtain ⟨p₁, hp₁⟩ := hφ_surj (algebraMap B (Localization.Away f) b)
    obtain ⟨p₂, hp₂⟩ := hφ_surj (algebraMap B (Localization.Away f) t)
    have hp₂_𝔭 : p₂ ∈ 𝔭.primeCompl := by
      change ψ₀ p₂ ∉ IsLocalRing.maximalIdeal S
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      change IsUnit (ψ_away (φ p₂))
      rw [hp₂, hψ_away_B]
      exact IsLocalization.map_units (M := Q.primeCompl) S ⟨t, ht⟩
    refine ⟨IsLocalization.mk' P₁ p₁ ⟨p₂, hp₂_𝔭⟩, ?_⟩
    have hu_t : IsUnit (algebraMap B S t) :=
      IsLocalization.map_units (M := Q.primeCompl) S ⟨t, ht⟩
    have hmk : ψ (IsLocalization.mk' P₁ p₁ ⟨p₂, hp₂_𝔭⟩) * algebraMap B S t = algebraMap B S b := by
      have hspec : ψ (IsLocalization.mk' P₁ p₁ ⟨p₂, hp₂_𝔭⟩) * ψ (algebraMap P.Ring P₁ p₂) =
          ψ (algebraMap P.Ring P₁ p₁) := by
        rw [← map_mul]
        exact congrArg ψ (IsLocalization.mk'_spec (S := P₁) p₁ ⟨p₂, hp₂_𝔭⟩)
      rw [hψ_P, hψ_P] at hspec
      have h1 : ψ₀ p₁ = algebraMap B S b := by
        change ψ_away (φ p₁) = _; rw [hp₁, hψ_away_B]
      have h2 : ψ₀ p₂ = algebraMap B S t := by
        change ψ_away (φ p₂) = _; rw [hp₂, hψ_away_B]
      rw [h1, h2] at hspec
      exact hspec
    exact hu_t.mul_right_cancel (hmk.trans hs.symm)
  -- `I = ker ψ : Ideal P₁` satisfies `I ≤ maximalIdeal P₁`, `I.FG`.
  let I : Ideal P₁ := RingHom.ker ψ.toRingHom
  have hI_le : I ≤ IsLocalRing.maximalIdeal P₁ := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h0 : ψ x = 0 := RingHom.mem_ker.mp hx
    have h1 : (1 : S) = 0 := by
      have hsu : IsUnit (ψ x) := hu.map ψ.toRingHom
      rw [h0] at hsu
      exact (hsu.ne_zero rfl).elim
    exact one_ne_zero h1
  have hI_fg : I.FG := IsNoetherian.noetherian I
  -- Step 3: `P₁ → T` is faithfully flat and `S ⊗[P₁] T ≃ₐ[S] T`, forcing `I = ker ψ = ⊥`.
  let : Algebra P₁ T := ((algebraMap S T).comp ψ.toRingHom).toAlgebra
  have : IsScalarTower R P₁ T := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R T) r = algebraMap S T (ψ (algebraMap R P₁ r))
    rw [ψ.commutes]
    exact IsScalarTower.algebraMap_apply R S T r
  have hP₁T_fe : Algebra.FormallyEtale P₁ T := Algebra.FormallyEtale.of_restrictScalars (R := R)
  have hP₁T_ess : Algebra.EssFiniteType P₁ T := by
    have h1 : (algebraMap P₁ T).EssFiniteType :=
      RingHom.EssFiniteType.of_comp (algebraMap R P₁) (by
        rw [← IsScalarTower.algebraMap_eq R P₁ T]
        exact RingHom.essFiniteType_algebraMap.mpr (inferInstance : Algebra.EssFiniteType R T))
    exact RingHom.essFiniteType_algebraMap.mp h1
  have hP₁T_flat : Module.Flat P₁ T := by
    have : Algebra.FormallyEtale P₁ T := hP₁T_fe
    exact flat_of_formallyEtale_of_essFiniteType
  have hψ_local : IsLocalHom ψ.toRingHom := by
    constructor
    intro x hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨w, hw⟩ := hψ_surj v
    have h1 : ψ (x * w) = 1 := by rw [map_mul, hw]; exact hv
    have hxw_unit : IsUnit (x * w) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hxwm
      have hsub : (1 : P₁) - x * w ∈ I := by
        change ψ (1 - x * w) = 0
        rw [map_sub, map_one, h1, sub_self]
      have h1m : (1 : P₁) ∈ IsLocalRing.maximalIdeal P₁ := by
        have := (IsLocalRing.maximalIdeal P₁).add_mem (hI_le hsub) hxwm
        simp at this
      exact ((IsLocalRing.mem_maximalIdeal _).mp h1m) isUnit_one
    exact isUnit_of_mul_isUnit_left hxw_unit
  have hcomp_P₁T : algebraMap P₁ T = (algebraMap S T).comp ψ.toRingHom := rfl
  let : IsLocalHom (algebraMap P₁ T) := by
    rw [hcomp_P₁T]
    exact RingHom.isLocalHom_comp (algebraMap S T) ψ.toRingHom
  let : Algebra P₁ S := ψ.toAlgebra
  have : IsScalarTower P₁ S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.FaithfullyFlat P₁ T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let μ_base : S ⊗[P₁] T →ₐ[P₁] T :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom P₁ S T) (AlgHom.id P₁ T)
      (fun _ _ => Commute.all _ _)
  let μ : S ⊗[P₁] T →ₐ[S] T :=
    { toRingHom := μ_base.toRingHom
      commutes' := fun s => by
        change μ_base (algebraMap S (S ⊗[P₁] T) s) = algebraMap S T s
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
        rfl }
  have hinc_comm : ∀ s : S, (1 : S) ⊗ₜ[P₁] algebraMap S T s = s ⊗ₜ[P₁] (1 : T) := fun s => by
    obtain ⟨p, rfl⟩ := hψ_surj s
    have h1 : algebraMap S T (ψ p) = algebraMap P₁ T p := rfl
    rw [h1]
    exact (Algebra.TensorProduct.includeRight : T →ₐ[P₁] S ⊗[P₁] T).commutes p
  let ι : T →ₐ[S] S ⊗[P₁] T :=
    { toRingHom := Algebra.TensorProduct.includeRight.toRingHom
      commutes' := fun s => hinc_comm s }
  have hιμ : ∀ z : S ⊗[P₁] T, ι (μ z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul s t =>
      change (1 : S) ⊗ₜ[P₁] (algebraMap S T s * t) = s ⊗ₜ[P₁] t
      calc (1 : S) ⊗ₜ[P₁] (algebraMap S T s * t)
          = ((1 : S) ⊗ₜ[P₁] algebraMap S T s) * ((1 : S) ⊗ₜ[P₁] t) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        _ = (s ⊗ₜ[P₁] (1 : T)) * ((1 : S) ⊗ₜ[P₁] t) := by rw [hinc_comm]
        _ = s ⊗ₜ[P₁] t := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
  have hμ_inj : Function.Injective μ := fun a b hab => by
    rw [← hιμ a, ← hιμ b, hab]
  have hI_bot : I = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have htx0 : algebraMap P₁ T x = 0 := by
      have h1 : ι (algebraMap P₁ T x) = 0 := by
        change (1 : S) ⊗ₜ[P₁] algebraMap P₁ T x = 0
        rw [hcomp_P₁T, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero, TensorProduct.tmul_zero]
      have h2 := congrArg μ (h1.trans (map_zero ι).symm)
      have hμι : ∀ t : T, μ (ι t) = t := fun t => by
        change μ_base (1 ⊗ₜ[P₁] t) = t
        dsimp only [μ_base]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
        change algebraMap S T 1 * t = t
        rw [map_one, one_mul]
      rw [hμι, hμι] at h2
      exact h2
    by_contra hx0
    let K : Ideal P₁ := (Ideal.span ({x} : Set P₁)).annihilator
    have hmem_K : ∀ a : P₁, a ∈ K ↔ x * a = 0 := fun a => by
      simp only [K, Submodule.mem_annihilator]
      constructor
      · intro h
        have hx1 := h x (Ideal.mem_span_singleton_self x)
        simpa [mul_comm] using hx1
      · intro h b hb
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
        rw [smul_eq_mul]
        calc a * (x * c) = (x * a) * c := by ring
          _ = 0 := by rw [h, zero_mul]
    let φ_x : P₁ →ₗ[P₁] P₁ := LinearMap.mulLeft P₁ x
    have hker_φ : LinearMap.ker φ_x = K := by
      ext a
      rw [LinearMap.mem_ker, hmem_K a]
      rfl
    let f_inc : P₁ ⧸ K →ₗ[P₁] P₁ := K.liftQ φ_x (le_of_eq hker_φ.symm)
    have hf_inc_inj : Function.Injective f_inc := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hxa : x * a = 0 := LinearMap.mem_ker.mp hq
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((hmem_K a).mpr hxa)
    let e_map : T ⊗[P₁] (P₁ ⧸ K) →ₗ[P₁] T :=
      (TensorProduct.rid P₁ T).toLinearMap.comp (LinearMap.lTensor T f_inc)
    have he_inj : Function.Injective e_map :=
      (TensorProduct.rid P₁ T).injective.comp
        (Module.Flat.lTensor_preserves_injective_linearMap f_inc hf_inc_inj)
    have h0_e : ∀ z : T ⊗[P₁] (P₁ ⧸ K), e_map z = 0 := fun z => by
      refine TensorProduct.inductionOn (motive := fun z => e_map z = 0) z (fun t q => ?_)
        (fun a b iha ihb => by rw [map_add, iha, ihb, add_zero])
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      change TensorProduct.rid P₁ T (t ⊗ₜ[P₁] (x * a)) = 0
      rw [TensorProduct.rid_tmul, Algebra.smul_def, map_mul, htx0, zero_mul, zero_mul]
    have htriv_Q : Subsingleton (T ⊗[P₁] (P₁ ⧸ K)) :=
      subsingleton_of_forall_eq 0 fun z => he_inj ((h0_e z).trans (map_zero _).symm)
    have htriv_PQ : Subsingleton (P₁ ⧸ K) :=
      Module.FaithfullyFlat.lTensor_reflects_triviality P₁ T (P₁ ⧸ K)
    have h1K : (1 : P₁) ∈ K := by
      have h0 : (Ideal.Quotient.mk K 1 : P₁ ⧸ K) = (Ideal.Quotient.mk K 0 : P₁ ⧸ K) :=
        Subsingleton.elim _ _
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (h0.trans (map_zero _))
    have hx0' : x = 0 := by simpa using (hmem_K 1).mp h1K
    exact hx0 hx0'
  have hψ_inj : Function.Injective ψ := (RingHom.injective_iff_ker_eq_bot (f := ψ.toRingHom)).mpr hI_bot
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)

/-- Base-change isomorphism of localizations at primes for a ring isomorphism. -/
private def localizationEquivOfRingEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (p : Ideal S) [p.IsPrime] :
    Localization.AtPrime (p.comap e.toRingHom) ≃+* Localization.AtPrime p :=
  IsLocalization.ringEquivOfRingEquiv
    (M := (p.comap e.toRingHom).primeCompl) (T := p.primeCompl)
    (Localization.AtPrime (p.comap e.toRingHom))
    (Localization.AtPrime p) e
    (by
      ext s
      simp only [Submonoid.mem_map]
      constructor
      · rintro ⟨r, hr, rfl⟩
        change e r ∉ p at hr
        exact hr
      · intro hs
        refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
        change e (e.symm s) ∉ p
        rwa [e.apply_symm_apply s])

private lemma localizationEquivOfRingEquiv_algebraMap {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (p : Ideal S) [p.IsPrime] (r : R) :
    localizationEquivOfRingEquiv e p (algebraMap R (Localization.AtPrime (p.comap e.toRingHom)) r) =
      algebraMap S (Localization.AtPrime p) (e r) := by
  let H : Submonoid.map e.toMonoidHom (p.comap e.toRingHom).primeCompl = p.primeCompl := by
    ext s
    simp only [Submonoid.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hs; exact ⟨e.symm s, by change e (e.symm s) ∉ p; rwa [e.apply_symm_apply s], e.apply_symm_apply s⟩
  have hle : (p.comap e.toRingHom).primeCompl ≤ Submonoid.comap e.toRingHom p.primeCompl :=
    fun _ hx => hx
  have hmap : (localizationEquivOfRingEquiv e p :
      Localization.AtPrime (p.comap e.toRingHom) →+* Localization.AtPrime p) =
      IsLocalization.map (T := p.primeCompl) (Localization.AtPrime p) e.toRingHom hle :=
    IsLocalization.ringEquivOfRingEquiv_eq_map H
  change (localizationEquivOfRingEquiv e p :
    Localization.AtPrime (p.comap e.toRingHom) →+* Localization.AtPrime p)
    (algebraMap R (Localization.AtPrime (p.comap e.toRingHom)) r) = _
  rw [hmap]
  exact IsLocalization.map_eq (M := (p.comap e.toRingHom).primeCompl) (T := p.primeCompl)
    (S := Localization.AtPrime (p.comap e.toRingHom)) (Q := Localization.AtPrime p) hle r

private def localizationCongr {R : Type} [CommRing R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (h : p = q) : Localization.AtPrime p ≃+* Localization.AtPrime q :=
  h ▸ RingEquiv.refl _

private lemma localizationCongr_algebraMap {R : Type} [CommRing R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (h : p = q) (x : R) :
    localizationCongr h (algebraMap R (Localization.AtPrime p) x) =
      algebraMap R (Localization.AtPrime q) x := by
  subst h
  rfl

end LocalAlgebra

section SchemeStalks

variable {X Y Z : Scheme.{0}}

private def stalkCongr {X : Scheme.{0}} {x y : X} (h : x = y) : X.Os x ≃+* X.Os y :=
  h ▸ RingEquiv.refl (X.Os x)

private lemma stalkCongr_symm_apply {X : Scheme.{0}} {x y : X} (h : x = y) (a : X.Os y) :
    stalkCongr h (stalkCongr h |>.symm a) = a := by
  subst h; rfl

private lemma stalkCongr_apply {X : Scheme.{0}} {x y : X} (h : x = y) (a : X.Os x) :
    stalkCongr h a = h ▸ a := by
  subst h; rfl

private lemma stalkCongr_comp {X : Scheme.{0}} {x y z : X} (h₁ : x = y) (h₂ : y = z) (a : X.Os x) :
    stalkCongr h₂ (stalkCongr h₁ a) = stalkCongr (h₁.trans h₂) a := by
  subst h₁; subst h₂; rfl

private lemma mapOs_stalkCongr {X Y : Scheme.{0}} (f : X ⟶ Y) {x₁ x₂ : X} (h : x₁ = x₂) (b : Y.Os (f x₁)) :
    stalkCongr h (f.mapOs x₁ b) = f.mapOs x₂ (stalkCongr (congrArg f h) b) := by
  subst h; rfl

private lemma stalkCongr_symm_eq {X : Scheme.{0}} {x y : X} (h : x = y) (a : X.Os y) :
    (stalkCongr h).symm a = stalkCongr h.symm a := by
  subst h; rfl

private lemma stalkSpecializes_stalkCongr {X : Scheme.{0}} {x₁ x₂ y : X} (h : x₁ = x₂)
    (hs : x₁ ⤳ y) (a : X.Os y) :
    stalkCongr h (X.presheaf.stalkSpecializes hs a) =
      X.presheaf.stalkSpecializes (h ▸ hs) a := by
  subst h; rfl

private lemma mapOs_eq_of_hom_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (x : X)
    (y : Y) (hf : f x = y) (hg : g x = y) :
    (f.mapOs x).comp (stalkCongr hf.symm).toRingHom =
    (g.mapOs x).comp (stalkCongr hg.symm).toRingHom := by
  subst h; cases hf; cases hg; rfl

/-- Specialization maps between stalks of an integral scheme are injective. -/
private lemma stalkSpecializes_injective {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {x x' : X} (h : x ⤳ x') :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  let _ : Field (X.Os (genericPoint X)) := X.fieldGeneric
  have hξx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hξx' : genericPoint X ⤳ x' := (genericPoint_spec X).specializes trivial
  have hcomp : (X.presheaf.stalkSpecializes hξx).hom.comp (X.presheaf.stalkSpecializes h).hom =
      (X.presheaf.stalkSpecializes hξx').hom := by
    ext a
    exact congrArg (fun φ : X.presheaf.stalk x' ⟶ X.presheaf.stalk (genericPoint X) => φ.hom a)
      (X.presheaf.stalkSpecializes_comp hξx h)
  have hinj_x' : Function.Injective (X.presheaf.stalkSpecializes hξx').hom := by
    rw [injective_iff_map_eq_zero]
    intro a0 ha
    let a : X.Os x' := a0
    let φ' : X.Os x' →+* X.Os (genericPoint X) := (X.presheaf.stalkSpecializes hξx').hom
    obtain ⟨U, hU, hx'U, -⟩ := exists_isAffineOpen_mem_and_subset (x := x') (U := ⊤) trivial
    let P' := (hU.primeIdealOf ⟨x', hx'U⟩).asIdeal
    let _ : Algebra Γ(X, U) (X.Os x') := X.presheaf.algebra_section_stalk ⟨x', hx'U⟩
    have _ : IsLocalization.AtPrime (X.Os x') P' := hU.isLocalization_stalk ⟨x', hx'U⟩
    obtain ⟨⟨b, ⟨s, hs⟩⟩, hab⟩ := IsLocalization.mk'_surjective P'.primeCompl a
    dsimp only at hab
    have hξU : genericPoint X ∈ U := hξx'.mem_open U.2 hx'U
    let Pξ := (hU.primeIdealOf ⟨genericPoint X, hξU⟩).asIdeal
    let _ : Algebra Γ(X, U) (X.Os (genericPoint X)) := X.presheaf.algebra_section_stalk ⟨genericPoint X, hξU⟩
    have _ : IsLocalization.AtPrime (X.Os (genericPoint X)) Pξ := hU.isLocalization_stalk ⟨genericPoint X, hξU⟩
    have hcomp_g : φ'.comp (X.germOs U x' hx'U) = X.germOs U (genericPoint X) hξU := by
      ext c
      have h1 := TopCat.Presheaf.germ_stalkSpecializes X.presheaf hx'U hξx'
      exact congrArg (fun φ : X.presheaf.obj (Opposite.op U) ⟶ X.presheaf.stalk (genericPoint X) => φ.hom c) h1
    let mk' : X.Os (genericPoint X) := φ' (IsLocalization.mk' (X.Os x') b ⟨s, hs⟩)
    have ha0 : mk' = 0 := by dsimp only [mk']; rw [hab]; exact ha
    let s' : X.Os (genericPoint X) := algebraMap Γ(X, U) (X.Os (genericPoint X)) s
    let b' : X.Os (genericPoint X) := algebraMap Γ(X, U) (X.Os (genericPoint X)) b
    have hmk_eq : mk' * s' = b' := by
      have h1 : s' = φ' (algebraMap Γ(X, U) (X.Os x') s) := (RingHom.congr_fun hcomp_g s).symm
      have h2 : b' = φ' (algebraMap Γ(X, U) (X.Os x') b) := (RingHom.congr_fun hcomp_g b).symm
      rw [h1, h2, ← map_mul, IsLocalization.mk'_spec]
    rw [ha0, zero_mul] at hmk_eq
    have : Nonempty U := ⟨⟨x', hx'U⟩⟩
    have hdomU : IsDomain Γ(X, U) := inferInstance
    obtain ⟨⟨t, ht⟩, htb⟩ := (IsLocalization.map_eq_zero_iff Pξ.primeCompl (X.Os (genericPoint X)) b).mp hmk_eq.symm
    have ht_ne : t ≠ 0 := fun ht0 => ht (by change t = 0 at ht0; rw [ht0]; exact Ideal.zero_mem _)
    have hb0 : b = 0 := (mul_eq_zero.mp htb).resolve_left ht_ne
    change a0 = 0
    change a = 0
    rw [← hab, hb0, IsLocalization.mk'_zero]
  exact Function.Injective.of_comp (f := (X.presheaf.stalkSpecializes hξx).hom) (by
    have hfun : (⇑(X.presheaf.stalkSpecializes hξx).hom ∘ ⇑(X.presheaf.stalkSpecializes h).hom) =
        ⇑(X.presheaf.stalkSpecializes hξx').hom := congrArg DFunLike.coe hcomp
    rw [hfun]
    exact hinj_x')

/-- For a finite dominant morphism between integral schemes, the residue field extension
has transcendence degree zero. -/
private lemma trdegENat_mapRes_of_isFinite
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (x : X) :
    (f.mapRes x).trdegENat = 0 := by
  classical
  obtain ⟨U, hU, hfx, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  let W : X.Opens := f ⁻¹ᵁ U
  have hW : IsAffineOpen W := hU.preimage f
  have hxW : x ∈ W := hfx
  have hintW : (f.app U).hom.IsIntegral := f.isIntegral_app U hU
  let _ : Algebra Γ(Y, U) Γ(X, W) := (f.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(Y, U) Γ(X, W) := Algebra.isIntegral_def.mpr hintW
  let P := (hU.primeIdealOf ⟨f x, hfx⟩).asIdeal
  let Q := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  let _ : Algebra Γ(Y, U) (Y.Os (f x)) := Y.presheaf.algebra_section_stalk ⟨f x, hfx⟩
  let _ : Algebra Γ(X, W) (X.Os x) := X.presheaf.algebra_section_stalk ⟨x, hxW⟩
  have : IsLocalization.AtPrime (Y.Os (f x)) P := hU.isLocalization_stalk ⟨f x, hfx⟩
  have : IsLocalization.AtPrime (X.Os x) Q := hW.isLocalization_stalk ⟨x, hxW⟩
  have hPQ : P = Q.comap (f.app U).hom := by
    ext r
    rw [Ideal.mem_comap]
    have h1 : r ∈ P ↔ algebraMap Γ(Y, U) (Y.Os (f x)) r ∈ maximalIdeal (Y.Os (f x)) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Y.Os (f x)) P r).symm
    have h2 : (f.app U).hom r ∈ Q ↔ algebraMap Γ(X, W) (X.Os x) ((f.app U).hom r) ∈ maximalIdeal (X.Os x) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.Os x) Q ((f.app U).hom r)).symm
    have h3 : f.mapOs x (algebraMap Γ(Y, U) (Y.Os (f x)) r) =
        algebraMap Γ(X, W) (X.Os x) ((f.app U).hom r) := f.mapOs_germOs U x hfx r
    have hloc : maximalIdeal (Y.Os (f x)) ≤ (maximalIdeal (X.Os x)).comap (f.mapOs x) :=
      Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (f.mapOs x))
    rw [h1, h2]
    constructor
    · intro hr; rw [← h3]; exact hloc hr
    · intro hq
      by_contra hr
      have hu : IsUnit (algebraMap Γ(Y, U) (Y.Os (f x)) r) := by
        by_contra hnu
        have hmem : algebraMap Γ(Y, U) (Y.Os (f x)) r ∈ maximalIdeal (Y.Os (f x)) :=
          (IsLocalRing.mem_maximalIdeal (algebraMap Γ(Y, U) (Y.Os (f x)) r)).mpr hnu
        exact hr hmem
      have hu' : IsUnit (f.mapOs x (algebraMap Γ(Y, U) (Y.Os (f x)) r)) := hu.map (f.mapOs x)
      rw [h3] at hu'
      exact ((IsLocalRing.mem_maximalIdeal _).mp hq) hu'
  have hspec_gen : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hinjW : Function.Injective (algebraMap Γ(Y, U) Γ(X, W)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have : Nonempty U := ⟨⟨f x, hfx⟩⟩
    have hdomU : IsDomain Γ(Y, U) := inferInstance
    have hfix : f (genericPoint X) = genericPoint Y := by
      have hdense : DenseRange f := AlgebraicGeometry.IsDominant.denseRange
      have hsub : Set.range f ⊆ closure {f (genericPoint X)} := by
        rintro _ ⟨y, rfl⟩
        exact (((genericPoint_spec X).specializes trivial).map f.continuous).mem_closed
          isClosed_closure (subset_closure (Set.mem_singleton _))
      have huniv : closure {f (genericPoint X)} = univ := by
        rw [eq_univ_iff_forall]
        intro y
        exact closure_minimal hsub isClosed_closure (hdense y)
      exact (show IsGenericPoint (f (genericPoint X)) (univ : Set Y) from huniv).eq
        (genericPoint_spec Y)
    have h0X : f.mapOs x (algebraMap Γ(Y, U) (Y.Os (f x)) r) = 0 := by
      rw [show f.mapOs x (algebraMap Γ(Y, U) (Y.Os (f x)) r) =
        algebraMap Γ(X, W) (X.Os x) ((f.app U).hom r) from f.mapOs_germOs U x hfx r]
      change X.germOs W x hxW ((f.app U).hom r) = 0
      have hr' : (f.app U).hom r = 0 := hr
      rw [hr', map_zero]
    have hcomp : (X.presheaf.stalkSpecializes hspec_gen).hom.comp (f.mapOs x) =
        (f.mapOs (genericPoint X)).comp
          (Y.presheaf.stalkSpecializes (hspec_gen.map f.continuous)).hom := by
      ext a; exact (Scheme.Hom.stalkSpecializes_stalkMap_apply f (genericPoint X) x hspec_gen a).symm
    have h1 : (X.presheaf.stalkSpecializes hspec_gen).hom (f.mapOs x (algebraMap Γ(Y, U) (Y.Os (f x)) r)) = 0 := by
      rw [h0X]
      exact map_zero (X.presheaf.stalkSpecializes hspec_gen).hom
    have h1' : (f.mapOs (genericPoint X))
        ((Y.presheaf.stalkSpecializes (hspec_gen.map f.continuous)).hom
          (algebraMap Γ(Y, U) (Y.Os (f x)) r)) = 0 := by
      have heq := RingHom.congr_fun hcomp (algebraMap Γ(Y, U) (Y.Os (f x)) r)
      change (X.presheaf.stalkSpecializes hspec_gen).hom (f.mapOs x (algebraMap Γ(Y, U) (Y.Os (f x)) r)) =
        (f.mapOs (genericPoint X)) ((Y.presheaf.stalkSpecializes (hspec_gen.map f.continuous)).hom
          (algebraMap Γ(Y, U) (Y.Os (f x)) r)) at heq
      rw [← heq]
      exact h1
    have h2_aux : ∀ (z : Y) (_ : z = genericPoint Y)
        (g : Y.Os z →+* X.Os (genericPoint X)) (v : Y.Os z), g v = 0 → v = 0 := by
      rintro _ rfl g v hv
      let _ : Field (X.Os (genericPoint X)) := X.fieldGeneric
      let _ : Field (Y.Os (genericPoint Y)) := Y.fieldGeneric
      exact RingHom.injective g (hv.trans (map_zero g).symm)
    have h2 : (Y.presheaf.stalkSpecializes (hspec_gen.map f.continuous)).hom
        (algebraMap Γ(Y, U) (Y.Os (f x)) r) = 0 :=
      h2_aux (f (genericPoint X)) hfix (f.mapOs (genericPoint X)) _ h1'
    have hsp_fx : f (genericPoint X) ⤳ f x := hspec_gen.map f.continuous
    have h3 : algebraMap Γ(Y, U) (Y.Os (f x)) r = 0 := by
      have h3_aux : ∀ (z : Y) (_ : z = genericPoint Y) (hsp : z ⤳ f x),
          (Y.presheaf.stalkSpecializes hsp).hom (algebraMap Γ(Y, U) (Y.Os (f x)) r) = 0 →
          algebraMap Γ(Y, U) (Y.Os (f x)) r = 0 := by
        rintro _ rfl hsp h0
        exact stalkSpecializes_injective hsp (h0.trans (map_zero _).symm)
      exact h3_aux (f (genericPoint X)) hfix hsp_fx h2
    obtain ⟨⟨t, ht⟩, htr⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Y.Os (f x)) r).mp h3
    have ht_ne : (t : Γ(Y, U)) ≠ 0 := fun ht0 => ht (by change t = 0 at ht0; rw [ht0]; exact Ideal.zero_mem _)
    exact (mul_eq_zero.mp htr).resolve_left ht_ne
  let KP := Γ(Y, U) ⧸ P
  let J : Ideal Γ(X, W) := P.map (f.app U).hom
  let D := Γ(X, W) ⧸ J
  let qKP : KP →+* D := Ideal.quotientMap J (algebraMap Γ(Y, U) Γ(X, W)) Ideal.le_comap_map
  let _ : Algebra KP D := qKP.toAlgebra
  have : IsScalarTower Γ(Y, U) KP D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(Y, U) Γ(X, W) D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hintD : Algebra.IsIntegral KP D := by
    rw [Algebra.isIntegral_def]
    intro d
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := Γ(Y, U)) w
    refine ⟨p.map (Ideal.Quotient.mk P), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap KP D).comp (Ideal.Quotient.mk P) =
        (Ideal.Quotient.mk J).comp (algebraMap Γ(Y, U) Γ(X, W)) := by
      ext r; rfl
    rw [hcomp, ← Polynomial.hom_eval₂]
    change Ideal.Quotient.mk J (Polynomial.eval₂ (algebraMap Γ(Y, U) Γ(X, W)) w p) = 0
    rw [hpe, map_zero]
  let φD : D →+* ResidueField (X.Os x) :=
    Ideal.Quotient.lift J ((IsLocalRing.residue (X.Os x)).comp (algebraMap Γ(X, W) (X.Os x))) (by
      intro w hw
      change IsLocalRing.residue (X.Os x) (algebraMap Γ(X, W) (X.Os x) w) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      have hJQ : J ≤ Q := Ideal.map_le_iff_le_comap.mpr hPQ.le
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.Os x) Q w).mpr (hJQ hw))
  let Kφ : Ideal D := RingHom.ker φD
  let D' := D ⧸ Kφ
  let φD' : D' →+* ResidueField (X.Os x) := Ideal.Quotient.lift Kφ φD (fun _ ha => ha)
  have hinj_D' : Function.Injective φD' := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have : IsDomain D' := hinj_D'.isDomain φD'
  have hint_D' : Algebra.IsIntegral KP D' := by
    rw [Algebra.isIntegral_def]
    intro z
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := KP) d
    refine ⟨p, hpm, ?_⟩
    change Polynomial.eval₂ ((Ideal.Quotient.mk Kφ).comp (algebraMap KP D)) (Ideal.Quotient.mk Kφ d) p = 0
    rw [← Polynomial.hom_eval₂]
    change Ideal.Quotient.mk Kφ (Polynomial.eval₂ (algebraMap KP D) d p) = 0
    rw [hpe, map_zero]
  have hinj_KP_D' : Function.Injective (algebraMap KP D') := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hmem_D : algebraMap KP D (Ideal.Quotient.mk P r) ∈ Kφ := Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hres0 : IsLocalRing.residue (X.Os x) (algebraMap Γ(X, W) (X.Os x) ((f.app U).hom r)) = 0 := hmem_D
    have hmem_Q : (f.app U).hom r ∈ Q :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.Os x) Q ((f.app U).hom r)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hres0)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hPQ.symm ▸ hmem_Q)
  let _ : Algebra D' (ResidueField (X.Os x)) := φD'.toAlgebra
  have halg_D'_kX : Algebra.IsAlgebraic D' (ResidueField (X.Os x)) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨⟨b, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl a
    let p : Polynomial D' := Polynomial.C (R := D') (Ideal.Quotient.mk Kφ (Ideal.Quotient.mk J b)) -
      Polynomial.C (R := D') (Ideal.Quotient.mk Kφ (Ideal.Quotient.mk J s)) * Polynomial.X
    have hp_ne : p ≠ 0 := by
      intro h0
      have hc1 : p.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C_succ, ↓reduceIte, zero_sub, neg_eq_zero, mul_one] at hc1
      have hs0 : IsLocalRing.residue (X.Os x) (algebraMap Γ(X, W) (X.Os x) s) = 0 :=
        (congrArg φD' hc1).trans (map_zero φD')
      exact hs ((IsLocalization.AtPrime.to_map_mem_maximal_iff (X.Os x) Q s).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hs0))
    refine ⟨p, hp_ne, ?_⟩
    rw [Polynomial.aeval_def]
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    change algebraMap D' (ResidueField (X.Os x)) (Ideal.Quotient.mk Kφ (Ideal.Quotient.mk J b)) -
      algebraMap D' (ResidueField (X.Os x)) (Ideal.Quotient.mk Kφ (Ideal.Quotient.mk J s)) *
        IsLocalRing.residue (X.Os x) (IsLocalization.mk' (X.Os x) b ⟨s, hs⟩) = 0
    have hspec := IsLocalization.mk'_spec (X.Os x) b ⟨s, hs⟩
    have h1 : algebraMap D' (ResidueField (X.Os x)) (Ideal.Quotient.mk Kφ (Ideal.Quotient.mk J b)) =
        algebraMap D' (ResidueField (X.Os x)) (Ideal.Quotient.mk Kφ (Ideal.Quotient.mk J s)) *
          IsLocalRing.residue (X.Os x) (IsLocalization.mk' (X.Os x) b ⟨s, hs⟩) := by
      change IsLocalRing.residue (X.Os x) (algebraMap Γ(X, W) (X.Os x) b) =
        IsLocalRing.residue (X.Os x) (algebraMap Γ(X, W) (X.Os x) s) *
          IsLocalRing.residue (X.Os x) (IsLocalization.mk' (X.Os x) b ⟨s, hs⟩)
      rw [← map_mul, ← hspec, mul_comm]
    rw [h1, sub_self]
  let _ : Algebra KP (ResidueField (X.Os x)) := (φD'.comp (algebraMap KP D')).toAlgebra
  have : IsScalarTower KP D' (ResidueField (X.Os x)) := by
    refine ⟨fun x y z => ?_⟩
    have h1 : x • y = Ideal.Quotient.mk Kφ (algebraMap KP D x) * y := rfl
    rw [h1]
    change (φD' (Ideal.Quotient.mk Kφ (algebraMap KP D x) * y)) * z =
      x • (y • z)
    rw [Algebra.smul_def x (y • z), Algebra.smul_def y z]
    change (φD' (Ideal.Quotient.mk Kφ (algebraMap KP D x) * y)) * z =
      φD' (Ideal.Quotient.mk Kφ (algebraMap KP D x)) * (φD' y * z)
    rw [map_mul, mul_assoc]
  have halg_KP_kX : Algebra.IsAlgebraic KP (ResidueField (X.Os x)) :=
    Algebra.IsAlgebraic.trans KP D' (ResidueField (X.Os x))
  let ψP : KP →+* ResidueField (Y.Os (f x)) :=
    Ideal.Quotient.lift P ((IsLocalRing.residue (Y.Os (f x))).comp (algebraMap Γ(Y, U) (Y.Os (f x)))) (by
      intro r hr
      change IsLocalRing.residue (Y.Os (f x)) (algebraMap Γ(Y, U) (Y.Os (f x)) r) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Y.Os (f x)) P r).mpr hr)
  have hinj_KP_kY : Function.Injective ψP := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hr_m : algebraMap Γ(Y, U) (Y.Os (f x)) r ∈ maximalIdeal (Y.Os (f x)) :=
      (IsLocalRing.residue_eq_zero_iff _).mp hz
    have hrP : r ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Y.Os (f x)) P r).mp hr_m
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hrP
  have hcomp_res : (ResidueField.map (f.mapOs x)).comp ψP = φD'.comp (algebraMap KP D') := by
    apply RingHom.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ResidueField.map (f.mapOs x) (IsLocalRing.residue (Y.Os (f x)) (algebraMap Γ(Y, U) (Y.Os (f x)) r)) =
      IsLocalRing.residue (X.Os x) (algebraMap Γ(X, W) (X.Os x) ((f.app U).hom r))
    rw [IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue (X.Os x)) (f.mapOs_germOs U x hfx r)
  let _ : Algebra (ResidueField (Y.Os (f x))) (ResidueField (X.Os x)) :=
    (ResidueField.map (f.mapOs x)).toAlgebra
  let _ : Algebra KP (ResidueField (Y.Os (f x))) := ψP.toAlgebra
  have halg_res : Algebra.IsAlgebraic (ResidueField (Y.Os (f x))) (ResidueField (X.Os x)) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨p, hp0, hpz⟩ := halg_KP_kX.isAlgebraic z
    refine ⟨p.map (algebraMap KP (ResidueField (Y.Os (f x)))), ?_, ?_⟩
    · intro h0
      apply hp0
      exact Polynomial.map_injective ψP hinj_KP_kY (h0.trans (Polynomial.map_zero _).symm)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp_eq : (algebraMap (ResidueField (Y.Os (f x))) (ResidueField (X.Os x))).comp
          (algebraMap KP (ResidueField (Y.Os (f x)))) = algebraMap KP (ResidueField (X.Os x)) := by
        apply RingHom.ext
        intro q
        exact RingHom.congr_fun hcomp_res q
      rw [hcomp_eq]
      exact hpz
  have : Algebra.IsAlgebraic (ResidueField (Y.Os (f x))) (ResidueField (X.Os x)) := halg_res
  change (Algebra.trdeg (ResidueField (Y.Os (f x))) (ResidueField (X.Os x))).toENat = 0
  rw [trdeg_eq_zero, map_zero]

/-- A finite dominant morphism between varieties over `K` preserves local Krull dimension
and has algebraic residue field extensions. -/
private lemma ringKrullDim_stalk_eq_of_isFinite
    {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (q : Y ⟶ Sp K) [LocallyOfFiniteType π] [LocallyOfFiniteType q]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (hfg : f ≫ q = π) (x : X) :
    ringKrullDim (X.Os x) = ringKrullDim (Y.Os (f x)) ∧
      (f.mapRes x).trdegENat = 0 := by
  refine ⟨?_, trdegENat_mapRes_of_isFinite f x⟩
  have hcl : IsClosedMap f := f.isClosedMap
  have hsurj : Function.Surjective f := by
    have hdom : DenseRange f := AlgebraicGeometry.IsDominant.denseRange
    have hcl_range : IsClosed (Set.range f) := by rw [← Set.image_univ]; exact hcl _ isClosed_univ
    intro y
    have hy : y ∈ closure (Set.range f) := by rw [hdom.closure_eq]; trivial
    rwa [hcl_range.closure_eq] at hy
  have hht_eq : ∀ z : X, Order.height z = Order.height (f z) := fun z => by
    rw [q.height_eq_resTrdeg (f z), π.height_eq_resTrdeg z, ← hfg,
      Scheme.Hom.resTrdeg_comp, trdegENat_mapRes_of_isFinite f z, add_zero]
  have hdim_le : topologicalKrullDim X ≤ topologicalKrullDim Y :=
    Scheme.Hom.dim_le_of_locallyQuasiFinite f
  have hdim_ge : topologicalKrullDim Y ≤ topologicalKrullDim X := by
    rw [Scheme.topologicalKrullDim_eq, Scheme.topologicalKrullDim_eq,
      Order.krullDim_eq_iSup_height, Order.krullDim_eq_iSup_height]
    refine iSup_le fun y => ?_
    obtain ⟨z, rfl⟩ := hsurj y
    rw [← hht_eq z]
    exact le_iSup (fun z : X => (Order.height z : WithBot ℕ∞)) z
  have hdim_eq : topologicalKrullDim X = topologicalKrullDim Y := le_antisymm hdim_le hdim_ge
  have hht_add_X : ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X :=
    π.height_add_coheight x
  have hht_add_Y : ((Order.height (f x) + Order.coheight (f x) : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim Y :=
    q.height_add_coheight (f x)
  have hsum_eq : Order.height x + Order.coheight x = Order.height (f x) + Order.coheight (f x) :=
    WithBot.coe_injective (hht_add_X.trans (hdim_eq.trans hht_add_Y.symm))
  rw [hht_eq x] at hsum_eq
  have hlt_top : Order.height (f x) ≠ (⊤ : ℕ∞) := (q.height_lt_top (f x)).ne
  have hcoh_eq : Order.coheight x = Order.coheight (f x) :=
    WithTop.add_left_cancel hlt_top hsum_eq
  change ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x))
  rw [ringKrullDim_stalk_eq_coheight x, ringKrullDim_stalk_eq_coheight (f x), hcoh_eq]

/-- A stalk map from `Sp K` into an integral scheme is injective. -/
lemma stalkMap_injective_of_spec_field
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Sp K) (x : X) : Function.Injective (π.mapOs x) := by
  have hspec : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hcomp : (X.presheaf.stalkSpecializes hspec).hom.comp (π.mapOs x) =
      (π.mapOs (genericPoint X)).comp
        ((Sp K).presheaf.stalkSpecializes (hspec.map π.continuous)).hom := by
    ext c
    exact (Scheme.Hom.stalkSpecializes_stalkMap_apply π (genericPoint X) x hspec c).symm
  have h1 : Function.Injective
      ((Sp K).presheaf.stalkSpecializes (hspec.map π.continuous)).hom :=
    stalkSpecializes_injective (hspec.map π.continuous)
  have h2 : Function.Injective (π.mapOs (genericPoint X)) := by
    let _ : Field (X.Os (genericPoint X)) := X.fieldGeneric
    let gK : K →+* (Sp K).Os (π (genericPoint X)) :=
      ((Sp K).presheaf.germ ⊤ (π (genericPoint X)) trivial).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    have hgerm_top_inj : Function.Injective (X.presheaf.germ ⊤ (genericPoint X) trivial).hom := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      let cov : X → X.Opens := fun z =>
        (exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial).choose
      have hcov_aff : ∀ z : X, IsAffineOpen (cov z) := fun z =>
        (exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial).choose_spec.1
      have hcov_mem : ∀ z : X, z ∈ cov z := fun z =>
        (exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial).choose_spec.2.1
      have hcov_sup : iSup cov = ⊤ := eq_top_iff.mpr fun z _ => Opens.mem_iSup.mpr ⟨z, hcov_mem z⟩
      have hcov_le : ∀ z : X, cov z ≤ ⊤ := fun _ => le_top
      have ha_top : a = (0 : Γ(X, ⊤)) := by
        have hterm : ∀ (V : X.Opens) (hV : V = iSup cov) (s : Γ(X, V)),
            (X.presheaf.map (eqToIso hV.symm).op.hom).hom s = 0 →
            s = (0 : Γ(X, V)) := by
          rintro _ rfl s hs
          have h1 := congrArg (X.presheaf.map (eqToIso rfl).op.hom) hs
          simpa using h1
        refine hterm ⊤ hcov_sup.symm a ?_
        refine TopCat.Sheaf.eq_of_locally_eq (F := X.sheaf) cov
          ((X.presheaf.map (eqToIso hcov_sup).op.hom).hom a) 0 fun z => ?_
        have hU := hcov_aff z
        have hxU := hcov_mem z
        have hξU : genericPoint X ∈ cov z :=
          ((genericPoint_spec X).specializes trivial).mem_open (cov z).2 hxU
        let _ : Algebra Γ(X, cov z) (X.Os (genericPoint X)) :=
          X.presheaf.algebra_section_stalk ⟨genericPoint X, hξU⟩
        let P := (hU.primeIdealOf ⟨genericPoint X, hξU⟩).asIdeal
        have _ : IsLocalization.AtPrime (X.Os (genericPoint X)) P :=
          hU.isLocalization_stalk ⟨genericPoint X, hξU⟩
        have : Nonempty (cov z) := ⟨⟨genericPoint X, hξU⟩⟩
        have hdomU : IsDomain Γ(X, cov z) := inferInstance
        have hres_eq : (X.presheaf.map (Opens.leSupr cov z).op).hom
            ((X.presheaf.map (eqToIso hcov_sup).op.hom).hom a) =
            (X.presheaf.map (homOfLE (hcov_le z)).op).hom a := by
          change (X.presheaf.map _).hom ((X.presheaf.map _).hom a) = _
          rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
          rfl
        change (X.presheaf.map (Opens.leSupr cov z).op).hom
            ((X.presheaf.map (eqToIso hcov_sup).op.hom).hom a) =
          (X.presheaf.map (Opens.leSupr cov z).op).hom 0
        rw [hres_eq, map_zero]
        have haU : algebraMap Γ(X, cov z) (X.Os (genericPoint X))
            ((X.presheaf.map (homOfLE (hcov_le z)).op).hom a) = 0 := by
          change X.presheaf.germ (cov z) (genericPoint X) hξU
            ((X.presheaf.map (homOfLE (hcov_le z)).op) a) = 0
          rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]
          exact ha
        obtain ⟨⟨t, ht⟩, hta⟩ :=
          (IsLocalization.map_eq_zero_iff P.primeCompl (X.Os (genericPoint X))
            ((X.presheaf.map (homOfLE (hcov_le z)).op).hom a)).mp haU
        have ht_ne : t ≠ 0 := fun h0 => ht (by rw [h0]; exact Ideal.zero_mem _)
        exact (mul_eq_zero.mp hta).resolve_left ht_ne
      simp [ha_top]
    have hcompK : (π.mapOs (genericPoint X)).comp gK =
        ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp (π.app ⊤).hom).comp
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom := by
      ext c
      exact Scheme.Hom.mapOs_germOs π ⊤ (genericPoint X) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)
    have hinjK : Function.Injective ((π.mapOs (genericPoint X)).comp gK) := by
      rw [hcompK]
      have hπ_top_inj : Function.Injective
          ((π.app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) := by
        have : Nontrivial Γ(X, π ⁻¹ᵁ ⊤) :=
          ⟨⟨1, 0, fun h => by
            have h1 := congrArg (X.presheaf.germ (π ⁻¹ᵁ ⊤) (genericPoint X) trivial).hom h
            rw [map_one, map_zero] at h1
            exact one_ne_zero h1⟩⟩
        exact RingHom.injective _
      exact hgerm_top_inj.comp hπ_top_inj
    have hgK_inj : Function.Injective gK := by
      intro a b hab
      apply hinjK
      rw [RingHom.comp_apply, RingHom.comp_apply, hab]
    have hgK_surj : Function.Surjective gK := by
      have hK_prime : ∀ q : Sp K, q.asIdeal = ⊥ := fun q =>
        (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
      have hK_sub : Subsingleton (Sp K) := ⟨fun p q => PrimeSpectrum.ext ((hK_prime p).trans (hK_prime q).symm)⟩
      intro z
      obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset
        (x := π (genericPoint X)) (U := ⊤) trivial
      have hU_top : U = ⊤ := eq_top_iff.mpr fun q _ => hK_sub.elim q (π (genericPoint X)) ▸ hy
      let _ : Algebra Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) :=
        (Sp K).presheaf.algebra_section_stalk ⟨π (genericPoint X), hy⟩
      have _ : IsLocalization.AtPrime ((Sp K).Os (π (genericPoint X)))
          (hU.primeIdealOf ⟨π (genericPoint X), hy⟩).asIdeal :=
        hU.isLocalization_stalk ⟨π (genericPoint X), hy⟩
      obtain ⟨⟨b, ⟨s, hs⟩⟩, hbz⟩ := IsLocalization.mk'_surjective
        (S := (Sp K).Os (π (genericPoint X)))
        (hU.primeIdealOf ⟨π (genericPoint X), hy⟩).asIdeal.primeCompl z
      let eU : Γ(Sp K, U) ≃+* K :=
        (((Sp K).presheaf.mapIso (eqToIso hU_top.symm).op).commRingCatIsoToRingEquiv.trans
          (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv)
      have hs0 : s ≠ 0 := fun h0 => hs (by
        rw [h0]
        exact Ideal.zero_mem _)
      have hs_unit : IsUnit s := isUnit_iff_exists_inv.mpr
        ⟨eU.symm (eU s)⁻¹, eU.injective (by
          rw [map_mul, eU.apply_symm_apply, mul_inv_cancel₀ (fun h0 =>
            hs0 (eU.injective (by rw [h0, map_zero]))), map_one])⟩
      have hmk_eq : IsLocalization.mk' ((Sp K).Os (π (genericPoint X))) b ⟨s, hs⟩ =
          algebraMap Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) (b * ↑hs_unit.unit⁻¹) := by
        rw [IsLocalization.mk'_eq_iff_eq_mul]
        have h1 : algebraMap Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) s *
            algebraMap Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) (↑hs_unit.unit⁻¹) = 1 := by
          rw [← map_mul]
          have hmul : s * (↑hs_unit.unit⁻¹ : Γ(Sp K, U)) = 1 := hs_unit.mul_val_inv
          rw [hmul, map_one]
        change algebraMap Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) b =
          algebraMap Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) (b * ↑hs_unit.unit⁻¹) *
            algebraMap Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) s
        rw [← map_mul, mul_assoc, mul_comm (↑hs_unit.unit⁻¹ : Γ(Sp K, U)) s,
          hs_unit.mul_val_inv, mul_one]
      have hgerm_top : ∀ w : Γ(Sp K, U),
          algebraMap Γ(Sp K, U) ((Sp K).Os (π (genericPoint X))) w =
          gK (eU w) := by
        intro w
        change ((Sp K).presheaf.germ U (π (genericPoint X)) hy).hom w =
          ((Sp K).presheaf.germ ⊤ (π (genericPoint X)) trivial).hom
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (eU w))
        have hst' : ((Sp K).presheaf.germ ⊤ (π (genericPoint X)) trivial).hom
            (((Sp K).presheaf.map (eqToIso hU_top.symm).op.hom).hom w) =
            ((Sp K).presheaf.germ U (π (genericPoint X)) hy).hom w := by
          have h1 := ConcreteCategory.congr_hom
            ((Sp K).presheaf.germ_res (homOfLE hU_top.ge) (π (genericPoint X)) trivial) w
          exact h1
        rw [← hst']
        congr 1
        symm
        change (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
            (((Sp K).presheaf.map (eqToIso hU_top.symm).op.hom).hom w)) = _
        rw [← ConcreteCategory.comp_apply, (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id]
        rfl
      exact ⟨eU (b * ↑hs_unit.unit⁻¹),
        (hgerm_top _).symm.trans (hmk_eq.symm.trans hbz)⟩
    intro a b hab
    obtain ⟨ca, rfl⟩ := hgK_surj a
    obtain ⟨cb, rfl⟩ := hgK_surj b
    have h1 : ((π.mapOs (genericPoint X)).comp gK) ca =
        ((π.mapOs (genericPoint X)).comp gK) cb := by
      simp only [RingHom.comp_apply, hab]
    exact congrArg gK (hinjK h1)
  exact Function.Injective.of_comp (f := (X.presheaf.stalkSpecializes hspec).hom) (by
    have hfun : (⇑(X.presheaf.stalkSpecializes hspec).hom ∘ ⇑(π.mapOs x)) =
        ⇑((π.mapOs (genericPoint X)).comp
          ((Sp K).presheaf.stalkSpecializes (hspec.map π.continuous)).hom) :=
      congrArg DFunLike.coe hcomp
    rw [hfun]
    exact h2.comp h1)

/-- The stalk map of a dominant morphism between integral schemes is injective. -/
lemma mapOs_injective_of_isDominant [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (x : X) :
    Function.Injective (f.mapOs x) := by
  have hspec : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hcomp : (X.presheaf.stalkSpecializes hspec).hom.comp (f.mapOs x) =
      (f.mapOs (genericPoint X)).comp
        (Y.presheaf.stalkSpecializes (hspec.map f.continuous)).hom := by
    ext a
    exact (Scheme.Hom.stalkSpecializes_stalkMap_apply f (genericPoint X) x hspec a).symm
  have h1 : Function.Injective
      (Y.presheaf.stalkSpecializes (hspec.map f.continuous)).hom :=
    stalkSpecializes_injective (hspec.map f.continuous)
  have h2 : Function.Injective (f.mapOs (genericPoint X)) := by
    have hfix : f (genericPoint X) = genericPoint Y := by
      have hdense : DenseRange f := AlgebraicGeometry.IsDominant.denseRange
      have hsub : Set.range f ⊆ closure {f (genericPoint X)} := by
        rintro _ ⟨y, rfl⟩
        exact (((genericPoint_spec X).specializes trivial).map f.continuous).mem_closed
          isClosed_closure (subset_closure (Set.mem_singleton _))
      have huniv : closure {f (genericPoint X)} = univ := by
        rw [eq_univ_iff_forall]
        intro y
        exact closure_minimal hsub isClosed_closure (hdense y)
      have hgen : IsGenericPoint (f (genericPoint X)) (univ : Set Y) := huniv
      exact hgen.eq (genericPoint_spec Y)
    have aux : ∀ (y : Y) (_ : y = genericPoint Y) (g : Y.Os y →+* X.Os (genericPoint X)),
        Function.Injective g := by
      rintro _ rfl g
      let _ : Field (X.Os (genericPoint X)) := X.fieldGeneric
      let _ : Field (Y.Os (genericPoint Y)) := Y.fieldGeneric
      exact g.injective
    exact aux (f (genericPoint X)) hfix (f.mapOs (genericPoint X))
  exact Function.Injective.of_comp (f := (X.presheaf.stalkSpecializes hspec).hom) (by
    have hfun : (⇑(X.presheaf.stalkSpecializes hspec).hom ∘ ⇑(f.mapOs x)) =
        ⇑((f.mapOs (genericPoint X)).comp
          (Y.presheaf.stalkSpecializes (hspec.map f.continuous)).hom) :=
      congrArg DFunLike.coe hcomp
    rw [hfun]
    exact h2.comp h1)

end SchemeStalks

section EtaleCancel

variable {K : Type} [Field K]
variable {X Y Z : Scheme.{0}}
variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
variable [AlgebraicGeometry.IsIntegral Z]

/-- Helper: the stalk of `Sp K` over a characteristic zero field `K` is a field. -/
private lemma isField_stalk_sp (K : Type) [Field K] (y : Sp K) : IsField ((Sp K).Os y) := by
  have hK_prime : ∀ p : Sp K, p.asIdeal = ⊥ := fun p =>
    (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
  have hK_sub : Subsingleton (Sp K) :=
    ⟨fun p₁ p₂ => PrimeSpectrum.ext ((hK_prime p₁).trans (hK_prime p₂).symm)⟩
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have hU_top : U = ⊤ := eq_top_iff.mpr fun p' _ => hK_sub.elim p' y ▸ hy
  let _ : Algebra Γ(Sp K, U) ((Sp K).Os y) :=
    (Sp K).presheaf.algebra_section_stalk ⟨y, hy⟩
  have _ : IsLocalization.AtPrime ((Sp K).Os y) (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hy⟩
  let eU : Γ(Sp K, U) ≃+* K :=
    (((Sp K).presheaf.mapIso (eqToIso hU_top.symm).op).commRingCatIsoToRingEquiv.trans
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv)
  refine ⟨exists_pair_ne ((Sp K).Os y), mul_comm, fun {a} ha => ?_⟩
  obtain ⟨⟨s, ⟨t, ht⟩⟩, hst⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  dsimp only at hst
  have htu : IsUnit (algebraMap Γ(Sp K, U) ((Sp K).Os y) t) :=
    IsLocalization.map_units ((Sp K).Os y) ⟨t, ht⟩
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hst
    exact ha ((mul_eq_zero.mp hst).resolve_right htu.ne_zero)
  have hsu0 : IsUnit s := isUnit_iff_exists_inv.mpr
    ⟨eU.symm (eU s)⁻¹, eU.injective (by
      rw [map_mul, eU.apply_symm_apply, mul_inv_cancel₀ (fun h0 =>
        hs0 (eU.injective (by rw [h0, map_zero]))), map_one])⟩
  have hsu : IsUnit (algebraMap Γ(Sp K, U) ((Sp K).Os y) s) :=
    hsu0.map (algebraMap Γ(Sp K, U) ((Sp K).Os y))
  refine ⟨(↑htu.unit : (Sp K).Os y) * (↑hsu.unit⁻¹ : (Sp K).Os y), ?_⟩
  have hsu' : (↑hsu.unit : (Sp K).Os y) * (↑hsu.unit⁻¹ : (Sp K).Os y) = 1 := hsu.mul_val_inv
  calc a * ((↑htu.unit : (Sp K).Os y) * (↑hsu.unit⁻¹ : (Sp K).Os y))
      = (a * (↑htu.unit : (Sp K).Os y)) * (↑hsu.unit⁻¹ : (Sp K).Os y) := by ring
    _ = (↑hsu.unit : (Sp K).Os y) * (↑hsu.unit⁻¹ : (Sp K).Os y) := by rw [show a * (↑htu.unit : (Sp K).Os y) = ↑hsu.unit from hst]
    _ = 1 := hsu'

/-- Pointwise étale cancellation: if `f : X ⟶ Y`, `g : Y ⟶ Z` are finite dominant
morphisms of integral schemes locally of finite type over a characteristic zero field
and `Y` is smooth at `f x`, `Z` is smooth at `g (f x)`, then `(f ≫ g).EtaleAt x` implies
`f.EtaleAt x ∧ g.EtaleAt (f x)`. -/
private lemma etale_of_comp_etale_at_smooth [CharZero K]
    {π : X ⟶ Sp K} {q : Y ⟶ Sp K} {r : Z ⟶ Sp K}
    [LocallyOfFiniteType π] [LocallyOfFiniteType q] [LocallyOfFiniteType r]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (_hfg_over : f ≫ g ≫ r = π)
    {x : X} (hfx : f x ∈ q.smoothLocus) (hgfx : g (f x) ∈ r.smoothLocus)
    (hfg : (f ≫ g).EtaleAt x) :
    f.EtaleAt x ∧ g.EtaleAt (f x) := by
  classical
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian r
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation g :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : PerfectField K := perfectField_of_charZero K
  let A := Z.Os (g (f x))
  let B := Y.Os (f x)
  let C := X.Os x
  let α : A →+* B := g.mapOs (f x)
  let β : B →+* C := f.mapOs x
  have hcomp : (f ≫ g).mapOs x = β.comp α := Scheme.Hom.comp_mapOs f g x
  let _ : Algebra A B := α.toAlgebra
  let _ : Algebra B C := β.toAlgebra
  let _ : Algebra A C := (β.comp α).toAlgebra
  have _ : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (g.stalkMap (f x)).hom)
  have _ : IsLocalHom (algebraMap B C) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have _ : IsLocalHom (algebraMap A C) := by
    change IsLocalHom (β.comp α)
    rw [← hcomp]
    exact inferInstanceAs (IsLocalHom ((f ≫ g).stalkMap x).hom)
  have _ : Algebra.EssFiniteType A B := RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap g (f x))
  have _ : Algebra.EssFiniteType B C := RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f x)
  have _ : Algebra.EssFiniteType A C := Algebra.EssFiniteType.comp A B C
  have _ : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (Z.presheaf.stalk (g (f x))))
  have _ : IsNoetherianRing B := inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk (f x)))
  have _ : IsNoetherianRing C := Algebra.EssFiniteType.isNoetherianRing A C
  have _ : IsRegularLocalRing B := by
    rw [Scheme.Hom.mem_smoothLocus] at hfx
    have hft : (q.mapOs (f x)).EssFiniteType := LocallyOfFiniteType.stalkMap q (f x)
    have : IsLocalHom (q.mapOs (f x)) := inferInstanceAs (IsLocalHom (q.stalkMap (f x)).hom)
    have hfieldSp : IsField ((Sp K).Os (q (f x))) := isField_stalk_sp K (q (f x))
    have : IsRegularLocalRing ((Sp K).Os (q (f x))) :=
      (IsLocalRing.regular_iff _).mpr (by
        rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hfieldSp,
          Ideal.height_bot, (IsLocalRing.embeddingDim_eq_zero_iff _).mpr hfieldSp]
        rfl)
    exact RingHom.FormallySmooth.regular (f := q.mapOs (f x)) hfx hft
  have _ : IsRegularLocalRing A := by
    rw [Scheme.Hom.mem_smoothLocus] at hgfx
    have hft : (r.mapOs (g (f x))).EssFiniteType := LocallyOfFiniteType.stalkMap r (g (f x))
    have : IsLocalHom (r.mapOs (g (f x))) := inferInstanceAs (IsLocalHom (r.stalkMap (g (f x))).hom)
    have hfieldSp : IsField ((Sp K).Os (r (g (f x)))) := isField_stalk_sp K (r (g (f x)))
    have : IsRegularLocalRing ((Sp K).Os (r (g (f x)))) :=
      (IsLocalRing.regular_iff _).mpr (by
        rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hfieldSp,
          Ideal.height_bot, (IsLocalRing.embeddingDim_eq_zero_iff _).mpr hfieldSp]
        rfl)
    exact RingHom.FormallySmooth.regular (f := r.mapOs (g (f x))) hgfx hft
  have _ : Algebra.FormallyEtale A C := by
    change (β.comp α).FormallyEtale
    rw [← hcomp]
    exact hfg.formal
  have hkdim_BA_tr := ringKrullDim_stalk_eq_of_isFinite (g ≫ r) r g rfl (f x)
  have hkdim_BA : ringKrullDim B = ringKrullDim A := hkdim_BA_tr.1
  have htr_gB : (ResidueField.map (algebraMap A B)).trdegENat = 0 := hkdim_BA_tr.2
  have : CharZero (ResidueField A) := by
    let φKA : K →+* ResidueField A :=
      (IsLocalRing.residue A).comp
        (((Z.presheaf.germ ⊤ (g (f x)) trivial).hom.comp (r.app ⊤).hom).comp
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
    exact charZero_of_injective_ringHom' (R := K) (S := ResidueField A) φKA φKA.injective
  have htr_fB : (f.mapRes x).trdegENat = 0 := by
    have hfg_tr := (ringKrullDim_stalk_eq_of_isFinite (f ≫ g ≫ r) r (f ≫ g) rfl x).2
    have hcomp_res : ((f ≫ g).mapRes x) = (f.mapRes x).comp (g.mapRes (f x)) := by
      ext z
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
      change IsLocalRing.residue (X.Os x) ((f ≫ g).mapOs x a) =
        IsLocalRing.residue (X.Os x) (f.mapOs x (g.mapOs (f x) a))
      exact congrArg (IsLocalRing.residue (X.Os x)) (RingHom.congr_fun hcomp a)
    have htr_comp : ((f ≫ g).mapRes x).trdegENat =
        (g.mapRes (f x)).trdegENat + (f.mapRes x).trdegENat := by
      rw [hcomp_res]
      exact RingHom.trdegENat_comp_field (g.mapRes (f x)) (f.mapRes x)
    rw [htr_comp, show (g.mapRes (f x)).trdegENat = 0 from hkdim_BA_tr.2, zero_add] at hfg_tr
    exact hfg_tr
  have hkdim_CA : ringKrullDim C = ringKrullDim A := by
    have htr_gB' : (g.mapRes (f x)).trdegENat = 0 := htr_gB
    have hht_f : Order.height x = Order.height (f x) := by
      rw [(f ≫ g ≫ r).height_eq_resTrdeg x, (g ≫ r).height_eq_resTrdeg (f x),
        show (f ≫ g ≫ r) = f ≫ (g ≫ r) from rfl,
        Scheme.Hom.resTrdeg_comp, htr_fB, add_zero]
    have hht_g : Order.height (f x) = Order.height (g (f x)) := by
      rw [(g ≫ r).height_eq_resTrdeg (f x), r.height_eq_resTrdeg (g (f x)),
        Scheme.Hom.resTrdeg_comp, htr_gB', add_zero]
    have htr_step : ∀ {U V : Scheme.{0}} [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral V]
        (φ : U ⟶ V) [IsDominant φ] (ψ : V ⟶ Sp K) [LocallyOfFiniteType ψ]
        (hφ0 : (φ.mapRes (genericPoint U)).trdegENat = 0),
        (ψ.pt (φ.pt (U.ptRes (genericPoint U)))).toRingHom.trdegENat =
          (ψ.pt (V.ptRes (genericPoint V))).toRingHom.trdegENat := by
      intro U V _ _ φ _ ψ _ hφ0
      let rU : U.Fn →+* U.residueField (genericPoint U) := IsLocalRing.residue (U.Os (genericPoint U))
      let rV : V.Fn →+* V.residueField (genericPoint V) := IsLocalRing.residue (V.Os (genericPoint V))
      let : Field (V.Os (genericPoint V)) := V.fieldGeneric
      have hV_bij : Function.Bijective (IsLocalRing.residue (V.Os (genericPoint V))) := by
        refine ⟨?_, IsLocalRing.residue_surjective⟩
        rw [injective_iff_map_eq_zero]
        intro a ha
        have hm : a ∈ maximalIdeal (V.Os (genericPoint V)) :=
          (IsLocalRing.mem_maximalIdeal a).mpr fun hu =>
            (IsLocalRing.residue_ne_zero_iff_isUnit (R := V.Os (genericPoint V)) a).mpr hu ha
        have hbot : maximalIdeal (V.Os (genericPoint V)) = ⊥ :=
          IsLocalRing.isField_iff_maximalIdeal_eq.mp (Field.toIsField (V.Os (genericPoint V)))
        rw [hbot, Ideal.mem_bot] at hm
        exact hm
      let eV : V.Os (genericPoint V) ≃+* V.residueField (genericPoint V) :=
        RingEquiv.ofBijective (IsLocalRing.residue (V.Os (genericPoint V))) hV_bij
      have hφ_gen : φ (genericPoint U) = genericPoint V := by
        have hgp : IsGenericPoint (φ (genericPoint U)) (univ : Set V) := by
          rw [isGenericPoint_def]
          have h0 : ({φ (genericPoint U)} : Set V) = φ '' ({genericPoint U} : Set U) :=
            (Set.image_singleton (f := φ) (a := genericPoint U)).symm
          rw [h0]
          rw [← closure_image_closure (f := ⇑φ) (s := ({genericPoint U} : Set U)) φ.continuous,
            (isGenericPoint_def (x := genericPoint U) (S := univ)).mp (genericPoint_spec U),
            Set.image_univ, (IsDominant.denseRange (f := φ)).closure_range]
        exact hgp.eq (genericPoint_spec V)
      let e_gen_inv : V.residueField (genericPoint V) →+* V.residueField (φ (genericPoint U)) :=
        (Scheme.residueFieldCongr hφ_gen).inv.hom
      let f_res : V.residueField (genericPoint V) →+* U.residueField (genericPoint U) :=
        (φ.mapRes (genericPoint U)).comp e_gen_inv
      have hf_res0 : f_res.trdegENat = 0 := by
        rw [RingHom.trdegENat_comp_field, hφ0, add_zero]
        exact RingHom.trdegENat_of_surjective (f := e_gen_inv)
          (ConcreteCategory.bijective_of_isIso (Scheme.residueFieldCongr hφ_gen).inv).2
      have hpt_eq : φ.pt (U.ptRes (genericPoint U)) = V.ptFn.map (f_res.comp rV) := by
        have h1 : U.ptRes (genericPoint U) = U.ptFn.map rU := rfl
        rw [h1, Scheme.pt.pt_map, Scheme.Hom.pt_ptFn]
        have hmap : (V.ptFn.map φ.mapFn).map rU = V.ptFn.map (rU.comp φ.mapFn) := by
          rw [Scheme.pt.map_map]
        rw [hmap]
        congr 1
        ext a
        have hsp_eq' : (V.presheaf.stalkSpecializes (hφ_gen ▸ (specializes_rfl : genericPoint V ⤳ genericPoint V))).hom a = a := by
          have aux0 : ∀ (w : V) (h : w = genericPoint V),
              (V.presheaf.stalkSpecializes (h.symm ▸ (specializes_rfl : genericPoint V ⤳ genericPoint V))).hom a = a := by
            rintro _ rfl
            exact ConcreteCategory.congr_hom (TopCat.Presheaf.stalkSpecializes_refl V.presheaf (genericPoint V)) a
          exact aux0 (genericPoint V) rfl
        have haux : ∀ (w : V) (hw : w = genericPoint V) (hsp : genericPoint V ⤳ w)
              (c : V.Os (genericPoint V)) (b' : V.Os w) (b'' : V.Os (φ (genericPoint U))),
              b' = stalkCongr hw.symm c →
              (∀ (h : w = φ (genericPoint U)), b'' = stalkCongr h b') →
              f_res (IsLocalRing.residue (V.Os (genericPoint V)) c) =
                rU (φ.mapOs (genericPoint U) b'') := by
          rintro _ rfl hsp c b' b'' hb' hb''
          have hb''_eq : b'' = stalkCongr hφ_gen.symm c := by
            rw [hb'' hφ_gen.symm, hb']; rfl
          rw [hb''_eq]
          have he_gen_inv : ∀ (w : V) (h : φ (genericPoint U) = w) (x : V.Os w),
              (Scheme.residueFieldCongr h).inv (IsLocalRing.residue (V.Os w) x) =
                IsLocalRing.residue (V.Os (φ (genericPoint U))) (stalkCongr h.symm x) := by
            rintro _ rfl x; rfl
          exact congrArg (Scheme.Hom.mapRes φ (genericPoint U)) (he_gen_inv (genericPoint V) hφ_gen c)
        have h2 := haux (genericPoint V) rfl
          (hφ_gen ▸ (specializes_rfl : genericPoint V ⤳ genericPoint V))
          a a (stalkCongr hφ_gen.symm a) rfl (fun _ => rfl)
        have hmap' : (rU.comp (Scheme.Hom.mapFn φ)) a = rU (φ.mapOs (genericPoint U) (stalkCongr hφ_gen.symm a)) := by
          let b₀ : V.Os (genericPoint V) := a
          have h_rhs : U.toFn (genericPoint U) (φ.mapOs (genericPoint U) (stalkCongr hφ_gen.symm b₀)) =
              φ.mapOs (genericPoint U) (stalkCongr hφ_gen.symm b₀) :=
            ConcreteCategory.congr_hom (TopCat.Presheaf.stalkSpecializes_refl U.presheaf (genericPoint U)) _
          have h_lhs : V.toFn (φ (genericPoint U)) (stalkCongr hφ_gen.symm b₀) = b₀ := by
            have hgen : V.toFn (genericPoint V) b₀ = b₀ :=
              ConcreteCategory.congr_hom (TopCat.Presheaf.stalkSpecializes_refl V.presheaf (genericPoint V)) b₀
            have aux : ∀ (w : V) (hw : genericPoint V = w),
                V.toFn w (stalkCongr hw b₀) = V.toFn (genericPoint V) b₀ := by
              rintro _ rfl
              rfl
            exact (aux (φ (genericPoint U)) hφ_gen.symm).trans hgen
          have hm := φ.mapFn_toFn (genericPoint U) (stalkCongr hφ_gen.symm b₀)
          rw [h_lhs, h_rhs] at hm
          exact congrArg rU hm
        exact hmap'.trans (h2.symm.trans (rfl : f_res (rV a) = (f_res.comp rV) a))
      have htr_comp : (ψ.pt (φ.pt (U.ptRes (genericPoint U)))).toRingHom.trdegENat =
          (ψ.pt (V.ptRes (genericPoint V))).toRingHom.trdegENat + f_res.trdegENat := by
        rw [hpt_eq]
        have hpt_ring : ∀ (G : Type) [CommRing G] (h : V.Fn →+* G),
            (ψ.pt (V.ptFn.map h)).toRingHom = h.comp ((ψ.pt V.ptFn).toRingHom) := by
          intro G _ h
          dsimp only [Scheme.pt.toRingHom, Scheme.Hom.pt, Scheme.pt.map, Sp.map, Sp.pre]
          let φH := (Spec.map (CommRingCat.ofHom h) ≫ V.ptFn.hom) ≫ ψ
          have h1 := Spec.map_preimage φH
          have h2 : CommRingCat.ofHom (Spec.preimage φH).hom =
              CommRingCat.ofHom (Spec.preimage (V.ptFn.hom ≫ ψ)).hom ≫ CommRingCat.ofHom h := by
            apply Spec.map_injective
            rw [Spec.map_comp]
            simp only [CommRingCat.ofHom_hom, Spec.map_preimage, φH, Category.assoc]
          exact congrArg CommRingCat.Hom.hom h2
        have h1 : (ψ.pt (V.ptFn.map (f_res.comp rV))).toRingHom =
            f_res.comp ((ψ.pt (V.ptRes (genericPoint V))).toRingHom) := by
          rw [hpt_ring, show V.ptRes (genericPoint V) = V.ptFn.map rV from rfl, hpt_ring,
            RingHom.comp_assoc]
        rw [h1, RingHom.trdegENat_comp_field]
      rw [htr_comp, hf_res0, add_zero]
    have hfg_gen : ((f ≫ g).mapRes (genericPoint X)).trdegENat = 0 :=
      (ringKrullDim_stalk_eq_of_isFinite (f ≫ g ≫ r) r (f ≫ g) rfl (genericPoint X)).2
    have hg_gen : (g.mapRes (genericPoint Y)).trdegENat = 0 :=
      (ringKrullDim_stalk_eq_of_isFinite (g ≫ r) r g rfl (genericPoint Y)).2
    have hf_gen : (f.mapRes (genericPoint X)).trdegENat = 0 := by
      have hf_gen' : f (genericPoint X) = genericPoint Y := by
        have hgp : IsGenericPoint (f (genericPoint X)) (univ : Set Y) := by
          rw [isGenericPoint_def]
          have h0 : ({f (genericPoint X)} : Set Y) = f '' ({genericPoint X} : Set X) :=
            (Set.image_singleton (f := f) (a := genericPoint X)).symm
          rw [h0]
          rw [← closure_image_closure (f := ⇑f) (s := ({genericPoint X} : Set X)) f.continuous,
            (isGenericPoint_def (x := genericPoint X) (S := univ)).mp (genericPoint_spec X),
            Set.image_univ, (IsDominant.denseRange (f := f)).closure_range]
        exact hgp.eq (genericPoint_spec Y)
      let e_fg_inv : Y.residueField (genericPoint Y) →+* Y.residueField (f (genericPoint X)) :=
        (Scheme.residueFieldCongr hf_gen').inv.hom
      have htr_comp : ((f ≫ g).mapRes (genericPoint X)).trdegENat =
          (f.mapRes (genericPoint X)).trdegENat + (g.mapRes (genericPoint Y)).trdegENat := by
        let e_gfg : Z.residueField (g (f (genericPoint X))) →+* Z.residueField (g (genericPoint Y)) :=
          (Scheme.residueFieldCongr (congrArg g hf_gen')).hom.hom
        have hcomp_res : (f ≫ g).mapRes (genericPoint X) =
            ((f.mapRes (genericPoint X)).comp (e_fg_inv.comp (g.mapRes (genericPoint Y)))).comp e_gfg := by
          ext z
          obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
          have hcancel : ∀ (w₁ w₂ : Y) (h12 : w₂ = w₁) (b : Z.Os (g w₂)),
              (Scheme.residueFieldCongr h12).inv.hom
                (g.mapRes w₁ ((Scheme.residueFieldCongr (congrArg g h12)).hom.hom
                  (IsLocalRing.residue (Z.Os (g w₂)) b))) =
                g.mapRes w₂ (IsLocalRing.residue (Z.Os (g w₂)) b) := by
            rintro w₁ _ rfl b
            rfl
          change (f ≫ g).mapRes (genericPoint X) (IsLocalRing.residue (Z.Os (g (f (genericPoint X)))) a) =
            f.mapRes (genericPoint X) (e_fg_inv (g.mapRes (genericPoint Y) (e_gfg (IsLocalRing.residue (Z.Os (g (f (genericPoint X)))) a))))
          rw [hcancel (genericPoint Y) (f (genericPoint X)) hf_gen' a]
          change IsLocalRing.residue (X.Os (genericPoint X)) ((f ≫ g).mapOs (genericPoint X) a) =
            IsLocalRing.residue (X.Os (genericPoint X)) (f.mapOs (genericPoint X) (g.mapOs (f (genericPoint X)) a))
          exact congrArg (IsLocalRing.residue (X.Os (genericPoint X)))
            (RingHom.congr_fun (Scheme.Hom.comp_mapOs f g (genericPoint X)) a)
        rw [hcomp_res]
        calc (((f.mapRes (genericPoint X)).comp (e_fg_inv.comp (g.mapRes (genericPoint Y)))).comp e_gfg).trdegENat
            = e_gfg.trdegENat + ((f.mapRes (genericPoint X)).comp (e_fg_inv.comp (g.mapRes (genericPoint Y)))).trdegENat :=
              RingHom.trdegENat_comp_field e_gfg ((f.mapRes (genericPoint X)).comp (e_fg_inv.comp (g.mapRes (genericPoint Y))))
          _ = e_gfg.trdegENat + ((e_fg_inv.comp (g.mapRes (genericPoint Y))).trdegENat + (f.mapRes (genericPoint X)).trdegENat) := by
              rw [RingHom.trdegENat_comp_field (e_fg_inv.comp (g.mapRes (genericPoint Y))) (f.mapRes (genericPoint X))]
          _ = e_gfg.trdegENat + ((g.mapRes (genericPoint Y)).trdegENat + e_fg_inv.trdegENat + (f.mapRes (genericPoint X)).trdegENat) := by
              rw [RingHom.trdegENat_comp_field (g.mapRes (genericPoint Y)) e_fg_inv]
        have he0 : e_fg_inv.trdegENat = 0 :=
          RingHom.trdegENat_of_surjective (f := e_fg_inv)
            (ConcreteCategory.bijective_of_isIso (Scheme.residueFieldCongr hf_gen').inv).2
        have he1 : e_gfg.trdegENat = 0 :=
          RingHom.trdegENat_of_surjective (f := e_gfg)
            (ConcreteCategory.bijective_of_isIso (Scheme.residueFieldCongr (congrArg g hf_gen')).hom).2
        rw [he0, he1, add_zero, zero_add, add_comm]
      rw [htr_comp, hg_gen, add_zero] at hfg_gen
      exact hfg_gen
    have hdim_XY : topologicalKrullDim X = topologicalKrullDim Y := by
      rw [Scheme.dim_eq_height (x := genericPoint X) (fun _ => le_top),
        Scheme.dim_eq_height (x := genericPoint Y) (fun _ => le_top),
        (f ≫ g ≫ r).height_eq_trdeg (genericPoint X),
        (g ≫ r).height_eq_trdeg (genericPoint Y)]
      have hcomp : ((f ≫ g ≫ r).pt (X.ptRes (genericPoint X))).toRingHom.trdegENat =
          ((g ≫ r).pt (f.pt (X.ptRes (genericPoint X)))).toRingHom.trdegENat := by
        rw [Scheme.pt.pt_comp]
      rw [hcomp, htr_step f (g ≫ r) hf_gen]
    have hdim_YZ : topologicalKrullDim Y = topologicalKrullDim Z := by
      rw [Scheme.dim_eq_height (x := genericPoint Y) (fun _ => le_top),
        Scheme.dim_eq_height (x := genericPoint Z) (fun _ => le_top),
        (g ≫ r).height_eq_trdeg (genericPoint Y),
        r.height_eq_trdeg (genericPoint Z)]
      have hcomp : ((g ≫ r).pt (Y.ptRes (genericPoint Y))).toRingHom.trdegENat =
          (r.pt (g.pt (Y.ptRes (genericPoint Y)))).toRingHom.trdegENat := by
        rw [Scheme.pt.pt_comp]
      rw [hcomp, htr_step g r hg_gen]
    have hcoh_f : Order.coheight x = Order.coheight (f x) := by
      have h1 := (f ≫ g ≫ r).height_add_coheight x
      have h2 := (g ≫ r).height_add_coheight (f x)
      rw [hht_f, hdim_XY] at h1
      exact WithTop.add_left_cancel ((g ≫ r).height_lt_top (f x)).ne (WithBot.coe_injective (h1.trans h2.symm))
    have hcoh_g : Order.coheight (f x) = Order.coheight (g (f x)) := by
      have h1 := (g ≫ r).height_add_coheight (f x)
      have h2 := r.height_add_coheight (g (f x))
      rw [hht_g, hdim_YZ] at h1
      exact WithTop.add_left_cancel (r.height_lt_top (g (f x))).ne (WithBot.coe_injective (h1.trans h2.symm))
    change ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Z.presheaf.stalk (g (f x)))
    rw [ringKrullDim_stalk_eq_coheight x, ringKrullDim_stalk_eq_coheight (g (f x)),
      hcoh_f, hcoh_g]
  obtain ⟨hAB_et, hBC_et⟩ :=
    formallyEtale_of_comp_formallyEtale_essFiniteType (A := A) (B := B) (C := C)
      hkdim_BA hkdim_CA htr_gB htr_fB
  refine ⟨⟨f.fpAt x, ?_⟩, ⟨g.fpAt (f x), ?_⟩⟩
  · exact hBC_et
  · exact hAB_et

/-- Étale cancellation on stalks of finite dominant morphisms between smooth
integral schemes over a characteristic zero field. -/
theorem etale_of_comp_etale [CharZero K]
    {π : X ⟶ Sp K} {q : Y ⟶ Sp K} {r : Z ⟶ Sp K}
    [Smooth π] [Smooth q] [Smooth r]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hfg_over : f ≫ g ≫ r = π)
    {x : X} (hfg : (f ≫ g).EtaleAt x) :
    f.EtaleAt x ∧ g.EtaleAt (f x) := by
  have hfx : f x ∈ q.smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  have hgfx : g (f x) ∈ r.smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  exact etale_of_comp_etale_at_smooth (π := π) (q := q) (r := r) f g hfg_over hfx hgfx hfg

/-- Smooth variant of `etale_of_comp_etale` for three integral schemes smooth of
the same relative dimension over a characteristic zero field. -/
theorem etale_of_comp_etale_smooth [CharZero K]
    {π : X ⟶ Sp K} {q : Y ⟶ Sp K} {r : Z ⟶ Sp K} {n : ℕ}
    (hX : SmoothN π n) (hY : SmoothN q n) (hZ : SmoothN r n)
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hfg_over : f ≫ g ≫ r = π)
    {x : X} (hfg : (f ≫ g).EtaleAt x) :
    f.EtaleAt x ∧ g.EtaleAt (f x) := by
  have := hX.smooth
  have := hY.smooth
  have := hZ.smooth
  exact etale_of_comp_etale (π := π) (q := q) (r := r) f g hfg_over hfg

end EtaleCancel

section InvariantEtaleOpen

variable {K : Type} [Field K]

/-- Iterates of a finite morphism are finite. -/
lemma isFinite_morphismIterate {X : Scheme.{0}} (h : X ⟶ X) [IsFinite h] :
    ∀ m : ℕ, IsFinite (morphismIterate h m)
  | 0 => inferInstanceAs (IsFinite (𝟙 X))
  | m + 1 => by
      rw [morphismIterate]
      have := isFinite_morphismIterate h m
      infer_instance


/-- Iterates of an endomorphism agree with `morphismIterate`. -/
private lemma morphismIterate_apply_eq_iterate {X : Scheme.{0}} (h : X ⟶ X) :
    ∀ (n : ℕ) (x : X), morphismIterate h n x = (⇑h)^[n] x
  | 0, _ => rfl
  | n + 1, x => by
      rw [morphismIterate, Scheme.Hom.comp_apply, morphismIterate_apply_eq_iterate h n x,
        Function.iterate_succ_apply']

/-- Purely algebraic `lem:stratum` (avoiding-open form): for any normal projective integral
variety over a characteristic zero field, any finite dominant self-morphism `h`, and any nonempty
open subset `V` whose forward orbits stay in the étale locus of `h`, there exists a proper closed
subset `B` whose open complement `Bᶜ` is forward-orbit invariant (`∀ x ∉ B, ∀ n, h^[n] x ∉ B`) and
on which every iterate `h^[k]` is étale. -/
theorem exists_invariant_etale_open_of_avoiding_open
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π]
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (h : X ⟶ X) [IsFinite h] [IsDominant h] (hh : h ≫ π = π)
    (V : Set X) (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hV_etale : ∀ x ∈ V, ∀ n : ℕ, h.EtaleAt ((⇑h)^[n] x)) :
    ∃ B : Set X, IsClosed B ∧ B ≠ univ ∧
      (∀ x : X, x ∉ B → ∀ n : ℕ, (⇑h)^[n] x ∉ B) ∧
      (∀ x : X, x ∉ B → ∀ k : ℕ, (morphismIterate h k).EtaleAt x) ∧
      ∀ x : X, x ∉ B → h.EtaleAt x := by
  have : IsQuasiProjective π := IsProjective.isQuasiProjective π
  have : LocallyOfFiniteType π := IsQuasiProjective.locallyOfFiniteType π
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian X := by
    have := IsProjective.isProper π
    have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
    exact { __ := LocallyOfFiniteType.isLocallyNoetherian π }
  have : LocallyOfFinitePresentation π :=
    Iff.mpr LocallyOfFinitePresentation.iff_locallyOfFiniteType inferInstance
  have : LocallyOfFinitePresentation h :=
    Iff.mpr LocallyOfFinitePresentation.iff_locallyOfFiniteType inferInstance
  have hfin_iter : ∀ k : ℕ, IsFinite (morphismIterate h k) := isFinite_morphismIterate h
  have hlp_iter : ∀ k : ℕ, LocallyOfFinitePresentation (morphismIterate h k) := fun k => by
    have := hfin_iter k
    exact Iff.mpr LocallyOfFinitePresentation.iff_locallyOfFiniteType inferInstance
  have _ := hnorm
  have _ := hh
  have hcomp_step : ∀ m : ℕ, morphismIterate h m ≫ h = morphismIterate h (m + 1) := fun m => by
    induction m with
    | zero => simp [morphismIterate]
    | succ m ih =>
        change (morphismIterate h m ≫ h) ≫ h = (morphismIterate h (m + 1)) ≫ h
        rw [ih]
  have hV_iter : ∀ x ∈ V, ∀ k : ℕ, (morphismIterate h (k + 1)).EtaleAt x := by
    intro x hx k
    induction k with
    | zero =>
        rw [show morphismIterate h 1 = h by simp [morphismIterate]]
        exact hV_etale x hx 0
    | succ k ih =>
        rw [← hcomp_step (k + 1)]
        exact ih.comp (by rw [morphismIterate_apply_eq_iterate]; exact hV_etale x hx (k + 1))
  let B : Set X := closure (⋃ k : ℕ, {x : X | ¬ (morphismIterate h (k + 1)).EtaleAt x})
  have hB_closed : IsClosed B := isClosed_closure
  have hB_not_iter : ∀ x : X, x ∉ B → ∀ k : ℕ, (morphismIterate h (k + 1)).EtaleAt x := by
    intro x hxB k
    by_contra hna
    exact hxB (subset_closure (Set.mem_iUnion.mpr ⟨k, hna⟩))
  have hB_step : ∀ x : X,
      (∀ k : ℕ, (morphismIterate h (k + 1)).EtaleAt x) →
      ∀ m : ℕ, (morphismIterate h (m + 1)).EtaleAt (h x) := by
    intro x hx_all m
    let g := morphismIterate h (m + 1)
    let A := X.Os ((morphismIterate h (m + 2)) x)
    let D := X.Os (h x)
    let C := X.Os x
    have hhg_eq : h ≫ g = morphismIterate h (m + 2) := by
      rw [show g = morphismIterate h (m + 1) from rfl]
      have : ∀ n : ℕ, h ≫ morphismIterate h n = morphismIterate h (n + 1) := fun n => by
        induction n with
        | zero => simp [morphismIterate]
        | succ n ih => rw [← hcomp_step n, ← Category.assoc, ih, hcomp_step]
      exact this (m + 1)
    have hpt : (morphismIterate h (m + 2)) x = g (h x) := by
      rw [← hhg_eq, Scheme.Hom.comp_apply]
    let A := X.Os (g (h x))
    let fRS : A →+* D := g.mapOs (h x)
    let gST : D →+* C := h.mapOs x
    let instAlgAD : Algebra A D := fRS.toAlgebra
    let instAlgDC : Algebra D C := gST.toAlgebra
    let instAlgAC : Algebra A C := (gST.comp fRS).toAlgebra
    have : IsScalarTower A D C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hcomp_fe : (gST.comp fRS).FormallyEtale := by
      have h1 : gST.comp fRS = (h ≫ g).mapOs x := (Scheme.Hom.comp_mapOs h g x).symm
      rw [h1]
      have h2 : ∀ (k : X ⟶ X) (hk : k = h ≫ g),
          (k.mapOs x).FormallyEtale → ((h ≫ g).mapOs x).FormallyEtale := by
        rintro _ rfl hk; exact hk
      exact h2 (morphismIterate h (m + 2)) hhg_eq.symm (hx_all (m + 1)).formal
    have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk (g (h x))))
    have : IsNoetherianRing D := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk (h x)))
    have : IsNoetherianRing C := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
    have : IsLocalHom (algebraMap D C) := inferInstanceAs (IsLocalHom (h.stalkMap x).hom)
    have : Algebra.EssFiniteType A D := LocallyOfFiniteType.stalkMap g (h x)
    have : Algebra.EssFiniteType D C := LocallyOfFiniteType.stalkMap h x
    have : Algebra.FormallyEtale A C := hcomp_fe
    have : Algebra.FormallyEtale D C := by
      change (h.mapOs x).FormallyEtale
      have h0 := (hx_all 0).formal
      rwa [show morphismIterate h 1 = h by simp [morphismIterate]] at h0
    have hfe : Algebra.FormallyEtale A D :=
      formallyEtale_of_comp_of_formallyEtale_right (R := A) (S := D) (T := C)
    refine ⟨g.fpAt (h x), ?_⟩
    exact RingHom.formallyEtale_algebraMap.mpr hfe
  have hB_orbit : ∀ x : X, x ∉ B → ∀ (n m : ℕ),
      (morphismIterate h (m + 1)).EtaleAt ((⇑h)^[n] x) := by
    intro x hxB n
    induction n with
    | zero => intro m; exact hB_not_iter x hxB m
    | succ n ih =>
        intro m
        rw [Function.iterate_succ_apply']
        exact hB_step ((⇑h)^[n] x) ih m
  have hclosed_iter : ∀ k : ℕ, IsClosed {x : X | ¬ (morphismIterate h (k + 1)).EtaleAt x} :=
    fun k => (isOpen_iff_mem_nhds.mpr fun _ hx => Scheme.Hom.EtaleAt.eventually hx).isClosed_compl
  have hiter_lfp : ∀ k : ℕ, LocallyOfFinitePresentation (morphismIterate h k) := fun k => by
    have := isFinite_morphismIterate h k
    exact Iff.mpr LocallyOfFinitePresentation.iff_locallyOfFiniteType inferInstance
  have hcomp_iter : ∀ a b : ℕ, morphismIterate h (a + b) = morphismIterate h a ≫ morphismIterate h b := by
    intro a b
    induction b with
    | zero => simp [morphismIterate]
    | succ b ih => rw [← Nat.add_assoc, morphismIterate, ih, Category.assoc, ← morphismIterate]
  have etaleAt_comp_right : ∀ (g₁ g₂ : X ⟶ X) (x : X),
      [IsFinite g₁] → [IsFinite g₂] → g₁.EtaleAt x → (g₁ ≫ g₂).EtaleAt x → g₂.EtaleAt (g₁ x) := by
    intro g₁ g₂ x _ _ hg₁ het
    let R := X.Os (g₂ (g₁ x))
    let S := X.Os (g₁ x)
    let T := X.Os x
    let fRS : R →+* S := g₂.mapOs (g₁ x)
    let gST : S →+* T := g₁.mapOs x
    let instAlgRS : Algebra R S := fRS.toAlgebra
    let instAlgST : Algebra S T := gST.toAlgebra
    let instAlgRT : Algebra R T := (gST.comp fRS).toAlgebra
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hcomp_eq : gST.comp fRS = (g₁ ≫ g₂).mapOs x :=
      (Scheme.Hom.comp_mapOs g₁ g₂ x).symm
    have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk (g₂ (g₁ x))))
    have : IsNoetherianRing S := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk (g₁ x)))
    have : IsNoetherianRing T := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
    have : IsLocalHom (algebraMap S T) := inferInstanceAs (IsLocalHom (g₁.stalkMap x).hom)
    have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap g₂ (g₁ x)
    have : Algebra.EssFiniteType S T := LocallyOfFiniteType.stalkMap g₁ x
    have : Algebra.FormallyEtale R T := by
      change (gST.comp fRS).FormallyEtale
      rw [hcomp_eq]; exact het.formal
    have : Algebra.FormallyEtale S T := hg₁.formal
    have hfe : Algebra.FormallyEtale R S :=
      formallyEtale_of_comp_of_formallyEtale_right (R := R) (S := S) (T := T)
    exact ⟨g₂.fpAt (g₁ x), hfe⟩
  have hB_split : ∀ m : ℕ,
      B = {x : X | ¬ (morphismIterate h (m + 1)).EtaleAt x} ∪
        closure (⋃ k ∈ ({m}ᶜ : Set ℕ), {x : X | ¬ (morphismIterate h (k + 1)).EtaleAt x}) := by
    intro m
    have hunion : (⋃ k : ℕ, {x : X | ¬ (morphismIterate h (k + 1)).EtaleAt x}) =
        {x : X | ¬ (morphismIterate h (m + 1)).EtaleAt x} ∪
          ⋃ k ∈ ({m}ᶜ : Set ℕ), {x : X | ¬ (morphismIterate h (k + 1)).EtaleAt x} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk⟩
        by_cases h : k = m
        · left; rwa [← h]
        · right; exact ⟨k, h, hk⟩
      · rintro (hk | ⟨k, _, hk⟩)
        · exact ⟨m, hk⟩
        · exact ⟨k, hk⟩
    change closure (⋃ k : ℕ, {x : X | ¬ (morphismIterate h (k + 1)).EtaleAt x}) = _
    rw [hunion, closure_union, (hclosed_iter m).closure_eq]
  have hB_not_iter : ∀ x : X, x ∉ B → ∀ m : ℕ, (morphismIterate h (m + 1)).EtaleAt x := by
    intro x hxB m
    by_contra hxm
    exact hxB ((hB_split m).symm ▸ Or.inl hxm)
  have hB_ne : B ≠ univ := by
    intro huniv
    obtain ⟨x₀, hx₀V⟩ := hV_ne
    have hx₀B : x₀ ∈ B := huniv ▸ Set.mem_univ x₀
    have hV_iter_all : ∀ k : ℕ, V ⊆ {y : X | (morphismIterate h (k + 1)).EtaleAt y} :=
      fun k y hyV => hV_iter y hyV k
    have hdisj0 : Disjoint V {y : X | ¬ (morphismIterate h 1).EtaleAt y} := by
      rw [Set.disjoint_left]
      intro y hyV hyC; exact hyC (hV_iter_all 0 hyV)
    have hdisj : Disjoint V (closure (⋃ k ∈ ({0}ᶜ : Set ℕ), {y : X | ¬ (morphismIterate h (k + 1)).EtaleAt y})) := by
      rw [Set.disjoint_left]
      intro y hyV hyCl
      obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hyCl V hV_open hyV
      rcases Set.mem_iUnion₂.mp hzC with ⟨k, hk0, hzk⟩
      exact hzk (hV_iter_all k hzV)
    have hnotB : x₀ ∉ B := by
      rw [hB_split 0]
      rintro (h1 | h2)
      · exact Set.disjoint_left.mp hdisj0 hx₀V h1
      · exact Set.disjoint_left.mp hdisj hx₀V h2
    exact hnotB hx₀B
  have hopen_h : ∀ (x : X), h.EtaleAt x →
      ∀ W : Set X, IsOpen W → x ∈ W →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ (∀ u ∈ V, h.EtaleAt u) ∧ IsOpen (h '' V) := by
    intro x hx W hW hxW
    let U : X.Opens := ⟨{z | h.EtaleAt z}, isOpen_iff_mem_nhds.mpr
      fun _ hz => Scheme.Hom.EtaleAt.eventually hz⟩
    have : Etale (U.ι ≫ h) := Scheme.Hom.etale_iff_forall_etaleAt.mpr
      fun w => (U.ι.etaleAt w).comp w.property
    have : UniversallyOpen (U.ι ≫ h) := inferInstance
    let W_op : X.Opens := ⟨W, hW⟩
    let WU : X.Opens := U ⊓ W_op
    have hsub : Set.range WU.ι ⊆ Set.range U.ι := by
      rw [WU.range_ι, U.range_ι]; exact inf_le_left
    let inclU : WU.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι WU.ι hsub
    have hfac : inclU ≫ U.ι = WU.ι := IsOpenImmersion.lift_fac U.ι WU.ι hsub
    have : UniversallyOpen (inclU ≫ U.ι ≫ h) := inferInstance
    have : UniversallyOpen (WU.ι ≫ h) := by
      rwa [← hfac, Category.assoc]
    refine ⟨(WU : Set X), WU.2, ⟨hx, hxW⟩, fun _ hy => hy.2, fun _ hy => hy.1, ?_⟩
    have hrange : h '' (WU : Set X) = Set.range (WU.ι ≫ h) := by
      ext y
      rw [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨u, ⟨huU, huW⟩, rfl⟩
        exact ⟨⟨u, ⟨huU, huW⟩⟩, rfl⟩
      · rintro ⟨⟨u, ⟨huU, huW⟩⟩, rfl⟩
        exact ⟨u, ⟨huU, huW⟩, rfl⟩
    rw [hrange]
    exact (WU.ι ≫ h).isOpenMap.isOpen_range
  have hB_inv_step : ∀ x : X, x ∉ B → h x ∉ B := by
    intro x hxB hhxB
    have hx_et : h.EtaleAt x := by
      have h0 := hB_not_iter x hxB 0
      rwa [show morphismIterate h 1 = h by simp [morphismIterate]] at h0
    have hcl : x ∈ closure (B : Set X) := by
      refine mem_closure_iff.mpr fun W hW hxW => ?_
      obtain ⟨V, _, hxV, hVW, hV_et, hopen_im⟩ := hopen_h x hx_et W hW hxW
      obtain ⟨y, hy_im, hy_union⟩ := mem_closure_iff.mp hhxB (h '' V) hopen_im ⟨x, hxV, rfl⟩
      rcases hy_im with ⟨u, huV, rfl⟩
      rcases Set.mem_iUnion.mp hy_union with ⟨k, hyk⟩
      refine ⟨u, hVW huV, subset_closure (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)⟩
      intro het_u
      have hcomp := etaleAt_comp_right h (morphismIterate h (k + 1)) u (hV_et u huV)
        (by
          have h1 : h ≫ morphismIterate h (k + 1) = morphismIterate h (k + 2) := by
            rw [show k + 2 = 1 + (k + 1) by omega]
            exact (hcomp_iter 1 (k + 1)).symm
          rwa [h1])
      exact hyk hcomp
    rw [hB_closed.closure_eq] at hcl
    exact hxB hcl
  have hB_inv : ∀ x : X, x ∉ B → ∀ n : ℕ, (⇑h)^[n] x ∉ B := by
    intro x hxB n
    induction n with
    | zero => exact hxB
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hB_inv_step ((⇑h)^[n] x) ih
  have hB_iter_etale : ∀ x : X, x ∉ B → ∀ k : ℕ, (morphismIterate h k).EtaleAt x := by
    intro x hxB k
    cases k with
    | zero =>
        rw [show morphismIterate h 0 = 𝟙 X from rfl]
        exact ⟨⟨⊤, trivial, inferInstance⟩, by rw [Scheme.Hom.id_mapOs]; exact .id _⟩
    | succ k => exact hB_not_iter x hxB k
  have hB_etale : ∀ x : X, x ∉ B → h.EtaleAt x := fun x hxB => by
    have h0 := hB_not_iter x hxB 0
    rwa [show morphismIterate h 1 = h by simp [morphismIterate]] at h0
  exact ⟨B, hB_closed, hB_ne, hB_inv, hB_iter_etale, hB_etale⟩

end InvariantEtaleOpen

section PeriodicSubvariety

variable {K : Type} [Field K]

/-- Pullback of a polarized line bundle along iterates of a morphism. -/
lemma polarized_iterate_lineMap {X : Scheme.{0}} (f : X ⟶ X) {H : X.Line} {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H ^ d)) (n : ℕ) :
    ((morphismIterate f n).lineMap H).Isomorphic (H ^ (d ^ n)) := by
  induction n with
  | zero => simp [morphismIterate, Scheme.Hom.id_lineMap, LineBundle.Isomorphic.refl]
  | succ n ih =>
    rw [morphismIterate, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, pow_succ, pow_mul]
    exact ((hp.pull (morphismIterate f n)).trans (by rw [map_pow])).trans (ih.pow d)

set_option maxHeartbeats 800000 in
/-- Normalizing a periodic irreducible closed subvariety not contained in a proper closed
`f`-invariant étale complement preserves the polarized dynamics and yields a finite dominant
return endomorphism `h` on a normal projective integral variety `Y` such that `ν ⁻¹' B` is a
proper closed `h`-invariant subset outside which `h` is étale. -/
private lemma isIntegrallyClosed_of_isLocalization'
    {D E : Type} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [CommRing E] [IsDomain E] [Algebra D E] [IsFractionRing D E]
    (M : Submonoid D) (hM_le : M ≤ nonZeroDivisors D)
    [Algebra (Localization M) E]
    (hlift : ∀ r : D, algebraMap (Localization M) E (algebraMap D (Localization M) r) = algebraMap D E r) :
    IsDomain (Localization M) ∧ IsIntegrallyClosed (Localization M) ∧
      IsFractionRing (Localization M) E := by
  have : IsScalarTower D (Localization M) E :=
    IsScalarTower.of_algebraMap_eq fun r => (hlift r).symm
  have hdom : IsDomain (Localization M) := IsLocalization.isDomain_localization hM_le
  have hinjR : Function.Injective (algebraMap D E) := IsFractionRing.injective D E
  have hinj_f : Function.Injective (algebraMap D (Localization M)) :=
    IsLocalization.injective _ hM_le
  have hinj : Function.Injective (algebraMap (Localization M) E) := by
    intro x y hxy
    obtain ⟨⟨a₁, ⟨b₁, hb₁⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a₂, ⟨b₂, hb₂⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    have hspec1 : algebraMap D E (a₁ * b₂) =
        algebraMap (Localization M) E (IsLocalization.mk' (Localization M) a₁ ⟨b₁, hb₁⟩) *
          algebraMap D E (b₁ * b₂) := by
      rw [IsScalarTower.algebraMap_apply D (Localization M) E (a₁ * b₂),
        IsScalarTower.algebraMap_apply D (Localization M) E (b₁ * b₂),
        map_mul, map_mul, map_mul, map_mul]
      have hmk : algebraMap D (Localization M) a₁ =
          IsLocalization.mk' (Localization M) a₁ ⟨b₁, hb₁⟩ *
            algebraMap D (Localization M) b₁ :=
        (IsLocalization.mk'_spec (S := Localization M) a₁ ⟨b₁, hb₁⟩).symm
      rw [hmk, map_mul]; ring
    have hspec2 : algebraMap D E (a₂ * b₁) =
        algebraMap (Localization M) E (IsLocalization.mk' (Localization M) a₂ ⟨b₂, hb₂⟩) *
          algebraMap D E (b₁ * b₂) := by
      rw [IsScalarTower.algebraMap_apply D (Localization M) E (a₂ * b₁),
        IsScalarTower.algebraMap_apply D (Localization M) E (b₁ * b₂),
        map_mul, map_mul, map_mul, map_mul]
      have hmk : algebraMap D (Localization M) a₂ =
          IsLocalization.mk' (Localization M) a₂ ⟨b₂, hb₂⟩ *
            algebraMap D (Localization M) b₂ :=
        (IsLocalization.mk'_spec (S := Localization M) a₂ ⟨b₂, hb₂⟩).symm
      rw [hmk, map_mul]; ring
    have haeq : algebraMap D E (a₁ * b₂) = algebraMap D E (a₂ * b₁) := by
      rw [hspec1, hspec2, hxy]
    have hab : a₁ * b₂ = a₂ * b₁ := hinjR haeq
    exact IsLocalization.mk'_eq_of_eq (by dsimp only; rw [mul_comm b₁ a₂, mul_comm b₂ a₁]; exact hab.symm)
  have hfrac : IsFractionRing (Localization M) E :=
    { map_units := fun ⟨y, hy⟩ => by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M y
        have hspec : IsLocalization.mk' (Localization M) a ⟨b, hb⟩ *
            algebraMap D (Localization M) b = algebraMap D (Localization M) a :=
          IsLocalization.mk'_spec (S := Localization M) a ⟨b, hb⟩
        have ha_nzd : a ∈ nonZeroDivisors D := by
          have hb_loc : algebraMap D (Localization M) b ∈ nonZeroDivisors (Localization M) :=
            mem_nonZeroDivisors_of_ne_zero fun h0 =>
              nonZeroDivisors.ne_zero (hM_le hb) (hinj_f (h0.trans (map_zero _).symm))
          have hloc : algebraMap D (Localization M) a ∈ nonZeroDivisors (Localization M) := by
            rw [← hspec]
            exact Submonoid.mul_mem _ hy hb_loc
          exact mem_nonZeroDivisors_iff_ne_zero.mpr fun ha0 =>
            mem_nonZeroDivisors_iff_ne_zero.mp hloc (by rw [ha0, map_zero])
        let hfr : IsFractionRing D E := inferInstance
        have hu_a : IsUnit (algebraMap D E a) := IsLocalization.map_units (S := E) (M := nonZeroDivisors D) ⟨a, ha_nzd⟩
        obtain ⟨ua, hua⟩ := hu_a
        have h1 : algebraMap (Localization M) E (IsLocalization.mk' (Localization M) a ⟨b, hb⟩) *
            algebraMap D E b = algebraMap D E a := by
          rw [← hlift a, ← hlift b, ← map_mul, hspec]
        refine isUnit_iff_exists.mpr ⟨algebraMap D E b * (↑ua⁻¹ : E), ?_, ?_⟩
        · rw [← mul_assoc, h1, ← hua, Units.mul_inv]
        · change algebraMap D E b * (↑ua⁻¹ : E) *
              algebraMap (Localization M) E (IsLocalization.mk' (Localization M) a ⟨b, hb⟩) = 1
          rw [mul_comm (algebraMap D E b), mul_assoc, mul_comm (algebraMap D E b), h1, ← hua, Units.inv_mul]
      surj := fun z => by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors D) z
        have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        refine ⟨⟨algebraMap D (Localization M) a,
          ⟨algebraMap D (Localization M) b, mem_nonZeroDivisors_of_ne_zero fun h0 =>
            hb0 (hinj_f (h0.trans (map_zero _).symm))⟩⟩, ?_⟩
        change z * algebraMap (Localization M) E (algebraMap D (Localization M) b) =
          algebraMap (Localization M) E (algebraMap D (Localization M) a)
        rw [← IsScalarTower.algebraMap_apply D (Localization M) E a,
          ← IsScalarTower.algebraMap_apply D (Localization M) E b]
        exact hz
      exists_of_eq := fun {x y} h => ⟨1, hinj (by simpa using h)⟩ }
  refine ⟨hdom, ?_, hfrac⟩
  rw [isIntegrallyClosed_iff E]
  intro x hx
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff E).mp ‹IsIntegrallyClosed D› hm
  refine ⟨IsLocalization.mk' (Localization M) r m, ?_⟩
  have hmul : algebraMap (Localization M) E (IsLocalization.mk' (Localization M) r m) *
      algebraMap D E m.1 = algebraMap D E r := by
    rw [IsScalarTower.algebraMap_apply D (Localization M) E m.1, ← map_mul]
    have hspec : IsLocalization.mk' (Localization M) r m *
        algebraMap D (Localization M) m.1 = algebraMap D (Localization M) r := by
      simp [IsLocalization.mk'_spec]
    rw [hspec, IsScalarTower.algebraMap_apply D (Localization M) E]
  apply mul_right_cancel₀ (show algebraMap D E m.1 ≠ 0 from
    (map_ne_zero_iff (algebraMap D E) hinjR).mpr (nonZeroDivisors.ne_zero (hM_le m.2)))
  rw [hmul]
  rw [Submonoid.smul_def, Algebra.smul_def] at hr
  exact hr.trans (mul_comm _ _)

/-- An integral algebra that is essentially of finite type is finite (Atiyah-Macdonald / Stacks 02GL). -/
private lemma moduleFinite_of_essFiniteType_of_isIntegral
    {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.IsIntegral R S] :
    Module.Finite R S := by
  classical
  obtain ⟨S₀, M, hS₀_ft, hM_loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra R S).mp inferInstance
  have htower : IsScalarTower R S₀ S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint_S₀ : Algebra.IsIntegral R S₀ := ⟨fun x => by
    obtain ⟨p, hpm, hpe⟩ := (inferInstance : Algebra.IsIntegral R S).isIntegral x.1
    refine ⟨p, hpm, Subtype.ext ?_⟩
    rw [ZeroMemClass.coe_zero, ← hpe]
    exact Polynomial.hom_eval₂ p (algebraMap R S₀) S₀.val.toRingHom x⟩
  have hfin_S₀ : Module.Finite R S₀ := @Algebra.IsIntegral.finite R S₀ _ _ _ hint_S₀ hS₀_ft
  have hinv_mem : ∀ m : M, ∃ u₀ : S₀, (↑(IsLocalization.map_units (M := M) S m).unit⁻¹ : S) = u₀.1 := by
    intro m
    let um : Sˣ := (IsLocalization.map_units (M := M) S m).unit
    let u : S := ↑um⁻¹
    obtain ⟨p, hpm, hpe⟩ := (inferInstance : Algebra.IsIntegral R S).isIntegral u
    have hd_pos : p.natDegree ≠ 0 := fun h0 => by
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpm h0
      rw [hp1, Polynomial.eval₂_one] at hpe
      exact one_ne_zero hpe
    have hsum : u ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
        algebraMap R S (p.coeff i) * u ^ i = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        hpm.coeff_natDegree, map_one, one_mul, add_comm] at hpe
      exact hpe
    let u₀ : S₀ := -∑ i ∈ Finset.range p.natDegree, algebraMap R S₀ (p.coeff i) * m.1 ^ (p.natDegree - 1 - i)
    refine ⟨u₀, ?_⟩
    have hum : (um : S) = m.1.1 := rfl
    have hmul : u * m.1.1 = 1 := by dsimp only [u]; rw [← hum]; exact Units.inv_mul um
    have hpow_m : m.1.1 ^ (p.natDegree - 1) * u ^ p.natDegree = u := by
      have hd : p.natDegree = (p.natDegree - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd_pos)).symm
      have h1' : u ^ p.natDegree = u ^ (p.natDegree - 1) * u := by
        conv_lhs => rw [hd, pow_succ]
      rw [h1', ← mul_assoc, ← mul_pow, mul_comm m.1.1 u, hmul, one_pow, one_mul]
    have h1 := congrArg (· * m.1.1 ^ (p.natDegree - 1)) hsum
    rw [zero_mul, add_mul, mul_comm (u ^ p.natDegree), hpow_m, Finset.sum_mul] at h1
    have h2 : u = -(∑ i ∈ Finset.range p.natDegree, algebraMap R S (p.coeff i) * u ^ i * m.1.1 ^ (p.natDegree - 1)) :=
      eq_neg_of_add_eq_zero_left h1
    have h3 : u = ∑ i ∈ Finset.range p.natDegree, -(algebraMap R S (p.coeff i) * m.1.1 ^ (p.natDegree - 1 - i)) := by
      rw [h2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
      have hm_u : m.1.1 ^ (p.natDegree - 1) = m.1.1 ^ (p.natDegree - 1 - i) * m.1.1 ^ i := by
        rw [← pow_add, show p.natDegree - 1 - i + i = p.natDegree - 1 by omega]
      have hpow_u : m.1.1 ^ i * u ^ i = 1 := by rw [← mul_pow, mul_comm m.1.1 u, hmul, one_pow]
      rw [hm_u]
      calc -(algebraMap R S (p.coeff i) * u ^ i * (m.1.1 ^ (p.natDegree - 1 - i) * m.1.1 ^ i))
          = -(algebraMap R S (p.coeff i) * m.1.1 ^ (p.natDegree - 1 - i) * (m.1.1 ^ i * u ^ i)) := by ring
        _ = -(algebraMap R S (p.coeff i) * m.1.1 ^ (p.natDegree - 1 - i)) := by rw [hpow_u, mul_one]
    change u = u₀.1
    rw [h3]
    change (∑ i ∈ Finset.range p.natDegree, -(algebraMap R S (p.coeff i) * m.1.1 ^ (p.natDegree - 1 - i))) =
      S₀.val (-∑ i ∈ Finset.range p.natDegree, algebraMap R S₀ (p.coeff i) * m.1 ^ (p.natDegree - 1 - i))
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    rfl
  have hsurj : Function.Surjective S₀.val.toLinearMap := by
    intro s
    obtain ⟨⟨y, m⟩, hs⟩ := IsLocalization.surj M s
    obtain ⟨u₀, hu₀⟩ := hinv_mem m
    refine ⟨y * u₀, ?_⟩
    change (y * u₀).1 = s
    rw [Subalgebra.coe_mul, ← hu₀]
    have h1 : s * m.1.1 = y.1 := hs
    let um : Sˣ := (IsLocalization.map_units (M := M) S m).unit
    have hum : (um : S) = m.1.1 := rfl
    calc y.1 * ↑um⁻¹ = (s * m.1.1) * ↑um⁻¹ := by rw [h1]
      _ = s * ((um : S) * ↑um⁻¹) := by rw [hum]; ring
      _ = s := by rw [Units.mul_inv um, mul_one]
  exact Module.Finite.of_surjective S₀.val.toLinearMap hsurj

/-- Steps 1-4: If `R → S` is formally étale, flat, essentially of finite type, and integral
over a Noetherian local domain `R`, and `R_ic ≃+* integralClosure R L` with `Module.Finite R R_ic`,
then `S ⊗[R] L` is a field and `D := S ⊗[R] R_ic` is an integrally closed domain with
`IsFractionRing D (S ⊗[R] L)`. -/
private lemma tensor_normal_of_smooth
    {R S L : Type}
    [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsDomain S]
    [Field L]
    [Algebra R L] [IsFractionRing R L]
    [Algebra R S] [Algebra.FormallyEtale R S] [Module.Flat R S] [Algebra.EssFiniteType R S]
    [Algebra.IsIntegral R S]
    (R_ic : Type) [CommRing R_ic] [IsDomain R_ic] [Algebra R R_ic] [Module.Finite R R_ic]
    (eRic : R_ic ≃+* integralClosure R L)
    (heRic_R : ∀ r : R, (eRic (algebraMap R R_ic r)).1 = algebraMap R L r) :
    let valRic : R_ic →+* L := (integralClosure R L).val.toRingHom.comp eRic.toRingHom
    IsField (S ⊗[R] L) ∧
      IsDomain (S ⊗[R] R_ic) ∧
      IsIntegrallyClosed (S ⊗[R] R_ic) ∧
      Function.Injective (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] S ⊗[R] R_ic) ∧
      Function.Injective (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] L) ∧
      @IsFractionRing S _ (S ⊗[R] L) _ (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] L).toRingHom.toAlgebra ∧
      ∃ (φD : (S ⊗[R] R_ic) →+* (S ⊗[R] L)),
        Function.Injective φD ∧
        (∀ s : S, φD (s ⊗ₜ[R] (1 : R_ic)) = s ⊗ₜ[R] (1 : L)) ∧
        (∀ r : R_ic, φD ((1 : S) ⊗ₜ[R] r) = (1 : S) ⊗ₜ[R] valRic r) ∧
        @IsFractionRing (S ⊗[R] R_ic) _ (S ⊗[R] L) _ φD.toAlgebra := by
  classical
  let valRic : R_ic →+* L := (integralClosure R L).val.toRingHom.comp eRic.toRingHom
  have hvalRic_inj : Function.Injective valRic := Subtype.val_injective.comp eRic.injective
  let : Algebra R_ic L := valRic.toAlgebra
  have hRic_frac : @IsFractionRing R_ic _ L _ valRic.toAlgebra := by
    have hic_frac : IsFractionRing (integralClosure R L) L :=
      { map_units := fun ⟨x, hx⟩ => isUnit_iff_ne_zero.mpr fun h0 =>
          mem_nonZeroDivisors_iff_ne_zero.mp hx (Subtype.ext h0)
        surj := fun z => by
          obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) z
          have hbRic : algebraMap R L b ∈ integralClosure R L := Subalgebra.algebraMap_mem _ b
          have hb_ne : (⟨algebraMap R L b, hbRic⟩ : integralClosure R L) ≠ 0 := fun h0 =>
            nonZeroDivisors.ne_zero hb ((IsFractionRing.injective R L)
              ((congrArg Subtype.val h0).trans (map_zero _).symm))
          refine ⟨⟨⟨algebraMap R L a, Subalgebra.algebraMap_mem _ a⟩,
            ⟨⟨algebraMap R L b, hbRic⟩, mem_nonZeroDivisors_of_ne_zero hb_ne⟩⟩, ?_⟩
          exact hz
        exists_of_eq := fun h => ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact Subtype.ext h⟩ }
    exact
      { map_units := fun ⟨x, hx⟩ =>
          IsLocalization.map_units (S := L) (M := nonZeroDivisors (integralClosure R L))
            ⟨eRic x, mem_nonZeroDivisors_of_ne_zero fun h0 =>
              mem_nonZeroDivisors_iff_ne_zero.mp hx (eRic.injective (h0.trans (map_zero _).symm))⟩
        surj := fun z => by
          obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (integralClosure R L)) z
          refine ⟨⟨eRic.symm a, ⟨eRic.symm b, mem_nonZeroDivisors_of_ne_zero fun h0 =>
            mem_nonZeroDivisors_iff_ne_zero.mp hb (by rw [← eRic.apply_symm_apply b, h0, map_zero])⟩⟩, ?_⟩
          dsimp only
          change z * (eRic (eRic.symm b)).1 = (eRic (eRic.symm a)).1
          rw [eRic.apply_symm_apply, eRic.apply_symm_apply]
          exact hz
        exists_of_eq := fun {x y} h => by
          obtain ⟨c, hc⟩ := hic_frac.exists_of_eq h
          have hc_nzd : eRic.symm c.1 ∈ nonZeroDivisors R_ic :=
            mem_nonZeroDivisors_of_ne_zero fun h0 =>
              nonZeroDivisors.ne_zero c.2 (eRic.symm.injective (h0.trans (map_zero _).symm))
          refine ⟨⟨eRic.symm c.1, hc_nzd⟩, ?_⟩
          apply eRic.injective
          rw [map_mul, map_mul, eRic.apply_symm_apply]
          exact hc }
  -- Step 1: `R → S` is finite and smooth!
  have hRS_fin : Module.Finite R S := moduleFinite_of_essFiniteType_of_isIntegral (R := R) (S := S)
  have hRS_free : Module.Free R S := Module.free_of_flat_of_isLocalRing
  have : Algebra.FiniteType R S := by
    obtain ⟨s, hs⟩ := @Module.Finite.fg_top R S _ _ _ hRS_fin
    refine ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
    have hmem : x ∈ Submodule.span R (s : Set S) := by rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => y ∈ Algebra.adjoin R (s : Set S))
      (fun y hy => Algebra.subset_adjoin hy) (Subalgebra.zero_mem _)
      (fun _ _ _ _ h1 h2 => Subalgebra.add_mem _ h1 h2)
      (fun r _ _ h1 => by rw [Algebra.smul_def]; exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) h1) hmem
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale R S := {}
  have : Algebra.Smooth R S := inferInstance
  -- Step 2: `E := L ⊗[R] S` is a domain and a field, hence `S ⊗[R] L` is a field!
  let E := L ⊗[R] S
  let : Algebra S E := Algebra.TensorProduct.rightAlgebra
  have hS_E_eq : ∀ s : S, algebraMap S E s = (1 : L) ⊗ₜ[R] s := fun _ => rfl
  have hSL_inj : Function.Injective (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] L) := by
    let fL : R →ₗ[R] L := Algebra.linearMap R L
    have hfL_inj : Function.Injective fL := IsFractionRing.injective R L
    have : Module.Flat R L := @IsLocalization.flat R L _ _ _ (nonZeroDivisors R) inferInstance
    have hinj : Function.Injective (LinearMap.lTensor S fL) :=
      Module.Flat.lTensor_preserves_injective_linearMap fL hfL_inj
    intro s₁ s₂ hs
    have h1 : (LinearMap.lTensor S fL) (s₁ ⊗ₜ[R] (1 : R)) = (LinearMap.lTensor S fL) (s₂ ⊗ₜ[R] (1 : R)) := by
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      change s₁ ⊗ₜ[R] (algebraMap R L 1) = s₂ ⊗ₜ[R] (algebraMap R L 1)
      rw [map_one]
      exact hs
    have h2 : s₁ ⊗ₜ[R] (1 : R) = s₂ ⊗ₜ[R] (1 : R) := hinj h1
    have h3 := congrArg (Algebra.TensorProduct.rid R S S) h2
    simpa using h3
  have hS_E_inj : Function.Injective (algebraMap S E) := by
    intro s₁ s₂ hs
    rw [hS_E_eq, hS_E_eq] at hs
    exact hSL_inj ((Algebra.TensorProduct.comm R S L).injective hs)
  have hRL_ne : ∀ u : nonZeroDivisors R, algebraMap R L u.1 ≠ 0 := fun u h0 =>
    nonZeroDivisors.ne_zero u.2 ((IsFractionRing.injective R L) (h0.trans (map_zero _).symm))
  have hclear_E : ∀ z : E, ∃ (s : S) (u : nonZeroDivisors R),
      z = algebraMap S E s * ((algebraMap R L u.1)⁻¹ ⊗ₜ[R] (1 : S)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul l s =>
        obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) l
        dsimp only at hab
        refine ⟨algebraMap R S a * s, ⟨b, hb⟩, ?_⟩
        have hl : l = algebraMap R L a * (algebraMap R L b)⁻¹ := by
          apply mul_right_cancel₀ (hRL_ne ⟨b, hb⟩)
          rw [mul_assoc, inv_mul_cancel₀ (hRL_ne ⟨b, hb⟩), mul_one]
          simpa [mul_comm] using hab
        have hstep : algebraMap S E (algebraMap R S a * s) = (algebraMap R L a) ⊗ₜ[R] s := by
          rw [hS_E_eq]; symm
          conv_lhs => rw [← mul_one (algebraMap R L a), ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
        rw [hl, hstep, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    | add x y ihx ihy =>
        obtain ⟨sx, ux, rfl⟩ := ihx
        obtain ⟨sy, uy, rfl⟩ := ihy
        refine ⟨algebraMap R S uy.1 * sx + algebraMap R S ux.1 * sy, ux * uy, ?_⟩
        rw [map_add (algebraMap S E), add_mul]
        have h1 : algebraMap S E sx * ((algebraMap R L ux.1)⁻¹ ⊗ₜ[R] (1 : S)) =
            algebraMap S E (algebraMap R S uy.1 * sx) * ((algebraMap R L (ux.1 * uy.1))⁻¹ ⊗ₜ[R] (1 : S)) := by
          have hstep : algebraMap S E (algebraMap R S uy.1 * sx) = (algebraMap R L uy.1) ⊗ₜ[R] sx := by
            rw [hS_E_eq]; symm
            conv_lhs => rw [← mul_one (algebraMap R L uy.1), ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
          rw [hstep, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            map_mul, mul_inv, ← mul_assoc, mul_comm (algebraMap R L uy.1) (algebraMap R L ux.1)⁻¹,
            mul_assoc, mul_inv_cancel₀ (hRL_ne uy), mul_one]
          symm; rw [hS_E_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        have h2 : algebraMap S E sy * ((algebraMap R L uy.1)⁻¹ ⊗ₜ[R] (1 : S)) =
            algebraMap S E (algebraMap R S ux.1 * sy) * ((algebraMap R L (ux.1 * uy.1))⁻¹ ⊗ₜ[R] (1 : S)) := by
          have hstep : algebraMap S E (algebraMap R S ux.1 * sy) = (algebraMap R L ux.1) ⊗ₜ[R] sy := by
            rw [hS_E_eq]; symm
            conv_lhs => rw [← mul_one (algebraMap R L ux.1), ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
          rw [hstep, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            map_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hRL_ne ux), one_mul]
          symm; rw [hS_E_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [h1, h2]
        rfl
  have hdom_E : IsDomain E := by
    have : Nontrivial E :=
      ⟨⟨0, 1, fun h => one_ne_zero (hS_E_inj (by rw [map_one, map_zero]; exact h.symm))⟩⟩
    have : NoZeroDivisors E := by
      refine ⟨fun {x y} hxy => ?_⟩
      obtain ⟨sx, ux, rfl⟩ := hclear_E x
      obtain ⟨sy, uy, rfl⟩ := hclear_E y
      have hprod : (algebraMap S E (sx * sy)) * ((algebraMap R L (ux.1 * uy.1))⁻¹ ⊗ₜ[R] (1 : S)) = 0 := by
        have h1 : (algebraMap S E sx * ((algebraMap R L ux.1)⁻¹ ⊗ₜ[R] (1 : S))) *
            (algebraMap S E sy * ((algebraMap R L uy.1)⁻¹ ⊗ₜ[R] (1 : S))) =
            (algebraMap S E (sx * sy)) *
              ((algebraMap R L (ux.1 * uy.1))⁻¹ ⊗ₜ[R] (1 : S)) := by
          have htm : ((algebraMap R L ux.1)⁻¹ ⊗ₜ[R] (1 : S)) * ((algebraMap R L uy.1)⁻¹ ⊗ₜ[R] (1 : S)) =
              (algebraMap R L (ux.1 * uy.1))⁻¹ ⊗ₜ[R] (1 : S) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul, mul_inv]
          calc (algebraMap S E sx * ((algebraMap R L ux.1)⁻¹ ⊗ₜ[R] (1 : S))) *
                (algebraMap S E sy * ((algebraMap R L uy.1)⁻¹ ⊗ₜ[R] (1 : S)))
              = (algebraMap S E sx * algebraMap S E sy) *
                (((algebraMap R L ux.1)⁻¹ ⊗ₜ[R] (1 : S)) * ((algebraMap R L uy.1)⁻¹ ⊗ₜ[R] (1 : S))) := by ring
            _ = (algebraMap S E (sx * sy)) *
                ((algebraMap R L (ux.1 * uy.1))⁻¹ ⊗ₜ[R] (1 : S)) := by rw [← map_mul, htm]
        rw [← h1, hxy]
      have hunit_inv : ((algebraMap R L (ux.1 * uy.1))⁻¹ ⊗ₜ[R] (1 : S)) *
          (algebraMap R L (ux.1 * uy.1) ⊗ₜ[R] (1 : S)) = 1 := by
        have hne : algebraMap R L (ux.1 * uy.1) ≠ 0 := by
          rw [map_mul]; exact mul_ne_zero (hRL_ne ux) (hRL_ne uy)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, inv_mul_cancel₀ hne]
        rfl
      have hs0 : algebraMap S E (sx * sy) = 0 := by
        have h2 := congrArg (· * (algebraMap R L (ux.1 * uy.1) ⊗ₜ[R] (1 : S))) hprod
        rw [zero_mul, mul_assoc, hunit_inv, mul_one] at h2
        exact h2
      have hs_S : sx * sy = 0 := hS_E_inj (hs0.trans (map_zero _).symm)
      rcases mul_eq_zero.mp hs_S with hsx | hsy
      · left; rw [hsx, map_zero, zero_mul]
      · right; rw [hsy, map_zero, zero_mul]
    exact NoZeroDivisors.to_isDomain E
  have hE_et : Algebra.Etale L E := {}
  obtain ⟨I, hI_fin, Ai, hAif, _, eE, _⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod L E).mp inferInstance
  have : Finite I := hI_fin
  let : Fintype I := Fintype.ofFinite I
  have hI_sub : Subsingleton I := by
    refine ⟨fun i₀ i₁ => by_contra fun hne => ?_⟩
    let a := eE.symm (Pi.single i₀ (1 : Ai i₀))
    let b := eE.symm (Pi.single i₁ (1 : Ai i₁))
    have hab : a * b = 0 := by
      rw [← map_mul]
      have h0 : Pi.single (M := fun j => Ai j) i₀ (1 : Ai i₀) * Pi.single i₁ (1 : Ai i₁) = 0 := by
        ext j
        by_cases hj0 : j = i₀
        · subst hj0; simp [hne]
        · simp [Pi.single_eq_of_ne hj0]
      rw [h0, map_zero]
    have ha_nz : a ≠ 0 := fun h0 => by
      have := congrArg (fun x => eE x i₀) h0; simp [a] at this
    have hb_nz : b ≠ 0 := fun h0 => by
      have := congrArg (fun x => eE x i₁) h0; simp [b] at this
    exact ha_nz ((mul_eq_zero.mp hab).resolve_right hb_nz)
  have hI_ne : Nonempty I := by
    by_contra hne
    have h0 : (1 : E) = 0 := by
      apply eE.injective; ext i; exact (hne ⟨i⟩).elim
    have h1 : (1 : S) = 0 := hS_E_inj (by rw [map_one, h0, map_zero])
    exact one_ne_zero h1
  obtain ⟨i₀⟩ := hI_ne
  let : Field (Ai i₀) := hAif i₀
  let eE0 : E ≃+* Ai i₀ :=
    { toFun := fun t => eE t i₀
      invFun := fun x => eE.symm (Pi.single i₀ x)
      left_inv := fun t => by
        apply eE.injective; ext i; rw [eE.apply_symm_apply]
        by_cases hi : i = i₀
        · subst hi; simp
        · rw [Subsingleton.elim i i₀]; simp [Pi.single_eq_same]
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [Pi.mul_apply]
      map_add' := fun x y => by simp [Pi.add_apply] }
  let : Field E :=
    (show IsField E from eE0.toMulEquiv.isField
      (IsField.mk ⟨0, 1, zero_ne_one⟩ (fun _ _ => mul_comm _ _) (fun {x} hx => ⟨x⁻¹, mul_inv_cancel₀ hx⟩))).toField
  let : Field (S ⊗[R] L) :=
    (show IsField (S ⊗[R] L) from (Algebra.TensorProduct.comm R S L).toMulEquiv.isField
      (IsField.mk ⟨0, 1, zero_ne_one⟩ (fun _ _ => mul_comm _ _) (fun {x} hx => ⟨x⁻¹, mul_inv_cancel₀ hx⟩))).toField
  let : Field E :=
    (show IsField E from (Algebra.TensorProduct.comm R S L).symm.toMulEquiv.isField
      (IsField.mk ⟨0, 1, zero_ne_one⟩ (fun _ _ => mul_comm _ _) (fun {x} hx => ⟨x⁻¹, mul_inv_cancel₀ hx⟩))).toField
  -- Step 4: `D := S ⊗[R] R_ic` is an integrally closed domain with `IsFractionRing D (S ⊗[R] L)`!
  let D := S ⊗[R] R_ic
  let eRic_alg : R_ic ≃ₐ[R] integralClosure R L :=
    { toRingEquiv := eRic
      commutes' := fun r => Subtype.ext (heRic_R r) }
  let toIC_R : D →ₐ[R] S ⊗[R] integralClosure R L :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] integralClosure R L)
      ((Algebra.TensorProduct.includeRight : integralClosure R L →ₐ[R] S ⊗[R] integralClosure R L).comp eRic_alg.toAlgHom)
      (fun _ _ => mul_comm _ _)
  let ofIC_R : S ⊗[R] integralClosure R L →ₐ[R] D :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] D)
      ((Algebra.TensorProduct.includeRight : R_ic →ₐ[R] D).comp eRic_alg.symm.toAlgHom)
      (fun _ _ => mul_comm _ _)
  have htoIC_R : ∀ (s : S) (r : R_ic), toIC_R (s ⊗ₜ[R] r) = s ⊗ₜ[R] eRic r := fun s r =>
    (Algebra.TensorProduct.lift_tmul
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] integralClosure R L)
      ((Algebra.TensorProduct.includeRight : integralClosure R L →ₐ[R] S ⊗[R] integralClosure R L).comp eRic_alg.toAlgHom)
      (fun _ _ => mul_comm _ _) s r).trans (by
        change s ⊗ₜ[R] (1 : integralClosure R L) * (1 : S) ⊗ₜ[R] eRic r = s ⊗ₜ[R] eRic r
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  have hofIC_R : ∀ (s : S) (r : integralClosure R L), ofIC_R (s ⊗ₜ[R] r) = s ⊗ₜ[R] eRic.symm r := fun s r =>
    (Algebra.TensorProduct.lift_tmul
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] D)
      ((Algebra.TensorProduct.includeRight : R_ic →ₐ[R] D).comp eRic_alg.symm.toAlgHom)
      (fun _ _ => mul_comm _ _) s r).trans (by
        change s ⊗ₜ[R] (1 : R_ic) * (1 : S) ⊗ₜ[R] eRic.symm r = s ⊗ₜ[R] eRic.symm r
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  let eD_ic : D ≃+* S ⊗[R] integralClosure R L :=
    (AlgEquiv.ofAlgHom toIC_R ofIC_R
      (AlgHom.ext fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul s r =>
            change toIC_R (ofIC_R (s ⊗ₜ[R] r)) = s ⊗ₜ[R] r
            rw [hofIC_R, htoIC_R, eRic.apply_symm_apply]
        | add x y ihx ihy => rw [map_add, map_add, ihx, ihy])
      (AlgHom.ext fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul s r =>
            change ofIC_R (toIC_R (s ⊗ₜ[R] r)) = s ⊗ₜ[R] r
            rw [htoIC_R, hofIC_R, eRic.symm_apply_apply]
        | add x y ihx ihy => rw [map_add, map_add, ihx, ihy])).toRingEquiv
  have heD_ic_Ric : ∀ r : R_ic, eD_ic ((1 : S) ⊗ₜ[R] r) = (1 : S) ⊗ₜ[R] eRic r := fun r =>
    htoIC_R 1 r
  let : Algebra S (S ⊗[R] integralClosure R L) := Algebra.TensorProduct.leftAlgebra
  let eSC_ic : D ≃ₐ[S] integralClosure S (S ⊗[R] L) :=
    AlgEquiv.ofBijective
      { toRingHom := (TensorProduct.toIntegralClosure R S L).toRingHom.comp eD_ic.toRingHom
        commutes' := fun s => by
          change TensorProduct.toIntegralClosure R S L (eD_ic (s ⊗ₜ[R] (1 : R_ic))) =
            TensorProduct.toIntegralClosure R S L (s ⊗ₜ[R] (1 : integralClosure R L))
          congr 1
          have hs1 : s ⊗ₜ[R] (1 : R_ic) = algebraMap S D s := rfl
          have hs2 : s ⊗ₜ[R] (1 : integralClosure R L) = algebraMap S (S ⊗[R] integralClosure R L) s := rfl
          rw [hs1, hs2]
          change toIC_R (s ⊗ₜ[R] (1 : R_ic)) = s ⊗ₜ[R] (1 : integralClosure R L)
          rw [htoIC_R, map_one] }
      ((TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := L)).comp eD_ic.bijective)
  let φD : D →+* (S ⊗[R] L) := (integralClosure S (S ⊗[R] L)).val.toRingHom.comp eSC_ic.toRingHom
  have hφD_inj : Function.Injective φD := Subtype.val_injective.comp eSC_ic.injective
  have hφD_S : ∀ s : S, φD (s ⊗ₜ[R] (1 : R_ic)) = s ⊗ₜ[R] (1 : L) := fun s => by
    change (eSC_ic (s ⊗ₜ[R] (1 : R_ic))).1 = s ⊗ₜ[R] (1 : L)
    have hs1 : s ⊗ₜ[R] (1 : R_ic) = algebraMap S D s := rfl
    rw [hs1, eSC_ic.commutes s]
    rfl
  have hφD_Ric : ∀ r : R_ic, φD ((1 : S) ⊗ₜ[R] r) = (1 : S) ⊗ₜ[R] valRic r := fun r => by
    change (TensorProduct.toIntegralClosure R S L (eD_ic ((1 : S) ⊗ₜ[R] r))).1 = (1 : S) ⊗ₜ[R] (eRic r).1
    rw [heD_ic_Ric r]
    rfl
  have hRic_D_inj : Function.Injective (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] D) := by
    let ι := Module.Free.ChooseBasisIndex R S
    let b : Module.Basis ι R S := Module.Free.chooseBasis R S
    have hex_i : ∃ i₀ : ι, b.repr (1 : S) i₀ ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : b.repr (1 : S) = 0 := by ext i; exact h i
      have h1 : (1 : S) = 0 := b.repr.injective (h0.trans (map_zero b.repr).symm)
      exact one_ne_zero h1
    obtain ⟨i₀, hi₀⟩ := hex_i
    let ev : D →ₗ[R] R_ic :=
      (TensorProduct.lid R R_ic).toLinearMap.comp (LinearMap.rTensor R_ic (b.coord i₀))
    intro r₁ r₂ h
    have h1 := congrArg ev h
    have hev_eq : ∀ r : R_ic, ev ((1 : S) ⊗ₜ[R] r) = (b.repr (1 : S) i₀) • r := fun r => by
      dsimp only [ev]
      rw [LinearMap.comp_apply, LinearMap.rTensor_tmul]
      change (TensorProduct.lid R R_ic) ((b.repr (1 : S) i₀) ⊗ₜ[R] r) = _
      rw [TensorProduct.lid_tmul]
    change ev ((1 : S) ⊗ₜ[R] r₁) = ev ((1 : S) ⊗ₜ[R] r₂) at h1
    rw [hev_eq, hev_eq] at h1
    have h2 : valRic ((b.repr (1 : S) i₀) • r₁) = valRic ((b.repr (1 : S) i₀) • r₂) := congrArg valRic h1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul] at h2
    have hne : valRic (algebraMap R R_ic (b.repr (1 : S) i₀)) ≠ 0 := fun h0 =>
      hi₀ (IsFractionRing.injective R L (by rw [← heRic_R]; exact h0.trans (map_zero _).symm))
    exact hvalRic_inj (mul_left_cancel₀ hne h2)
  let : Algebra D (S ⊗[R] L) := φD.toAlgebra
  have htower_SDL : IsScalarTower S D (S ⊗[R] L) :=
    IsScalarTower.of_algebraMap_eq fun s => (hφD_S s).symm
  have hdom_D : IsDomain D := Function.Injective.isDomain φD hφD_inj
  have hLE_ne : ∀ u : nonZeroDivisors R_ic, (1 : S) ⊗ₜ[R] valRic u.1 ≠ 0 := fun u h0 => by
    have h1 : φD (Algebra.TensorProduct.includeRight u.1) = φD (Algebra.TensorProduct.includeRight 0) := by
      change φD ((1 : S) ⊗ₜ[R] u.1) = φD ((1 : S) ⊗ₜ[R] (0 : R_ic))
      rw [hφD_Ric u.1, hφD_Ric (0 : R_ic), show valRic (0 : R_ic) = 0 from map_zero valRic,
        h0, TensorProduct.tmul_zero]
    exact nonZeroDivisors.ne_zero u.2 (hRic_D_inj (hφD_inj h1))
  have hfrac_D : @IsFractionRing D _ (S ⊗[R] L) _ φD.toAlgebra := by
    have hclear_D : ∀ z : S ⊗[R] L, ∃ (d : D) (u : nonZeroDivisors R_ic),
        z = φD d * ((1 : S) ⊗ₜ[R] valRic u.1)⁻¹ := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul s l =>
          obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R_ic) l
          dsimp only at hab
          refine ⟨s ⊗ₜ[R] a, ⟨b, hb⟩, ?_⟩
          have h1 : s ⊗ₜ[R] l = φD (s ⊗ₜ[R] (1 : R_ic)) * ((1 : S) ⊗ₜ[R] l) := by
            rw [hφD_S, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h2 : φD (s ⊗ₜ[R] a) = φD (s ⊗ₜ[R] (1 : R_ic)) * ((1 : S) ⊗ₜ[R] valRic a) := by
            calc φD (s ⊗ₜ[R] a) = φD ((s ⊗ₜ[R] (1 : R_ic)) * ((1 : S) ⊗ₜ[R] a)) := by
                    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              _ = φD (s ⊗ₜ[R] (1 : R_ic)) * φD ((1 : S) ⊗ₜ[R] a) := map_mul _ _ _
              _ = φD (s ⊗ₜ[R] (1 : R_ic)) * ((1 : S) ⊗ₜ[R] valRic a) := by rw [hφD_Ric]
          rw [h1, h2, mul_assoc]
          congr 1
          have hb0 : algebraMap R_ic L b ≠ 0 := fun h0 =>
            nonZeroDivisors.ne_zero hb ((IsFractionRing.injective R_ic L) (h0.trans (map_zero _).symm))
          have hl : l = algebraMap R_ic L a * (algebraMap R_ic L b)⁻¹ := by
            apply mul_right_cancel₀ hb0
            rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]
            simpa [mul_comm] using hab
          rw [hl]
          symm
          apply mul_right_cancel₀ (hLE_ne ⟨b, hb⟩)
          rw [mul_assoc, inv_mul_cancel₀ (hLE_ne ⟨b, hb⟩), mul_one,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          congr 1
          rw [← hl]; exact hab.symm
      | add x y ihx ihy =>
          obtain ⟨dx, ux, rfl⟩ := ihx
          obtain ⟨dy, uy, rfl⟩ := ihy
          refine ⟨dx * ((1 : S) ⊗ₜ[R] uy.1) + dy * ((1 : S) ⊗ₜ[R] ux.1), ux * uy, ?_⟩
          rw [map_add, add_mul]
          have hprod_t : ((1 : S) ⊗ₜ[R] valRic ux.1) * ((1 : S) ⊗ₜ[R] valRic uy.1) =
              (1 : S) ⊗ₜ[R] valRic (ux.1 * uy.1) := by
            rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          have hne_u : (1 : S) ⊗ₜ[R] valRic (ux.1 * uy.1) ≠ 0 :=
            hprod_t ▸ mul_ne_zero (hLE_ne ux) (hLE_ne uy)
          have h1 : φD dx * ((1 : S) ⊗ₜ[R] valRic ux.1)⁻¹ =
              φD (dx * ((1 : S) ⊗ₜ[R] uy.1)) * ((1 : S) ⊗ₜ[R] valRic (ux.1 * uy.1))⁻¹ := by
            have hcancel : ((1 : S) ⊗ₜ[R] valRic uy.1) * ((1 : S) ⊗ₜ[R] valRic (ux.1 * uy.1))⁻¹ =
                ((1 : S) ⊗ₜ[R] valRic ux.1)⁻¹ := by
              apply mul_right_cancel₀ (mul_ne_zero (hLE_ne ux) (hLE_ne uy))
              rw [hprod_t, mul_assoc, inv_mul_cancel₀ hne_u, mul_one, ← hprod_t,
                ← mul_assoc, inv_mul_cancel₀ (hLE_ne ux), one_mul]
            rw [map_mul, hφD_Ric uy.1, mul_assoc, hcancel]
          have h2 : φD dy * ((1 : S) ⊗ₜ[R] valRic uy.1)⁻¹ =
              φD (dy * ((1 : S) ⊗ₜ[R] ux.1)) * ((1 : S) ⊗ₜ[R] valRic (ux.1 * uy.1))⁻¹ := by
            have hcancel : ((1 : S) ⊗ₜ[R] valRic ux.1) * ((1 : S) ⊗ₜ[R] valRic (ux.1 * uy.1))⁻¹ =
                ((1 : S) ⊗ₜ[R] valRic uy.1)⁻¹ := by
              apply mul_right_cancel₀ (mul_ne_zero (hLE_ne ux) (hLE_ne uy))
              rw [hprod_t, mul_assoc, inv_mul_cancel₀ hne_u, mul_one, ← hprod_t,
                mul_comm ((1 : S) ⊗ₜ[R] valRic ux.1), ← mul_assoc, inv_mul_cancel₀ (hLE_ne uy), one_mul]
            rw [map_mul, hφD_Ric ux.1, mul_assoc, hcancel]
          rw [h1, h2]
          rfl
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact isUnit_iff_ne_zero.mpr fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.mp u.2 (hφD_inj (h0.trans (map_zero _).symm))
    · intro z
      obtain ⟨d, u, rfl⟩ := hclear_D z
      have huD : ((1 : S) ⊗ₜ[R] u.1) ∈ nonZeroDivisors D := mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero u.2 (hRic_D_inj (h0.trans (map_zero _).symm))
      refine ⟨⟨d, ⟨(1 : S) ⊗ₜ[R] u.1, huD⟩⟩, ?_⟩
      change (φD d * ((1 : S) ⊗ₜ[R] valRic u.1)⁻¹) * φD ((1 : S) ⊗ₜ[R] u.1) = φD d
      rw [hφD_Ric u.1, mul_assoc, mul_comm ((1 : S) ⊗ₜ[R] valRic u.1)⁻¹,
        mul_inv_cancel₀ (hLE_ne u), mul_one]
    · intro x y hxy
      exact ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact hφD_inj hxy⟩
  have hSD_inj : Function.Injective (algebraMap S D) := fun s₁ s₂ h => by
    have h1 := congrArg φD h
    change φD (s₁ ⊗ₜ[R] (1 : R_ic)) = φD (s₂ ⊗ₜ[R] (1 : R_ic)) at h1
    rw [hφD_S s₁, hφD_S s₂] at h1
    exact hSL_inj h1
  obtain ⟨sR, hsR⟩ := @Module.Finite.fg_top R R_ic _ _ _ ‹Module.Finite R R_ic›
  have hD_fin : Module.Finite S (integralClosure S (S ⊗[R] L)) := by
    have hD_fg : (⊤ : Submodule S D).FG := by
      refine ⟨Finset.univ.image (fun r : sR => ((1 : S) ⊗ₜ[R] r.1)), eq_top_iff.mpr fun d _ => ?_⟩
      induction d using TensorProduct.inductionOn with
      | tmul s r =>
          have hr : r ∈ Submodule.span R (sR : Set R_ic) := by rw [hsR]; exact Submodule.mem_top
          have h1 : (1 : S) ⊗ₜ[R] r ∈ Submodule.span S ((Finset.univ.image (fun r : sR => ((1 : S) ⊗ₜ[R] r.1)) : Finset D) : Set D) := by
            refine Submodule.span_induction (p := fun r _ => (1 : S) ⊗ₜ[R] r ∈
                Submodule.span S ((Finset.univ.image (fun r : sR => ((1 : S) ⊗ₜ[R] r.1)) : Finset D) : Set D))
              (fun r hr => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)))
              (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
              (fun _ _ _ _ h1 h2 => by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h1 h2)
              (fun c x _ h1 => by
                rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                  show c • (1 : S) = algebraMap R S c from by rw [Algebra.smul_def, mul_one]]
                have h_eq : (algebraMap R S c) ⊗ₜ[R] x = algebraMap R S c • ((1 : S) ⊗ₜ[R] x) := by
                  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
                rw [h_eq]
                exact Submodule.smul_mem _ (algebraMap R S c) h1) hr
          have hs : s ⊗ₜ[R] r = s • ((1 : S) ⊗ₜ[R] r) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hs]
          exact Submodule.smul_mem _ s h1
      | add x y ihx ihy => exact Submodule.add_mem _ (ihx Submodule.mem_top) (ihy Submodule.mem_top)
    have hD_mod_fin : Module.Finite S D := ⟨hD_fg⟩
    exact Module.Finite.equiv eSC_ic.toLinearEquiv
  have hic_D : IsIntegrallyClosed D := by
    rw [@isIntegrallyClosed_iff D _ (S ⊗[R] L) _ φD.toAlgebra hfrac_D]
    intro x hx
    obtain ⟨p, hpm, hpe⟩ := hx
    have hx_ic : IsIntegral (integralClosure S (S ⊗[R] L)) x := by
      refine ⟨p.map eSC_ic.toRingHom, hpm.map eSC_ic.toRingHom, ?_⟩
      have hcomp : Polynomial.eval₂ (algebraMap (integralClosure S (S ⊗[R] L)) (S ⊗[R] L)) x (p.map eSC_ic.toRingHom) =
          Polynomial.eval₂ ((algebraMap (integralClosure S (S ⊗[R] L)) (S ⊗[R] L)).comp eSC_ic.toRingHom) x p := by
        rw [← Polynomial.eval₂_map]
      have hcomp_eq : (algebraMap (integralClosure S (S ⊗[R] L)) (S ⊗[R] L)).comp eSC_ic.toRingHom =
          algebraMap D (S ⊗[R] L) := rfl
      rw [hcomp, hcomp_eq]
      exact hpe
    let C_sub := Algebra.adjoin (integralClosure S (S ⊗[R] L)) ({x} : Set (S ⊗[R] L))
    have hC_int : Algebra.IsIntegral (integralClosure S (S ⊗[R] L)) C_sub := by
      have hmem : ∀ z, z ∈ C_sub → IsIntegral (integralClosure S (S ⊗[R] L)) z := by
        intro z hz
        induction hz using Algebra.adjoin_induction with
        | mem w hw => rw [Set.mem_singleton_iff.mp hw]; exact hx_ic
        | algebraMap r => exact isIntegral_algebraMap
        | add _ _ _ _ h1 h2 => exact h1.add h2
        | mul _ _ _ _ h1 h2 => exact h1.mul h2
      exact ⟨fun y => (isIntegral_algHom_iff C_sub.val Subtype.val_injective).mp (hmem y.1 y.2)⟩
    have hC_ft : Algebra.FiniteType (integralClosure S (S ⊗[R] L)) C_sub :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton x)
    have hC_fin : Module.Finite (integralClosure S (S ⊗[R] L)) C_sub :=
      @Algebra.IsIntegral.finite (integralClosure S (S ⊗[R] L)) C_sub _ _ _ hC_int hC_ft
    have hSC_tower : IsScalarTower S (integralClosure S (S ⊗[R] L)) C_sub :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hSC_fin : Module.Finite S C_sub := by
      have : Module.Finite S (integralClosure S (S ⊗[R] L)) := hD_fin
      have : Module.Finite (integralClosure S (S ⊗[R] L)) C_sub := hC_fin
      have : IsScalarTower S (integralClosure S (S ⊗[R] L)) C_sub := hSC_tower
      exact @Module.Finite.trans S (integralClosure S (S ⊗[R] L)) C_sub _ _ _ _ _ _ _ hD_fin hC_fin
    have hSC_int : Algebra.IsIntegral S C_sub := Algebra.IsIntegral.of_finite S C_sub
    have hx_mem : x ∈ C_sub := Algebra.subset_adjoin (Set.mem_singleton x)
    have hx_C : IsIntegral S (⟨x, hx_mem⟩ : C_sub) := hSC_int.isIntegral ⟨x, hx_mem⟩
    obtain ⟨q, hqm, hqe⟩ := hx_C
    have hx_S : x ∈ integralClosure S (S ⊗[R] L) := by
      refine ⟨q, hqm, ?_⟩
      have h1 := congrArg C_sub.val.toRingHom hqe
      rw [map_zero, Polynomial.hom_eval₂] at h1
      exact h1
    refine ⟨eSC_ic.symm ⟨x, hx_S⟩, ?_⟩
    change φD (eSC_ic.symm ⟨x, hx_S⟩) = x
    rw [show φD (eSC_ic.symm ⟨x, hx_S⟩) = (eSC_ic (eSC_ic.symm ⟨x, hx_S⟩)).1 from rfl, eSC_ic.apply_symm_apply]
  have hfrac_S_E : @IsFractionRing S _ (S ⊗[R] L) _ (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] L).toRingHom.toAlgebra := by
    let : Algebra S (S ⊗[R] L) := (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] L).toRingHom.toAlgebra
    have hstep_SL : ∀ (c : R) (t : S), ((algebraMap R S c * t) ⊗ₜ[R] (1 : L)) = t ⊗ₜ[R] (algebraMap R L c) := fun c t => by
      rw [← Algebra.smul_def, TensorProduct.smul_tmul,
        show algebraMap R L c = c • (1 : L) by rw [Algebra.smul_def, mul_one]]
    have hclear_SL : ∀ z : S ⊗[R] L, ∃ (s : S) (u : nonZeroDivisors R),
        z = s ⊗ₜ[R] (1 : L) * ((1 : S) ⊗ₜ[R] (algebraMap R L u.1)⁻¹) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul s l =>
          obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) l
          dsimp only at hab
          refine ⟨algebraMap R S a * s, ⟨b, hb⟩, ?_⟩
          have hb0 : algebraMap R L b ≠ 0 := hRL_ne ⟨b, hb⟩
          have hl : l = algebraMap R L a * (algebraMap R L b)⁻¹ := by
            apply mul_right_cancel₀ hb0
            rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]
            simpa [mul_comm] using hab
          have hsplit : s ⊗ₜ[R] (algebraMap R L a * (algebraMap R L b)⁻¹) =
              (s ⊗ₜ[R] (algebraMap R L a)) * ((1 : S) ⊗ₜ[R] (algebraMap R L b)⁻¹) := by
            symm; rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          rw [hl, hsplit, hstep_SL]
      | add x y ihx ihy =>
          obtain ⟨sx, ux, rfl⟩ := ihx
          obtain ⟨sy, uy, rfl⟩ := ihy
          refine ⟨algebraMap R S uy.1 * sx + algebraMap R S ux.1 * sy, ux * uy, ?_⟩
          rw [TensorProduct.add_tmul, add_mul]
          have h1 : (sx ⊗ₜ[R] (1 : L)) * ((1 : S) ⊗ₜ[R] (algebraMap R L ux.1)⁻¹) =
              ((algebraMap R S uy.1 * sx) ⊗ₜ[R] (1 : L)) * ((1 : S) ⊗ₜ[R] (algebraMap R L (ux.1 * uy.1))⁻¹) := by
            have ha : sx ⊗ₜ[R] (algebraMap R L ux.1)⁻¹ =
                sx ⊗ₜ[R] (algebraMap R L uy.1 * (algebraMap R L (ux.1 * uy.1))⁻¹) := by
              have huxy : algebraMap R L (ux.1 * uy.1) = algebraMap R L ux.1 * algebraMap R L uy.1 :=
                map_mul (algebraMap R L) ux.1 uy.1
              change sx ⊗ₜ[R] (algebraMap R L ux.1)⁻¹ = sx ⊗ₜ[R] (algebraMap R L uy.1 * (algebraMap R L (ux.1 * uy.1))⁻¹)
              rw [huxy, mul_inv, ← mul_assoc,
                mul_comm (algebraMap R L uy.1) (algebraMap R L ux.1)⁻¹,
                mul_assoc, mul_inv_cancel₀ (hRL_ne uy), mul_one]
            rw [hstep_SL uy.1 sx]
            symm; rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← ha]
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h2 : (sy ⊗ₜ[R] (1 : L)) * ((1 : S) ⊗ₜ[R] (algebraMap R L uy.1)⁻¹) =
              ((algebraMap R S ux.1 * sy) ⊗ₜ[R] (1 : L)) * ((1 : S) ⊗ₜ[R] (algebraMap R L (ux.1 * uy.1))⁻¹) := by
            have ha : sy ⊗ₜ[R] (algebraMap R L uy.1)⁻¹ =
                sy ⊗ₜ[R] (algebraMap R L ux.1 * (algebraMap R L (ux.1 * uy.1))⁻¹) := by
              have huxy : algebraMap R L (ux.1 * uy.1) = algebraMap R L ux.1 * algebraMap R L uy.1 :=
                map_mul (algebraMap R L) ux.1 uy.1
              change sy ⊗ₜ[R] (algebraMap R L uy.1)⁻¹ = sy ⊗ₜ[R] (algebraMap R L ux.1 * (algebraMap R L (ux.1 * uy.1))⁻¹)
              rw [huxy, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hRL_ne ux), one_mul]
            rw [hstep_SL ux.1 sy]
            symm; rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← ha]
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [h1, h2]; rfl
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact isUnit_iff_ne_zero.mpr fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.mp u.2 (hSL_inj (h0.trans (map_zero _).symm))
    · intro z
      obtain ⟨s, u, rfl⟩ := hclear_SL z
      refine ⟨⟨s, ⟨algebraMap R S u.1, mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero u.2 (IsFractionRing.injective R L (by
          have h1 := congrArg (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] L) h0
          rw [map_zero] at h1
          change algebraMap R S u.1 ⊗ₜ[R] (1 : L) = 0 at h1
          rw [← mul_one (algebraMap R S u.1), hstep_SL u.1 1] at h1
          have h3 := congrArg (· * ((1 : S) ⊗ₜ[R] (algebraMap R L u.1)⁻¹)) h1
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_inv_cancel₀ (hRL_ne u), zero_mul] at h3
          exact (one_ne_zero h3).elim))⟩⟩, ?_⟩
      change ((s ⊗ₜ[R] (1 : L)) * ((1 : S) ⊗ₜ[R] (algebraMap R L u.1)⁻¹)) *
          (algebraMap R S u.1 ⊗ₜ[R] (1 : L)) = s ⊗ₜ[R] (1 : L)
      have hmul_one : ((1 : S) ⊗ₜ[R] (algebraMap R L u.1)⁻¹) * (algebraMap R S u.1 ⊗ₜ[R] (1 : L)) = 1 := by
        have h1 : (algebraMap R S u.1 ⊗ₜ[R] (1 : L)) = ((1 : S) ⊗ₜ[R] (algebraMap R L u.1)) := by
          simpa using hstep_SL u.1 1
        rw [h1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, inv_mul_cancel₀ (hRL_ne u)]
        rfl
      rw [mul_assoc, hmul_one, mul_one]
    · intro x y hxy
      exact ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact hSL_inj hxy⟩
  exact ⟨IsField.mk ⟨0, 1, zero_ne_one⟩ (fun _ _ => mul_comm _ _) (fun {x} hx => ⟨x⁻¹, mul_inv_cancel₀ hx⟩), hdom_D, hic_D, hRic_D_inj, hSL_inj, hfrac_S_E, φD, hφD_inj, hφD_S, hφD_Ric, hfrac_D⟩

/-- The main Step B + Step C theorem. -/
private lemma baseChange_loc_normal_domain
    {R S R_ic A E : Type}
    [CommRing R] [CommRing S] [Algebra R S]
    [CommRing R_ic] [IsDomain R_ic] [Algebra R R_ic]
    [CommRing A] [IsLocalRing A] [Algebra R A]
    [CommRing E] [IsDomain E]
    [Algebra R_ic A]
    (P_A : Ideal R_ic) (hPA_prime : P_A.IsPrime) [IsLocalization.AtPrime A P_A]
    (eA_Ric : A ≃+* R_ic)
    (heA_alg_eq : ∀ r : R_ic, algebraMap R_ic A r = eA_Ric.symm r)
    (hRRA : ∀ r : R, algebraMap R A r = algebraMap R_ic A (algebraMap R R_ic r))
    [Algebra (S ⊗[R] R_ic) E] (hdom_D : IsDomain (S ⊗[R] R_ic)) [IsFractionRing (S ⊗[R] R_ic) E]
    [IsIntegrallyClosed (S ⊗[R] R_ic)]
    (hRic_D_inj : Function.Injective (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] S ⊗[R] R_ic))
    (M : Submonoid (S ⊗[R] R_ic))
    (hM_def : M = P_A.primeCompl.map (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] S ⊗[R] R_ic))
    (hM_le : M ≤ nonZeroDivisors (S ⊗[R] R_ic))
    (hM_units : ∀ y : M, IsUnit (algebraMap (S ⊗[R] R_ic) E y.1))
    [Algebra (Localization M) E]
    (hlift_DM : ∀ r : S ⊗[R] R_ic, algebraMap (Localization M) E (algebraMap (S ⊗[R] R_ic) (Localization M) r) =
      algebraMap (S ⊗[R] R_ic) E r) :
    ∃ (eT_DM : (A ⊗[R] S) ≃+* Localization M)
      (φT_E : (A ⊗[R] S) →+* E),
      (∀ t : A ⊗[R] S, φT_E t = algebraMap (Localization M) E (eT_DM t)) ∧
      (∀ (a : A) (s : S), φT_E (a ⊗ₜ[R] s) =
        algebraMap (S ⊗[R] R_ic) E (s ⊗ₜ[R] (1 : R_ic)) *
          algebraMap (S ⊗[R] R_ic) E ((1 : S) ⊗ₜ[R] eA_Ric a)) ∧
      @IsFractionRing (A ⊗[R] S) _ E _ φT_E.toAlgebra := by
  classical
  let D := S ⊗[R] R_ic
  let D_M := Localization M
  obtain ⟨_, hic_DM, hfrac_DM⟩ :=
    isIntegrallyClosed_of_isLocalization' (D := D) (E := E) M hM_le hlift_DM
  have : P_A.IsPrime := hPA_prime
  have : IsDomain D := hdom_D
  have : IsScalarTower D D_M E := IsScalarTower.of_algebraMap_eq fun r => (hlift_DM r).symm
  let T_Y := A ⊗[R] S
  have hPA_units : ∀ u : P_A.primeCompl,
      IsUnit (((algebraMap D D_M).comp (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] D).toRingHom) u.1) := fun u =>
    IsLocalization.map_units (M := M) D_M ⟨Algebra.TensorProduct.includeRight u.1, hM_def ▸ ⟨u.1, u.2, rfl⟩⟩
  let gA_DM : A →+* D_M := IsLocalization.lift (M := P_A.primeCompl) (P := D_M) hPA_units
  have hgA_Ric : ∀ r : R_ic, gA_DM (algebraMap R_ic A r) = algebraMap D D_M ((1 : S) ⊗ₜ[R] r) := fun r =>
    IsLocalization.lift_eq (M := P_A.primeCompl) hPA_units r
  let gS_DM : S →+* D_M := (algebraMap D D_M).comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] D).toRingHom
  have hcomm_R_DM : ∀ r : R, gA_DM (algebraMap R A r) = gS_DM (algebraMap R S r) := fun r => by
    rw [hRRA r, hgA_Ric (algebraMap R R_ic r)]
    change algebraMap D D_M ((1 : S) ⊗ₜ[R] (algebraMap R R_ic r)) =
      algebraMap D D_M (algebraMap R S r ⊗ₜ[R] (1 : R_ic))
    congr 1
    calc (1 : S) ⊗ₜ[R] (algebraMap R R_ic r)
        = (1 : S) ⊗ₜ[R] (r • (1 : R_ic)) := by rw [Algebra.smul_def, mul_one]
      _ = r • ((1 : S) ⊗ₜ[R] (1 : R_ic)) := (TensorProduct.smul_tmul r (1 : S) (1 : R_ic)).symm
      _ = (r • (1 : S)) ⊗ₜ[R] (1 : R_ic) := TensorProduct.smul_tmul' r (1 : S) (1 : R_ic)
      _ = (algebraMap R S r) ⊗ₜ[R] (1 : R_ic) := by rw [Algebra.smul_def, mul_one]
  let gA_DM_alg : A →ₐ[R] D_M := { toRingHom := gA_DM, commutes' := hcomm_R_DM }
  let gS_DM_alg : S →ₐ[R] D_M :=
    { toRingHom := gS_DM
      commutes' := fun r => by
        change algebraMap D D_M (algebraMap R S r ⊗ₜ[R] (1 : R_ic)) = algebraMap D D_M (algebraMap R D r)
        rw [Algebra.TensorProduct.algebraMap_apply] }
  have hcomm_AS : ∀ (a : A) (s : S), gA_DM_alg a * gS_DM_alg s = gS_DM_alg s * gA_DM_alg a :=
    fun a s => mul_comm (gA_DM a) (gS_DM s)
  let toDM_alg : T_Y →ₐ[R] D_M := Algebra.TensorProduct.lift gA_DM_alg gS_DM_alg hcomm_AS
  let toDM : T_Y →+* D_M := toDM_alg.toRingHom
  have htoDM_tmul : ∀ (a : A) (s : S), toDM (a ⊗ₜ[R] s) = gA_DM a * gS_DM s := fun a s =>
    Algebra.TensorProduct.lift_tmul gA_DM_alg gS_DM_alg hcomm_AS a s
  let eRic_symm_alg : R_ic →ₐ[R] A :=
    { toRingHom := eA_Ric.symm.toRingHom
      commutes' := fun r => by change eA_Ric.symm (algebraMap R R_ic r) = algebraMap R A r; exact (heA_alg_eq (algebraMap R R_ic r)).symm.trans (hRRA r).symm }
  let fA_TY : R_ic →ₐ[R] A ⊗[R] S :=
    AlgHom.comp (Algebra.TensorProduct.includeLeft (R := R) (A := A) (B := S)) eRic_symm_alg
  let fS_TY : S →ₐ[R] A ⊗[R] S := Algebra.TensorProduct.includeRight (R := R) (A := A) (B := S)
  let fD_TY_alg : D →ₐ[R] A ⊗[R] S := Algebra.TensorProduct.lift fS_TY fA_TY (fun _ _ => Commute.all _ _)
  let fD_TY : D →+* T_Y := fD_TY_alg.toRingHom
  have hfD_TY_tmul : ∀ (s : S) (r : R_ic), fD_TY (s ⊗ₜ[R] r) = eA_Ric.symm r ⊗ₜ[R] s := fun s r =>
    (Algebra.TensorProduct.lift_tmul fS_TY fA_TY (fun _ _ => Commute.all _ _) s r).trans (by
      change (1 : A) ⊗ₜ[R] s * eA_Ric.symm r ⊗ₜ[R] (1 : S) = eA_Ric.symm r ⊗ₜ[R] s
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])
  have hfD_units : ∀ u : M, IsUnit (fD_TY u.1) := fun u => by
    have huM : u.1 ∈ P_A.primeCompl.map (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] D) := hM_def ▸ u.2
    obtain ⟨u₀, hu₀, hu_eq⟩ := huM
    rw [← hu_eq]
    change IsUnit (fD_TY ((1 : S) ⊗ₜ[R] u₀))
    rw [hfD_TY_tmul]
    have hu_unit : IsUnit (eA_Ric.symm u₀) :=
      heA_alg_eq u₀ ▸ IsLocalization.map_units (M := P_A.primeCompl) A ⟨u₀, hu₀⟩
    obtain ⟨ua, hua⟩ := hu_unit
    refine isUnit_iff_exists.mpr ⟨(↑(ua⁻¹) : A) ⊗ₜ[R] (1 : S), ?_, ?_⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← hua, Units.mul_inv]; rfl
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← hua, Units.inv_mul]; rfl
  let toTY : Localization M →+* T_Y :=
    IsLocalization.lift (R := D) (S := Localization M) (M := M) (P := T_Y) hfD_units
  have htoTY_D : ∀ d : D, toTY (algebraMap D (Localization M) d) = fD_TY d := fun d =>
    IsLocalization.lift_eq (M := M) hfD_units d
  have htoTY_Ric : ∀ r : R_ic, toTY (algebraMap D (Localization M) ((1 : S) ⊗ₜ[R] r)) =
      eA_Ric.symm r ⊗ₜ[R] (1 : S) := fun r => by
    rw [htoTY_D, hfD_TY_tmul]
  have htoTY_S : ∀ s : S, toTY (algebraMap D (Localization M) (s ⊗ₜ[R] (1 : R_ic))) =
      (1 : A) ⊗ₜ[R] s := fun s => by
    rw [htoTY_D, hfD_TY_tmul, map_one]
  have hleft_DM : toTY.comp toDM = RingHom.id T_Y := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
        change toTY (toDM (a ⊗ₜ[R] s)) = a ⊗ₜ[R] s
        rw [htoDM_tmul, map_mul]
        have ha : toTY (gA_DM a) = a ⊗ₜ[R] (1 : S) := by
          obtain ⟨⟨r_ic, ⟨u_ic, hu_ic⟩⟩, hspec⟩ := IsLocalization.surj P_A.primeCompl a
          dsimp only at hspec
          have hua : a * algebraMap R_ic A u_ic = algebraMap R_ic A r_ic := hspec
          have h1 := congrArg (fun x => toTY (gA_DM x)) hua
          rw [map_mul, map_mul, hgA_Ric, hgA_Ric, htoTY_Ric, htoTY_Ric] at h1
          have hu_unit : IsUnit (eA_Ric.symm u_ic) :=
            heA_alg_eq u_ic ▸ IsLocalization.map_units (M := P_A.primeCompl) A ⟨u_ic, hu_ic⟩
          obtain ⟨ua, hua'⟩ := hu_unit
          have h1' : eA_Ric.symm u_ic ⊗ₜ[R] (1 : S) * toTY (gA_DM a) =
              eA_Ric.symm u_ic ⊗ₜ[R] (1 : S) * (a ⊗ₜ[R] (1 : S)) := by
            rw [mul_comm (eA_Ric.symm u_ic ⊗ₜ[R] (1 : S)), h1]
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← heA_alg_eq, ← heA_alg_eq, ← hua, mul_comm]
          have h2 := congrArg (· * ((↑(ua⁻¹) : A) ⊗ₜ[R] (1 : S))) h1'
          have h3 : toTY (gA_DM a) = a ⊗ₜ[R] (1 : S) := by
            have hmul_ua : ((↑ua * (↑(ua⁻¹) : A)) ⊗ₜ[R] (1 : S)) = ((↑ua : A) ⊗ₜ[R] (1 : S)) * ((↑(ua⁻¹) : A) ⊗ₜ[R] (1 : S)) := by
              symm; rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            have h3a := congrArg (· * ((↑(ua⁻¹) : A) ⊗ₜ[R] (1 : S))) h1'
            have hcancel : ∀ z : A ⊗[R] S, (↑ua : A) ⊗ₜ[R] (1 : S) * z * ((↑(ua⁻¹) : A) ⊗ₜ[R] (1 : S)) = z := fun z => by
              calc (↑ua : A) ⊗ₜ[R] (1 : S) * z * ((↑(ua⁻¹) : A) ⊗ₜ[R] (1 : S))
                  = (((↑ua : A) ⊗ₜ[R] (1 : S)) * ((↑(ua⁻¹) : A) ⊗ₜ[R] (1 : S))) * z := by ring
                _ = ((↑ua * (↑(ua⁻¹) : A)) ⊗ₜ[R] (1 : S)) * z := by rw [← hmul_ua]
                _ = ((1 : A) ⊗ₜ[R] (1 : S)) * z := by rw [Units.mul_inv ua]
                _ = z := one_mul z
            rw [← hua', hcancel (toTY (gA_DM a)), hcancel (a ⊗ₜ[R] (1 : S))] at h3a
            exact h3a
          rw [h3]
        have hs : toTY (gS_DM s) = (1 : A) ⊗ₜ[R] s := htoTY_S s
        rw [ha, hs, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  have htoDM_D : ∀ d : D, toDM (fD_TY d) = algebraMap D D_M d := by
    intro d
    induction d using TensorProduct.inductionOn with
    | tmul s r_ic =>
        rw [hfD_TY_tmul, htoDM_tmul, ← heA_alg_eq r_ic, hgA_Ric]
        change algebraMap D D_M ((1 : S) ⊗ₜ[R] r_ic) * algebraMap D D_M (s ⊗ₜ[R] (1 : R_ic)) =
          algebraMap D D_M (s ⊗ₜ[R] r_ic)
        rw [← map_mul]
        congr 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  have hright_DM : toDM.comp toTY = RingHom.id D_M := by
    apply RingHom.ext
    intro z
    obtain ⟨⟨d, ⟨u, hu⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    have hspec : IsLocalization.mk' (Localization M) d ⟨u, hu⟩ * algebraMap D D_M u = algebraMap D D_M d := by
      exact IsLocalization.mk'_spec (S := Localization M) d ⟨u, hu⟩
    have huM : u ∈ P_A.primeCompl.map (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] D) := hM_def ▸ hu
    obtain ⟨u₀, hu₀, hu_eq⟩ := huM
    have htoTY_u : toTY (algebraMap D D_M u) = eA_Ric.symm u₀ ⊗ₜ[R] (1 : S) := by
      rw [← hu_eq]; exact htoTY_Ric u₀
    have htoDM_u : toDM (eA_Ric.symm u₀ ⊗ₜ[R] (1 : S)) = algebraMap D D_M u := by
      rw [htoDM_tmul, ← heA_alg_eq u₀, hgA_Ric, map_one, mul_one]
      congr 1
    have hmul1 : toDM (toTY (IsLocalization.mk' (Localization M) d ⟨u, hu⟩)) * algebraMap D D_M u =
        algebraMap D D_M d := by
      rw [← htoDM_u, ← map_mul toDM, ← htoTY_u, ← map_mul toTY, hspec, htoTY_D, htoDM_D]
    obtain ⟨u_dm, hu_dm⟩ := IsLocalization.map_units (M := M) (Localization M) ⟨u, hu⟩
    have hmul2 : toDM (toTY (IsLocalization.mk' (Localization M) d ⟨u, hu⟩)) * (u_dm : D_M) =
        IsLocalization.mk' (Localization M) d ⟨u, hu⟩ * (u_dm : D_M) := by
      rw [hu_dm, hmul1, hspec]
    have h3 := congrArg (· * (↑(u_dm⁻¹) : D_M)) hmul2
    have h4 : toDM (toTY (IsLocalization.mk' (Localization M) d ⟨u, hu⟩)) =
        IsLocalization.mk' (Localization M) d ⟨u, hu⟩ := by
      simpa only [mul_assoc, Units.mul_inv, mul_one] using h3
    exact h4
  let eT_DM : T_Y ≃+* Localization M := RingEquiv.ofRingHom toDM toTY hright_DM hleft_DM
  have : IsDomain T_Y := Function.Injective.isDomain (f := eT_DM.toRingHom) eT_DM.injective
  let liftDM : Localization M →+* E := IsLocalization.lift (R := D) (S := Localization M) (M := M) hM_units
  have hlift_eq : ∀ x : Localization M, liftDM x = algebraMap (Localization M) E x := fun x => by
    obtain ⟨⟨d, ⟨u, hu⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    dsimp only
    have hspec : IsLocalization.mk' (Localization M) d ⟨u, hu⟩ * algebraMap D (Localization M) u =
        algebraMap D (Localization M) d := IsLocalization.mk'_spec (S := Localization M) d ⟨u, hu⟩
    have h1 := congrArg liftDM hspec
    rw [map_mul, IsLocalization.lift_eq (R := D) (S := Localization M) (M := M) hM_units,
      IsLocalization.lift_eq (R := D) (S := Localization M) (M := M) hM_units] at h1
    have h2 : algebraMap (Localization M) E (IsLocalization.mk' (Localization M) d ⟨u, hu⟩) *
        algebraMap D E u = algebraMap D E d := by
      have h3 := congrArg (algebraMap (Localization M) E) hspec
      rw [map_mul, ← IsScalarTower.algebraMap_apply D (Localization M) E u,
          ← IsScalarTower.algebraMap_apply D (Localization M) E d] at h3
      exact h3
    have hu0 : algebraMap D E u ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero (hM_le hu) ((IsFractionRing.injective D E) (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hu0
    rw [h1, h2, IsScalarTower.algebraMap_apply D (Localization M) E d]
  let φT_E : T_Y →+* E := liftDM.comp eT_DM.toRingHom
  have hfrac_TY_E : @IsFractionRing T_Y _ E _ φT_E.toAlgebra := by
    let : Algebra T_Y E := φT_E.toAlgebra
    have hinj_TE : Function.Injective (algebraMap T_Y E) := fun x y hxy => by
      have hxy' : algebraMap D_M E (eT_DM x) = algebraMap D_M E (eT_DM y) := by
        rw [← hlift_eq (eT_DM x), ← hlift_eq (eT_DM y)]
        exact hxy
      exact eT_DM.injective (IsFractionRing.injective D_M E hxy')
    refine ⟨?_, ?_, ?_⟩
    · intro u
      obtain ⟨u_e, hu_e⟩ := IsLocalization.map_units (M := nonZeroDivisors D_M) (S := E)
        (⟨eT_DM u.1, mem_nonZeroDivisors_of_ne_zero fun h0 =>
          nonZeroDivisors.ne_zero u.2 (eT_DM.injective (h0.trans (map_zero _).symm))⟩ : nonZeroDivisors D_M)
      have hu_e' : algebraMap T_Y E u.1 = (u_e : E) := by
        rw [show algebraMap T_Y E u.1 = liftDM (eT_DM u.1) from rfl, hlift_eq (eT_DM u.1)]
        exact hu_e.symm
      rw [hu_e']
      exact isUnit_iff_exists.mpr ⟨↑(u_e⁻¹), Units.mul_inv u_e, Units.inv_mul u_e⟩
    · intro z
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (Localization M)) z
      dsimp only at hz
      have hb_nz : eT_DM.symm b ≠ 0 := fun h0 =>
        nonZeroDivisors.ne_zero hb (by change b = 0; rw [← eT_DM.apply_symm_apply b, h0, map_zero])
      refine ⟨⟨eT_DM.symm a, ⟨eT_DM.symm b, mem_nonZeroDivisors_of_ne_zero hb_nz⟩⟩, ?_⟩
      change z * liftDM (eT_DM (eT_DM.symm b)) = liftDM (eT_DM (eT_DM.symm a))
      rw [eT_DM.apply_symm_apply, eT_DM.apply_symm_apply, hlift_eq, hlift_eq]
      exact hz
    · intro x y hxy
      exact ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact hinj_TE hxy⟩
  refine ⟨eT_DM, φT_E, fun t => hlift_eq (eT_DM t), fun a s => ?_, hfrac_TY_E⟩
  change liftDM (toDM (a ⊗ₜ[R] s)) = _
  rw [htoDM_tmul, map_mul]
  obtain ⟨⟨r_a, ⟨u_a, hu_a⟩⟩, hspec_a⟩ := IsLocalization.surj P_A.primeCompl a
  dsimp only at hspec_a
  have hua_loc : a * algebraMap R_ic A u_a = algebraMap R_ic A r_a := hspec_a
  have hlift_gA : ∀ r : R_ic, liftDM (gA_DM (algebraMap R_ic A r)) = algebraMap D E ((1 : S) ⊗ₜ[R] r) := fun r => by
    rw [hgA_Ric r, IsLocalization.lift_eq (M := M) hM_units]
  have hmul_a : liftDM (gA_DM a) * algebraMap D E ((1 : S) ⊗ₜ[R] u_a) =
      algebraMap D E ((1 : S) ⊗ₜ[R] r_a) := by
    rw [← hlift_gA u_a, ← hlift_gA r_a, ← map_mul, ← map_mul, ← hua_loc]
  have hmul_rhs : algebraMap D E ((1 : S) ⊗ₜ[R] eA_Ric a) * algebraMap D E ((1 : S) ⊗ₜ[R] u_a) =
      algebraMap D E ((1 : S) ⊗ₜ[R] r_a) := by
    rw [← map_mul (algebraMap D E)]
    congr 1
    have h1 : eA_Ric a * u_a = r_a := by
      apply eA_Ric.symm.injective
      rw [map_mul, eA_Ric.symm_apply_apply, ← heA_alg_eq, ← heA_alg_eq]
      exact hua_loc
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, h1]
  have hua_nzd : ((1 : S) ⊗ₜ[R] u_a) ∈ nonZeroDivisors D :=
    mem_nonZeroDivisors_of_ne_zero fun h0 => hu_a (hRic_D_inj (h0.trans (map_zero _).symm) ▸ P_A.zero_mem)
  obtain ⟨u_e, hu_e⟩ := IsLocalization.map_units (M := nonZeroDivisors D) (S := E) ⟨(1 : S) ⊗ₜ[R] u_a, hua_nzd⟩
  have hEq : liftDM (gA_DM a) * (u_e : E) = algebraMap D E ((1 : S) ⊗ₜ[R] eA_Ric a) * (u_e : E) := by
    rw [hu_e, hmul_a, hmul_rhs]
  have hga_eq : liftDM (gA_DM a) = algebraMap D E ((1 : S) ⊗ₜ[R] eA_Ric a) := by
    have h4 := congrArg (· * (↑(u_e⁻¹) : E)) hEq
    simpa only [mul_assoc, Units.mul_inv, mul_one] using h4
  have hgs_eq : liftDM (gS_DM s) = algebraMap D E (s ⊗ₜ[R] (1 : R_ic)) := by
    change liftDM (algebraMap D (Localization M) (s ⊗ₜ[R] (1 : R_ic))) = _
    exact IsLocalization.lift_eq (R := D) (S := Localization M) (M := M) hM_units (s ⊗ₜ[R] (1 : R_ic))
  rw [hgs_eq, hga_eq, mul_comm]

/-- Helper: twisted `RingHom` `(S ⊗[R] M) →+* L` sending `s ⊗ₜ m ↦ algebraMap S L s * ξ_ring m`,
where `M` keeps its original `Algebra R M` while `L` uses the twisted `Algebra R L`. -/
private lemma tensorLiftXi_exists {R S M L : Type} [CommRing R] [CommRing S] [CommRing M] [CommRing L]
    [Algebra R S] [Algebra R M] [Algebra S L]
    (ξ_ring : M →+* L)
    (hRSL : ∀ r : R, algebraMap S L (algebraMap R S r) = ξ_ring (algebraMap R M r)) :
    let : Algebra R L := (ξ_ring.comp (algebraMap R M)).toAlgebra
    ∃ μ : (S ⊗[R] M) →+* L, ∀ (s : S) (m : M), μ (s ⊗ₜ[R] m) = algebraMap S L s * ξ_ring m := by
  let : Algebra R L := (ξ_ring.comp (algebraMap R M)).toAlgebra
  refine ⟨(Algebra.TensorProduct.lift
    { toRingHom := algebraMap S L
      commutes' := fun r => hRSL r }
    { toRingHom := ξ_ring
      commutes' := fun _ => rfl }
    (fun _ _ => Commute.all _ _)).toRingHom, fun s m => ?_⟩
  exact Algebra.TensorProduct.lift_tmul
    { toRingHom := algebraMap S L, commutes' := fun r => hRSL r }
    { toRingHom := ξ_ring, commutes' := fun _ => rfl }
    (fun _ _ => Commute.all _ _) s m

/-- The main Step B + Step C theorem (works for arbitrary finite étale base change `R → S`
with induced field embedding `ξ_ring : L →+* L`, without assuming `R → S` is birational!). -/
private lemma formallyEtale_of_normal_integral_etale_baseChange
    {R S A B L R_ic : Type}
    [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsDomain S]
    [CommRing A] [IsLocalRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsLocalRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Field L]
    [Algebra R L] [IsFractionRing R L]
    [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra.FormallyEtale R S] [Module.Flat R S] [Algebra.EssFiniteType R S]
    [Algebra.IsIntegral R S]
    [Algebra R A] [Algebra.EssFiniteType R A] [Algebra.IsIntegral R A]
    [Algebra S B] [Algebra.IsIntegral S B]
    [CommRing R_ic] [IsDomain R_ic] [Algebra R R_ic]
    (ψA : A →+* L)
    (ψB : B →+* L) (hψB_SB : ∀ s : S, algebraMap S L s = ψB (algebraMap S B s))
    (ξ_ring : L →+* L)
    (hRSL : ∀ r : R, algebraMap S L (algebraMap R S r) = ξ_ring (algebraMap R L r))
    (eA_Ric : A ≃+* R_ic)
    (eRic_L : R_ic ≃+* integralClosure R L)
    (heA_val : ∀ a : A, (eRic_L (eA_Ric a)).1 = ψA a)
    (heA_R : ∀ r : R, (eRic_L (eA_Ric (algebraMap R A r))).1 = algebraMap R L r)
    (heRic_R : ∀ r : R, (eRic_L (algebraMap R R_ic r)).1 = algebraMap R L r)
    (fAB : A →+* B)
    (hfAB_L : ∀ a : A, ψB (fAB a) = ξ_ring (ψA a))
    (hψB_inj : Function.Injective ψB)
    (hcomm : ∀ r : R, algebraMap S B (algebraMap R S r) = fAB (algebraMap R A r)) :
    fAB.FormallyEtale := by
  classical
  let : Algebra A L := ψA.toAlgebra
  let : Algebra B L := ψB.toAlgebra
  let : Algebra R_ic A := eA_Ric.symm.toRingHom.toAlgebra
  let P_A : Ideal R_ic := Ideal.comap eA_Ric.symm.toRingHom (maximalIdeal A)
  have hPA_prime : P_A.IsPrime := Ideal.IsPrime.comap eA_Ric.symm.toRingHom
  have hA_loc : IsLocalization.AtPrime A P_A := by
    refine ⟨fun ⟨u, hu⟩ => ?_, fun a => ?_, fun {x₁ x₂} hx => ?_⟩
    · exact IsLocalRing.notMem_maximalIdeal.mp hu
    · exact ⟨⟨eA_Ric a, ⟨1, by simp⟩⟩, by
        change a * eA_Ric.symm 1 = eA_Ric.symm (eA_Ric a)
        rw [map_one, mul_one, eA_Ric.symm_apply_apply]⟩
    · exact ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact eA_Ric.symm.injective hx⟩
  have hA_fin : Module.Finite R A := moduleFinite_of_essFiniteType_of_isIntegral (R := R) (S := A)
  have hRic_fin : Module.Finite R R_ic := by
    obtain ⟨sA, hsA⟩ := @Module.Finite.fg_top R A _ _ _ hA_fin
    refine ⟨sA.image eA_Ric, eq_top_iff.mpr fun r _ => ?_⟩
    have ha : eA_Ric.symm r ∈ Submodule.span R (sA : Set A) := by rw [hsA]; exact Submodule.mem_top
    have h1 : eA_Ric (eA_Ric.symm r) ∈ Submodule.span R ((sA.image eA_Ric : Finset R_ic) : Set R_ic) := by
      refine Submodule.span_induction (p := fun a _ => eA_Ric a ∈
          Submodule.span R ((sA.image eA_Ric : Finset R_ic) : Set R_ic))
        (fun a ha => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 => by
          rw [Algebra.smul_def, map_mul,
            show eA_Ric (algebraMap R A c) = algebraMap R R_ic c from
              eRic_L.injective (Subtype.ext ((heA_R c).trans (heRic_R c).symm)),
            ← Algebra.smul_def]
          exact Submodule.smul_mem _ c h1) ha
    rwa [eA_Ric.apply_symm_apply] at h1
  obtain ⟨hfield_SL, hdom_D, hic_D, hRic_D_inj, hSL_inj, hfrac_S_E, φD, hφD_inj, hφD_S, hφD_Ric, hfrac_D⟩ :=
    tensor_normal_of_smooth (R := R) (S := S) (L := L) R_ic eRic_L heRic_R
  let : Field (S ⊗[R] L) := hfield_SL.toField
  let D := S ⊗[R] R_ic
  let : Algebra D (S ⊗[R] L) := φD.toAlgebra
  let : IsFractionRing D (S ⊗[R] L) := hfrac_D
  let : Algebra S (S ⊗[R] L) := (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] L).toRingHom.toAlgebra
  let : IsFractionRing S (S ⊗[R] L) := hfrac_S_E
  -- Step 5: Localize `D` at `M := P_A.primeCompl.map includeRight` to get `T_Y := A ⊗[R] S ≃+* Localization M`!
  let M : Submonoid D := P_A.primeCompl.map (Algebra.TensorProduct.includeRight : R_ic →ₐ[R] D)
  have hM_le : M ≤ nonZeroDivisors D := by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      hu (hRic_D_inj (h0.trans (map_zero _).symm) ▸ P_A.zero_mem)
  have hM_units : ∀ y : M, IsUnit (φD y.1) := fun y =>
    (isUnit_iff_ne_zero (G₀ := S ⊗[R] L)).mpr ((map_ne_zero_iff φD hφD_inj).mpr
      (nonZeroDivisors.ne_zero (hM_le y.2)))
  let algDM : Algebra (Localization M) (S ⊗[R] L) :=
    (IsLocalization.lift (R := D) (S := Localization M) (M := M) hM_units).toAlgebra
  let : Algebra (Localization M) (S ⊗[R] L) := algDM
  have hlift_DM : ∀ r : D, @algebraMap (Localization M) (S ⊗[R] L) _ _ algDM (algebraMap D (Localization M) r) =
      algebraMap D (S ⊗[R] L) r := fun r =>
    IsLocalization.lift_eq (R := D) (S := Localization M) (M := M) hM_units r
  have : IsDomain D := hdom_D
  obtain ⟨_, hic_DM, hfrac_DM⟩ :=
    isIntegrallyClosed_of_isLocalization' (D := D) (E := S ⊗[R] L) M hM_le hlift_DM
  have hRRA : ∀ r : R, algebraMap R A r = algebraMap R_ic A (algebraMap R R_ic r) := fun r => by
    apply eA_Ric.injective
    change eA_Ric (algebraMap R A r) = eA_Ric (eA_Ric.symm (algebraMap R R_ic r))
    rw [eA_Ric.apply_symm_apply]
    exact eRic_L.injective (Subtype.ext ((heA_R r).trans (heRic_R r).symm))
  obtain ⟨eT_DM, φT_E, hφT_E_eq, hφT_E_tmul, _⟩ :=
    @baseChange_loc_normal_domain R S R_ic A (S ⊗[R] L) _ _ _ _ _ _ _ _ _ _ _ _
      P_A hPA_prime hA_loc eA_Ric (fun _ => rfl) hRRA
      _ hdom_D hfrac_D hic_D hRic_D_inj M rfl hM_le hM_units _ hlift_DM
  let T_Y := A ⊗[R] S
  have : IsDomain T_Y := Function.Injective.isDomain (f := eT_DM.toRingHom) eT_DM.injective
  -- Step 6: Field isomorphism `eE_L : (S ⊗[R] L) ≃+* L` (`s ⊗ₜ l ↦ algebraMap S L s * ξ_ring l`)!
  obtain ⟨μ_E, hμ_E_tmul⟩ := tensorLiftXi_exists (R := R) (S := S) (M := L) (L := L) ξ_ring hRSL
  have hμ_E_inj : Function.Injective μ_E := μ_E.injective
  have hμ_E_surj : Function.Surjective μ_E := fun l => by
    obtain ⟨⟨s₁, ⟨s₂, hs₂⟩⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors S) l
    dsimp only at hs
    let u₂ : S ⊗[R] L := s₂ ⊗ₜ[R] (1 : L)
    have hu₂_map : μ_E u₂ = algebraMap S L s₂ := by
      dsimp only [u₂]; rw [hμ_E_tmul, map_one, mul_one]
    have hu₂_ne : u₂ ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hs₂ (IsFractionRing.injective S L (by
        rw [← hu₂_map, h0, map_zero, map_zero]))
    refine ⟨(s₁ ⊗ₜ[R] (1 : L)) * u₂⁻¹, ?_⟩
    have hs₂_ne : algebraMap S L s₂ ≠ 0 := fun h0 =>
      hu₂_ne (hμ_E_inj (by rw [hu₂_map, h0, map_zero]))
    have hinv_map : μ_E (u₂⁻¹) = (algebraMap S L s₂)⁻¹ := by
      apply mul_left_cancel₀ hs₂_ne
      rw [← hu₂_map, ← map_mul, mul_inv_cancel₀ hu₂_ne, map_one, hu₂_map, mul_inv_cancel₀ hs₂_ne]
    rw [map_mul, hμ_E_tmul, map_one, mul_one, hinv_map, ← hs, mul_assoc,
      mul_inv_cancel₀ hs₂_ne, mul_one]
  let eE_L : (S ⊗[R] L) ≃+* L := RingEquiv.ofBijective μ_E ⟨hμ_E_inj, hμ_E_surj⟩
  -- Step 7: `η_Y : T_Y →+* B` is bijective, hence `fAB` is formally étale!
  let algRB : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  let : Algebra R B := algRB
  let η_Y_alg : T_Y →ₐ[R] B :=
    Algebra.TensorProduct.lift
      { toRingHom := fAB
        commutes' := fun r => (hcomm r).symm }
      { toRingHom := algebraMap S B
        commutes' := fun _ => rfl }
      (fun _ _ => Commute.all _ _)
  let η_Y : T_Y →+* B := η_Y_alg.toRingHom
  have hη_Y_tmul : ∀ (a : A) (s : S), η_Y (a ⊗ₜ[R] s) = algebraMap S B s * fAB a := fun a s => by
    change η_Y_alg (a ⊗ₜ[R] s) = algebraMap S B s * fAB a
    rw [Algebra.TensorProduct.lift_tmul]
    exact mul_comm _ _
  let φT_L : T_Y →+* L := eE_L.toRingHom.comp φT_E
  have hφT_L_tmul : ∀ (a : A) (s : S), φT_L (a ⊗ₜ[R] s) = algebraMap S L s * ξ_ring (ψA a) := fun a s => by
    change μ_E (φT_E (a ⊗ₜ[R] s)) = _
    rw [hφT_E_tmul a s, map_mul]
    change μ_E (φD (s ⊗ₜ[R] (1 : R_ic))) * μ_E (φD ((1 : S) ⊗ₜ[R] eA_Ric a)) = _
    rw [hφD_S s, hφD_Ric (eA_Ric a), hμ_E_tmul, hμ_E_tmul, map_one, mul_one, map_one, one_mul]
    exact congrArg (fun z => algebraMap S L s * ξ_ring z) (heA_val a)
  have hφT_L_eq : ∀ t : T_Y, φT_L t = ψB (η_Y t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a s =>
        rw [hφT_L_tmul, hη_Y_tmul, map_mul, ← hψB_SB s, hfAB_L a]
    | add x y ihx ihy =>
        rw [map_add, map_add, map_add, ihx, ihy]
  have hφT_L_inj : Function.Injective φT_L := eE_L.injective.comp fun x y hxy => by
    rw [hφT_E_eq, hφT_E_eq] at hxy
    exact eT_DM.injective (IsFractionRing.injective (Localization M) (S ⊗[R] L) hxy)
  have hη_Y_inj : Function.Injective η_Y := fun t₁ t₂ h =>
    hφT_L_inj (by rw [hφT_L_eq, hφT_L_eq, h])
  have hη_Y_surj : Function.Surjective η_Y := by
    intro b
    obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := S) b
    let x : S ⊗[R] L := eE_L.symm (ψB b)
    have hx_eval : Polynomial.eval₂ (algebraMap S (S ⊗[R] L)) x p = 0 := by
      apply eE_L.injective
      rw [map_zero]
      have hcomp : eE_L.toRingHom.comp (algebraMap S (S ⊗[R] L)) = algebraMap S L := by
        ext s
        change μ_E (s ⊗ₜ[R] (1 : L)) = algebraMap S L s
        rw [hμ_E_tmul, map_one, mul_one]
      have h1 : eE_L (Polynomial.eval₂ (algebraMap S (S ⊗[R] L)) x p) =
          Polynomial.eval₂ (eE_L.toRingHom.comp (algebraMap S (S ⊗[R] L))) (eE_L x) p :=
        Polynomial.hom_eval₂ p (algebraMap S (S ⊗[R] L)) eE_L.toRingHom x
      rw [h1, hcomp, eE_L.apply_symm_apply]
      have hpe_L : Polynomial.eval₂ (algebraMap S L) (ψB b) p = 0 := by
        have h2 := congrArg ψB hpe
        rw [map_zero] at h2
        rw [Polynomial.hom_eval₂] at h2
        have hcomp2 : ψB.comp (algebraMap S B) = algebraMap S L := by
          ext s; exact (hψB_SB s).symm
        rwa [hcomp2] at h2
      exact hpe_L
    let gS_TY : S →+* T_Y := Algebra.TensorProduct.includeRight.toRingHom
    let pTY : Polynomial T_Y := p.map gS_TY
    have hpTY_m : pTY.Monic := hpm.map gS_TY
    have hx_eval_TY : Polynomial.eval₂ φT_E x pTY = 0 := by
      dsimp only [pTY]
      rw [Polynomial.eval₂_map]
      have hcomp : φT_E.comp gS_TY = algebraMap S (S ⊗[R] L) := by
        apply RingHom.ext; intro s
        rw [RingHom.comp_apply, show algebraMap S (S ⊗[R] L) s = φD (s ⊗ₜ[R] (1 : R_ic)) from (hφD_S s).symm]
        change φT_E ((1 : A) ⊗ₜ[R] s) = φD (s ⊗ₜ[R] (1 : R_ic))
        rw [hφT_E_tmul, map_one, show (1 : S) ⊗ₜ[R] (1 : R_ic) = (1 : D) from rfl, map_one, mul_one]
        rfl
      rw [hcomp]
      exact hx_eval
    let pDM : Polynomial (Localization M) := pTY.map eT_DM.toRingHom
    have hpDM_m : pDM.Monic := hpTY_m.map eT_DM.toRingHom
    have hx_int_DM : IsIntegral (Localization M) x := by
      refine ⟨pDM, hpDM_m, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (@algebraMap (Localization M) (S ⊗[R] L) _ _ algDM).comp eT_DM.toRingHom = φT_E := by
        apply RingHom.ext; intro t
        exact (hφT_E_eq t).symm
      rw [hcomp]
      exact hx_eval_TY
    obtain ⟨y_loc, hy_loc⟩ :=
      (@isIntegrallyClosed_iff (Localization M) _ (S ⊗[R] L) _ _ hfrac_DM).mp hic_DM hx_int_DM
    refine ⟨eT_DM.symm y_loc, ?_⟩
    apply hψB_inj
    rw [← hφT_L_eq]
    have hy_eq : φT_E (eT_DM.symm y_loc) = x := by
      rw [hφT_E_eq, eT_DM.apply_symm_apply]
      exact hy_loc
    change eE_L (φT_E (eT_DM.symm y_loc)) = ψB b
    rw [hy_eq, eE_L.apply_symm_apply]
  let eTY_B : T_Y ≃+* B := RingEquiv.ofBijective η_Y ⟨hη_Y_inj, hη_Y_surj⟩
  let : Algebra A B := fAB.toAlgebra
  let : Algebra A T_Y := Algebra.TensorProduct.leftAlgebra
  let eTY_B_alg : T_Y ≃ₐ[A] B :=
    { toRingEquiv := eTY_B
      commutes' := fun a => by
        change η_Y (a ⊗ₜ[R] (1 : S)) = fAB a
        rw [hη_Y_tmul, map_one, one_mul] }
  have hAB_fe : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_equiv eTY_B_alg
  exact RingHom.formallyEtale_algebraMap.mp hAB_fe

private lemma isReduced_of_formallyEtale_flat_localDomain
    (R B : Type) [CommRing R] [IsLocalRing R] [IsDomain R]
    [CommRing B] [Algebra R B] [Algebra.FormallyEtale R B] [Module.Flat R B]
    [Algebra.EssFiniteType R B] :
    IsReduced B := by
  let L_R := FractionRing R
  let D := L_R ⊗[R] B
  have hD_ess : Algebra.EssFiniteType L_R D := by
    let : Algebra B D := Algebra.TensorProduct.rightAlgebra
    have hRB : (algebraMap R B).EssFiniteType :=
      RingHom.essFiniteType_algebraMap.mpr inferInstance
    exact RingHom.essFiniteType_algebraMap.mp
      (RingHom.EssFiniteType.isStableUnderBaseChange (R := R) (S := B) (R' := L_R) (S' := D) hRB)
  have hD_fe : Algebra.FormallyEtale L_R D := by
    have hRL_fu : Algebra.FormallyUnramified R L_R :=
      Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors R)
    have hRD_fe : Algebra.FormallyEtale R D :=
      Algebra.FormallyEtale.comp R L_R D
    exact RingHom.formallyEtale_algebraMap.mp (RingHom.FormallyEtale.of_comp
      (RingHom.formallyUnramified_algebraMap.mpr hRL_fu)
      (RingHom.formallyEtale_algebraMap.mpr hRD_fe))
  have hD_red : IsReduced D :=
    Algebra.FormallyUnramified.isReduced_of_field L_R D
  have hinj_B' : ∀ (r : R) (x : B), r • x = 0 → r = 0 ∨ x = 0 := by
    intro r x hrx
    by_cases hr : r = 0
    · left; exact hr
    · right
      let f_r : R →ₗ[R] R :=
        { toFun := fun y => r * y
          map_add' := fun a b => mul_add r a b
          map_smul' := fun a y => by simp [smul_eq_mul]; ring }
      have hf_inj : Function.Injective f_r := fun a b hab => mul_left_cancel₀ hr hab
      have hlt_inj : Function.Injective (LinearMap.lTensor B f_r) :=
        Module.Flat.lTensor_preserves_injective_linearMap f_r hf_inj
      let eR : B ≃ₗ[R] B ⊗[R] R :=
        (Algebra.TensorProduct.rid R R B).symm.toLinearEquiv
      have hcomm : ∀ b : B, LinearMap.lTensor B f_r (eR b) = eR (r • b) := fun b => by
        have h1 : eR b = b ⊗ₜ[R] (1 : R) := rfl
        have h2 : eR (r • b) = (r • b) ⊗ₜ[R] (1 : R) := rfl
        rw [h1, h2, LinearMap.lTensor_tmul]
        change b ⊗ₜ[R] (r * (1 : R)) = (r • b) ⊗ₜ[R] (1 : R)
        rw [mul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      apply eR.injective
      apply hlt_inj
      have h0 : (LinearMap.lTensor B f_r) (eR 0) = eR 0 := by rw [hcomm 0, smul_zero]
      exact (hcomm x).trans ((congrArg eR hrx).trans h0.symm)
  have hB'_D_inj : Function.Injective (Algebra.TensorProduct.includeRight (R := R) (A := L_R) (B := B)).toRingHom := by
    change Function.Injective (fun b : B => (1 : L_R) ⊗ₜ[R] b)
    intro x y hxy
    dsimp only at hxy
    rw [← sub_eq_zero]
    have h0 : (1 : L_R) ⊗ₜ[R] (x - y) = 0 := by
      rw [TensorProduct.tmul_sub, hxy, sub_self]
    by_contra hne
    let φ : R →ₗ[R] B :=
      { toFun := fun r => r • (x - y)
        map_add' := fun a b => add_smul a b (x - y)
        map_smul' := fun a r => by simp [mul_smul] }
    have hφ_inj : Function.Injective φ := fun a b hab => by
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hab
      have hsub : (a - b) • (x - y) = 0 := by rw [sub_smul, hab, sub_self]
      exact sub_eq_zero.mp ((hinj_B' (a - b) (x - y) hsub).resolve_right hne)
    have hlt_inj : Function.Injective (LinearMap.lTensor L_R φ) :=
      Module.Flat.lTensor_preserves_injective_linearMap φ hφ_inj
    have hval : LinearMap.lTensor L_R φ (1 ⊗ₜ[R] (1 : R)) = 0 := by
      rw [LinearMap.lTensor_tmul]
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_smul, h0]
    have h10 : (1 : L_R) ⊗ₜ[R] (1 : R) = 0 :=
      hlt_inj (hval.trans (map_zero _).symm)
    have h1_ne : (1 : L_R) ⊗ₜ[R] (1 : R) ≠ 0 := by
      intro hz
      have h1_eq : Algebra.TensorProduct.rid R L_R L_R ((1 : L_R) ⊗ₜ[R] (1 : R)) =
          Algebra.TensorProduct.rid R L_R L_R 0 :=
        congrArg (Algebra.TensorProduct.rid R L_R L_R) hz
      simp at h1_eq
    exact h1_ne h10
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := R) (A := L_R) (B := B)).toRingHom hB'_D_inj


private lemma weaklyQuasiFiniteAt_of_formallyEtale_loc
    {R B T₀ : Type} [CommRing R] [IsLocalRing R]
    [CommRing B] [IsLocalRing B]
    [CommRing T₀]
    [Algebra R B] [Algebra.FormallyEtale R B] [Algebra.EssFiniteType R B]
    [Algebra R T₀] [Algebra T₀ B] [IsScalarTower R T₀ B]
    (M : Submonoid T₀) [IsLocalization M B]
    (P₀ : Ideal T₀) [P₀.IsPrime]
    (hP₀_def : P₀ = (maximalIdeal B).comap (algebraMap T₀ B))
    (hP₀_under : P₀.under R = maximalIdeal R)
    (hM_le_P₀ : M ≤ P₀.primeCompl) :
    Algebra.WeaklyQuasiFiniteAt R P₀ := by
  classical
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field (maximalIdeal R)
  let J_B : Ideal B := (maximalIdeal R).map (algebraMap R B)
  have hJB_le : J_B ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have hr' : algebraMap T₀ B (algebraMap R T₀ r) ∈ maximalIdeal B := by
      have : (algebraMap R T₀) r ∈ P₀ := by
        change r ∈ P₀.under R
        rw [hP₀_under]; exact hr
      rw [hP₀_def] at this
      exact this
    rwa [← IsScalarTower.algebraMap_apply R T₀ B r] at hr'
  have hJB_ne_top : J_B ≠ ⊤ := fun htop =>
    (IsLocalRing.mem_maximalIdeal (1 : B)).mp (hJB_le (htop ▸ Submodule.mem_top)) isUnit_one
  let B_bar := B ⧸ J_B
  have : Nontrivial B_bar := Ideal.Quotient.nontrivial_iff.mpr hJB_ne_top
  let φ_k_Bbar : k →+* B_bar :=
    Ideal.Quotient.lift (maximalIdeal R) ((Ideal.Quotient.mk J_B).comp (algebraMap R B))
      (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (hP₀_under.symm ▸ hr)))
  let : Algebra k B_bar :=
    { smul := fun c z => φ_k_Bbar c * z
      algebraMap := φ_k_Bbar
      commutes' := fun c z => by dsimp only [φ_k_Bbar]; exact mul_comm (φ_k_Bbar c) z
      smul_def' := fun _ _ => rfl }
  have htower_RkB : IsScalarTower R k B_bar := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hBbar_qf : Algebra.QuasiFinite k B_bar := by
    let ψ_kB_Bbar : (k ⊗[R] B) →ₐ[k] B_bar :=
      Algebra.TensorProduct.lift
        (Algebra.ofId k B_bar)
        { toRingHom := Ideal.Quotient.mk J_B
          commutes' := fun _ => rfl }
        (fun _ _ => Commute.all _ _)
    have hψ_surj : Function.Surjective ψ_kB_Bbar := fun z => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨(1 : k) ⊗ₜ[R] b, ?_⟩
      change (algebraMap k B_bar 1) * Ideal.Quotient.mk J_B b = Ideal.Quotient.mk J_B b
      rw [map_one, one_mul]
    have hK_fin : Module.Finite k (k ⊗[R] B) :=
      Algebra.FormallyUnramified.finite_of_free k (k ⊗[R] B)
    exact Algebra.QuasiFinite.of_surjective_algHom ψ_kB_Bbar hψ_surj
  let A_loc := Localization.AtPrime P₀
  let J_m : Ideal A_loc := (P₀.under R).map (algebraMap R A_loc)
  let F := A_loc ⧸ J_m
  have hJm_le : J_m ≤ maximalIdeal A_loc := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have hr' : algebraMap R T₀ r ∈ P₀ := hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A_loc P₀ (algebraMap R T₀ r)).mpr hr'
  have hJm_ne_top : J_m ≠ ⊤ := fun htop =>
    (IsLocalRing.mem_maximalIdeal (1 : A_loc)).mp (hJm_le (htop ▸ Submodule.mem_top)) isUnit_one
  have : Nontrivial F := Ideal.Quotient.nontrivial_iff.mpr hJm_ne_top
  let g_T₀F_ring : T₀ →+* F := (Ideal.Quotient.mk J_m).comp (algebraMap T₀ A_loc)
  have hM_units_F : ∀ m : M, IsUnit (g_T₀F_ring m) := fun m =>
    (IsLocalization.map_units (M := P₀.primeCompl) A_loc ⟨m.1, hM_le_P₀ m.2⟩).map (Ideal.Quotient.mk J_m)
  let g_BF_ring : B →+* F :=
    IsLocalization.lift (R := T₀) (S := B) (P := F) (M := M) (g := g_T₀F_ring) hM_units_F
  have hg_eq : ∀ x : T₀, g_BF_ring (algebraMap T₀ B x) = g_T₀F_ring x := fun x => by
    dsimp only [g_BF_ring]
    rw [IsLocalization.lift_eq (M := M) hM_units_F]
  have hJB_ker : ∀ b ∈ J_B, g_BF_ring b = 0 := by
    have hle : J_B ≤ RingHom.ker g_BF_ring := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change g_BF_ring (algebraMap R B r) = 0
      have hr' : algebraMap R B r = algebraMap T₀ B (algebraMap R T₀ r) :=
        IsScalarTower.algebraMap_apply R T₀ B r
      rw [hr', hg_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (hP₀_under.symm ▸ hr))
    exact fun b hb => hle hb
  let θ_ring : B_bar →+* F := Ideal.Quotient.lift J_B g_BF_ring hJB_ker
  let φ_k_F : k →+* F :=
    Ideal.Quotient.lift (maximalIdeal R) ((Ideal.Quotient.mk J_m).comp (algebraMap R A_loc))
      (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (hP₀_under.symm ▸ hr)))
  let : Algebra k F :=
    { smul := fun c z => φ_k_F c * z
      algebraMap := φ_k_F
      commutes' := fun c z => by dsimp only [φ_k_F]; exact mul_comm (φ_k_F c) z
      smul_def' := fun _ _ => rfl }
  have htower_RkF : IsScalarTower R k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hθ_ring_comm : ∀ r : R, θ_ring (φ_k_Bbar (Ideal.Quotient.mk (maximalIdeal R) r)) =
      algebraMap R F r := fun r => by
    dsimp only [θ_ring, φ_k_Bbar]
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    have hr' : algebraMap R B r = algebraMap T₀ B (algebraMap R T₀ r) :=
      IsScalarTower.algebraMap_apply R T₀ B r
    rw [hr', hg_eq]
    rfl
  let θ_inv : B_bar →ₐ[k] F :=
    { toRingHom := θ_ring
      commutes' := fun c => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact hθ_ring_comm r }
  have hθ_surj : Function.Surjective θ_inv := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨t, ⟨u, hu⟩⟩, htu⟩ := IsLocalization.surj P₀.primeCompl a
    dsimp only at htu
    have hu_nmax : algebraMap T₀ B u ∉ maximalIdeal B := by
      intro hmem; exact hu (hP₀_def.symm ▸ hmem)
    have hu_unit_B : IsUnit (algebraMap T₀ B u) := IsLocalRing.notMem_maximalIdeal.mp hu_nmax
    obtain ⟨ub, hub⟩ := hu_unit_B
    refine ⟨Ideal.Quotient.mk J_B (algebraMap T₀ B t * (↑ub⁻¹ : B)), ?_⟩
    have hθ_mk : θ_inv (Ideal.Quotient.mk J_B (algebraMap T₀ B t * (↑ub⁻¹ : B))) =
        g_BF_ring (algebraMap T₀ B t * (↑ub⁻¹ : B)) :=
      Ideal.Quotient.lift_mk J_B g_BF_ring hJB_ker
    obtain ⟨uf, huf⟩ := (IsLocalization.map_units (M := P₀.primeCompl) A_loc ⟨u, hu⟩).map (Ideal.Quotient.mk J_m)
    have huf' : g_T₀F_ring u = (↑uf : F) := huf.symm
    have hub_F : g_BF_ring (↑ub : B) = (↑uf : F) := by rw [hub, hg_eq u, huf']
    have hub_inv_F : g_BF_ring (↑ub⁻¹ : B) = (↑uf⁻¹ : F) := by
      have hmul1 : (↑uf : F) * g_BF_ring (↑ub⁻¹ : B) = 1 := by
        rw [← hub_F, ← map_mul, Units.mul_inv, map_one]
      have h3 := congrArg ((↑uf⁻¹ : F) * ·) hmul1
      rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h3
      exact h3
    have hmul : g_BF_ring (algebraMap T₀ B t) = Ideal.Quotient.mk J_m a * (↑uf : F) := by
      rw [hg_eq t]
      change Ideal.Quotient.mk J_m (algebraMap T₀ A_loc t) = Ideal.Quotient.mk J_m a * (↑uf : F)
      rw [← htu, map_mul, huf]
    rw [hθ_mk, map_mul, hub_inv_F, hmul, mul_assoc, Units.mul_inv, mul_one]
  rw [Algebra.weaklyQuasiFiniteAt_iff]
  have : Algebra.QuasiFinite k F :=
    @Algebra.QuasiFinite.of_surjective_algHom k B_bar F _ _ _ _ _ _ θ_inv hθ_surj
  have : Algebra.QuasiFinite R k := inferInstance
  exact Algebra.QuasiFinite.trans (R := R) (S := k) (T := F)

private lemma ker_eq_bot_of_formallyEtale_local_over_maximal
    {R B S : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing B] [IsLocalRing B] [IsDomain B]
    [Algebra R B] [Algebra.FormallyEtale R B] [Algebra.EssFiniteType R B]
    [CommRing S] [IsDomain S]
    (π_B : B →+* S)
    (hmax_comap : (maximalIdeal B).comap (algebraMap R B) = maximalIdeal R)
    (hR_inj : Function.Injective (π_B.comp (algebraMap R B))) :
    Function.Injective π_B := by
  classical
  obtain ⟨T₀, M, hT₀_ft, hM_loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra R B).mp inferInstance
  let P₀ : Ideal T₀ := (maximalIdeal B).comap T₀.val.toRingHom
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap T₀.val.toRingHom
  have hP₀_comap_R : P₀.comap (algebraMap R T₀) = maximalIdeal R := by
    ext r
    change algebraMap R B r ∈ maximalIdeal B ↔ r ∈ maximalIdeal R
    exact Set.ext_iff.mp (congrArg SetLike.coe hmax_comap) r
  have hP₀_under : P₀.under R = maximalIdeal R := hP₀_comap_R
  have hM_le_P₀ : M ≤ P₀.primeCompl := fun m hm hmem =>
    ((IsLocalRing.mem_maximalIdeal _).mp hmem) (IsLocalization.map_units (M := M) B ⟨m, hm⟩)
  have : P₀.IsPrime := hP₀_prime
  have hP₀_wqf : Algebra.WeaklyQuasiFiniteAt R P₀ :=
    weaklyQuasiFiniteAt_of_formallyEtale_loc (R := R) (B := B) (T₀ := T₀) M P₀ rfl hP₀_under hM_le_P₀
  obtain ⟨S', hS'_fg, r, hr_nP₀, hr_bij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) (S := T₀) P₀
  have hS'_fin : Module.Finite R S' := ⟨(Submodule.fg_top S'.toSubmodule).mpr hS'_fg⟩
  have hmul_mem : ∀ x : T₀, ∃ m : ℕ, r.1 ^ m * x ∈ S' := fun x => by
    obtain ⟨s, m, hsm⟩ := (Localization.awayMap_surjective_iff (f := S'.val.toRingHom) (r := r)).mp hr_bij.2 x
    refine ⟨m, ?_⟩
    change S'.val.toRingHom r ^ m * x ∈ S'
    rw [← hsm]
    exact s.2
  let P_S' : Ideal S' := (maximalIdeal B).comap ((algebraMap T₀ B).comp S'.val.toRingHom)
  have hPS'_prime : P_S'.IsPrime := Ideal.IsPrime.comap ((algebraMap T₀ B).comp S'.val.toRingHom)
  have hPS'_comap_R : P_S'.comap (algebraMap R S') = maximalIdeal R := by
    ext x
    change algebraMap R T₀ x ∈ P₀ ↔ x ∈ maximalIdeal R
    exact Set.ext_iff.mp (congrArg SetLike.coe hP₀_comap_R) x
  let : Algebra S' B := ((algebraMap T₀ B).comp S'.val.toRingHom).toAlgebra
  have htower_RS'B : IsScalarTower R S' B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hB_loc_S' : IsLocalization.AtPrime B P_S' := by
    have hM_nzd : M ≤ nonZeroDivisors T₀ := fun m hm => by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hu : IsUnit (algebraMap T₀ B m) := IsLocalization.map_units (M := M) B ⟨m, hm⟩
      have h1 : algebraMap T₀ B m = 0 := by rw [h0, map_zero]
      exact hu.ne_zero h1
    have hinj_T₀B : Function.Injective (algebraMap T₀ B) :=
      IsLocalization.injective (S := B) hM_nzd
    refine ⟨fun ⟨u, hu⟩ => ?_, fun z => ?_, fun {x₁ x₂} h12 => ?_⟩
    · exact IsLocalRing.notMem_maximalIdeal.mp hu
    · obtain ⟨⟨x, ⟨v, hv⟩⟩, hxv⟩ := IsLocalization.surj M z
      dsimp only at hxv
      obtain ⟨m, hm⟩ := hmul_mem v
      obtain ⟨n, hn⟩ := hmul_mem x
      let a₁ : S' := ⟨r.1 ^ m * v, hm⟩
      let a₂ : S' := ⟨r.1 ^ n, pow_mem r.2 n⟩
      let b₁ : S' := ⟨r.1 ^ n * x, hn⟩
      let b₂ : S' := ⟨r.1 ^ m, pow_mem r.2 m⟩
      have ha₁_val : S'.val a₁ = r.1 ^ m * v := rfl
      have ha₂_val : S'.val a₂ = r.1 ^ n := rfl
      have hb₁_val : S'.val b₁ = r.1 ^ n * x := rfl
      have hb₂_val : S'.val b₂ = r.1 ^ m := rfl
      have hprod_eq : algebraMap T₀ B (S'.val (a₁ * a₂)) =
          algebraMap T₀ B (r.1 ^ (m + n)) * algebraMap T₀ B v := by
        rw [map_mul S'.val, map_mul, ha₁_val, ha₂_val]
        have heq : (r.1 : T₀) ^ m * v * (r.1 : T₀) ^ n = (r.1 : T₀) ^ (m + n) * v := by
          have hinj_T₀ : Function.Injective T₀.val.toRingHom := Subtype.val_injective
          apply hinj_T₀
          simp only [map_mul, map_pow]
          ring
        rw [← map_mul, heq, map_mul]
      have hprod_eq2 : algebraMap T₀ B (S'.val (b₁ * b₂)) =
          algebraMap T₀ B (r.1 ^ (m + n)) * algebraMap T₀ B x := by
        rw [map_mul S'.val, map_mul, hb₁_val, hb₂_val]
        have heq : (r.1 : T₀) ^ n * x * (r.1 : T₀) ^ m = (r.1 : T₀) ^ (m + n) * x := by
          have hinj_T₀ : Function.Injective T₀.val.toRingHom := Subtype.val_injective
          apply hinj_T₀
          simp only [map_mul, map_pow]
          ring
        rw [← map_mul, heq, map_mul]
      have hs_nP : a₁ * a₂ ∈ P_S'.primeCompl := by
        change algebraMap T₀ B (S'.val (a₁ * a₂)) ∉ maximalIdeal B
        rw [hprod_eq]
        have hv_u : IsUnit (algebraMap T₀ B v) := IsLocalization.map_units (M := M) B ⟨v, hv⟩
        have hr_u : IsUnit (algebraMap T₀ B (r.1 ^ (m + n))) :=
          (IsLocalRing.notMem_maximalIdeal.mp hr_nP₀).pow (m + n)
        exact IsLocalRing.notMem_maximalIdeal.mpr (hr_u.mul hv_u)
      refine ⟨⟨b₁ * b₂, ⟨a₁ * a₂, hs_nP⟩⟩, ?_⟩
      have hgoal : z * algebraMap T₀ B (S'.val (a₁ * a₂)) = algebraMap T₀ B (S'.val (b₁ * b₂)) := by
        rw [hprod_eq, hprod_eq2, ← mul_assoc, mul_comm z (algebraMap T₀ B (r.1 ^ (m + n))), mul_assoc, hxv]
      exact hgoal
    · refine ⟨1, ?_⟩
      rw [OneMemClass.coe_one, one_mul, one_mul]
      have hinj_S' : Function.Injective S'.val.toRingHom := Subtype.val_injective
      exact hinj_S' (hinj_T₀B h12)
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro z hz
  have hS'_dom : IsDomain S' := by
    have hM_nzd : M ≤ nonZeroDivisors T₀ := fun m hm => by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hu : IsUnit (algebraMap T₀ B m) := IsLocalization.map_units (M := M) B ⟨m, hm⟩
      have h1 : algebraMap T₀ B m = 0 := by rw [h0, map_zero]
      exact hu.ne_zero h1
    have hinj_T₀B : Function.Injective (algebraMap T₀ B) :=
      IsLocalization.injective (S := B) hM_nzd
    have hinj_S' : Function.Injective S'.val.toRingHom := Subtype.val_injective
    have hinj_S'B : Function.Injective (algebraMap S' B) := hinj_T₀B.comp hinj_S'
    have h01 : (0 : S') ≠ 1 := fun h =>
      zero_ne_one (hinj_S'B ((map_zero (algebraMap S' B)).symm.trans
        ((congrArg (algebraMap S' B) h).trans (map_one (algebraMap S' B)))))
    have : Nontrivial S' := ⟨⟨0, 1, h01⟩⟩
    have : NoZeroDivisors S' :=
      ⟨fun {x y} hxy => by
        by_cases hx : x = 0
        · exact Or.inl hx
        · right
          apply hinj_S'B
          rw [map_zero]
          have hmul0 : algebraMap S' B x * algebraMap S' B y = 0 := by
            rw [← map_mul, hxy, map_zero]
          exact (mul_eq_zero.mp hmul0).resolve_left
            (fun h0 => hx (hinj_S'B (h0.trans (map_zero _).symm)))⟩
    exact NoZeroDivisors.to_isDomain S'
  have : IsDomain S' := hS'_dom
  have : Algebra.IsIntegral R S' := Algebra.IsIntegral.of_finite R S'
  let Q_S' : Ideal S' := (RingHom.ker π_B).comap (algebraMap S' B)
  have : (RingHom.ker π_B).IsPrime := RingHom.ker_isPrime π_B
  have : Q_S'.IsPrime := Ideal.IsPrime.comap (algebraMap S' B)
  have hQ_under : Q_S'.under R = ⊥ := by
    ext x
    simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro hx
      exact hR_inj (hx.trans (map_zero _).symm)
    · intro hx
      change π_B (algebraMap R B x) = 0
      rw [hx, map_zero, map_zero]
  have hQ_bot : Q_S' = ⊥ := Ideal.eq_bot_of_under_eq_bot hQ_under
  have : IsLocalization.AtPrime B P_S' := hB_loc_S'
  obtain ⟨⟨s, ⟨u, hu⟩⟩, hsu⟩ := IsLocalization.surj P_S'.primeCompl z
  dsimp only at hsu
  have hz0 : π_B z = 0 := RingHom.mem_ker.mp hz
  have hs_zero : π_B (algebraMap S' B s) = 0 := by
    rw [← hsu, map_mul, hz0, zero_mul]
  have hs_Q : s ∈ Q_S' := hs_zero
  rw [hQ_bot, Ideal.mem_bot] at hs_Q
  have hzu0 : z * algebraMap S' B u = 0 := by rw [hsu, hs_Q, map_zero]
  have hu_unit : IsUnit (algebraMap S' B u) := IsLocalization.map_units (M := P_S'.primeCompl) B ⟨u, hu⟩
  exact hu_unit.mul_left_eq_zero.mp hzu0

private lemma formallyEtale_flat_of_ringEquiv
    {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    let : Algebra A B := e.toRingHom.toAlgebra
    Algebra.FormallyEtale A B ∧ Module.Flat A B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let e_alg : A ≃ₐ[A] B := { toRingEquiv := e, commutes' := fun _ => rfl }
  exact ⟨Algebra.FormallyEtale.of_equiv e_alg, Module.Flat.of_linearEquiv e_alg.symm.toLinearEquiv⟩

private lemma formallyEtale_flat_of_stalk_quotient_baseChange
    {A_x B_x A_q' R S : Type}
    [CommRing A_x] [IsLocalRing A_x] [IsNoetherianRing A_x]
    [CommRing B_x] [IsLocalRing B_x] [IsNoetherianRing B_x]
    [CommRing A_q'] [IsLocalRing A_q'] [IsNoetherianRing A_q']
    [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsLocalRing S] [IsDomain S]
    (faAB : A_x →+* B_x) [IsLocalHom faAB]
    (hfaAB_fe : faAB.FormallyEtale)
    (hfaAB_eft : faAB.EssFiniteType)
    (eA' : A_x ≃+* A_q')
    (iA_surj : A_q' →+* R) (hiA_surj : Function.Surjective iA_surj)
    (iB_surj : B_x →+* S) (hiB_surj : Function.Surjective iB_surj)
    (fRS : R →+* S) [IsLocalHom fRS] (hfRS_inj : Function.Injective fRS)
    (hcomm : ∀ a : A_q', iB_surj (faAB (eA'.symm a)) = fRS (iA_surj a)) :
    let : Algebra R S := fRS.toAlgebra
    Algebra.FormallyEtale R S ∧ Module.Flat R S := by
  let : Algebra R S := fRS.toAlgebra
  let : Algebra A_x B_x := faAB.toAlgebra
  have : Algebra.FormallyEtale A_x B_x := RingHom.formallyEtale_algebraMap.mpr hfaAB_fe
  have : Algebra.EssFiniteType A_x B_x := RingHom.essFiniteType_algebraMap.mp hfaAB_eft
  have hAB_flat : Module.Flat A_x B_x := flat_of_formallyEtale_of_essFiniteType (R := A_x) (S := B_x)
  let I_A : Ideal A_q' := RingHom.ker iA_surj
  let I_B : Ideal B_x := RingHom.ker iB_surj
  let R_loc := A_q' ⧸ I_A
  let eR_q : R ≃+* R_loc := (RingHom.quotientKerEquivOfSurjective hiA_surj).symm
  let eS_q : S ≃+* B_x ⧸ I_B := (RingHom.quotientKerEquivOfSurjective hiB_surj).symm
  have hRloc_reg : IsRegularLocalRing R_loc := IsRegularLocalRing.of_ringEquiv eR_q
  have : IsLocalRing R_loc := hRloc_reg.toIsLocalRing
  have : Nontrivial R_loc := inferInstance
  have : IsDomain R_loc := IsRegularLocalRing.isDomain R_loc
  let faAq' : A_q' →+* B_x := faAB.comp eA'.symm.toRingHom
  let : Algebra A_q' B_x := faAq'.toAlgebra
  have hAq'B_ess : Algebra.EssFiniteType A_q' B_x :=
    RingHom.essFiniteType_algebraMap.mp
      (RingHom.EssFiniteType.comp
        (RingHom.FiniteType.of_surjective eA'.symm.toRingHom eA'.symm.surjective).essFiniteType
        hfaAB_eft)
  have hAq'B_fe : Algebra.FormallyEtale A_q' B_x := by
    let : Algebra A_q' A_x := eA'.symm.toRingHom.toAlgebra
    let eA'_symm_alg : A_q' ≃ₐ[A_q'] A_x := { toRingEquiv := eA'.symm, commutes' := fun _ => rfl }
    have h1 : eA'.symm.toRingHom.FormallyEtale :=
      RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_equiv eA'_symm_alg)
    exact RingHom.formallyEtale_algebraMap.mp (RingHom.FormallyEtale.comp h1 hfaAB_fe)
  let T_loc := R_loc ⊗[A_q'] B_x
  let : Algebra R_loc T_loc := Algebra.TensorProduct.leftAlgebra
  have hTloc_fe : Algebra.FormallyEtale R_loc T_loc := inferInstance
  have hTloc_flat : Module.Flat R_loc T_loc := by
    have hAq'B_flat : Module.Flat A_q' B_x :=
      RingHom.flat_algebraMap_iff.mp
        (RingHom.Flat.comp (RingHom.Flat.of_bijective eA'.symm.bijective)
          (RingHom.flat_algebraMap_iff.mpr hAB_flat))
    exact inferInstance
  let fRloc_S : R_loc →+* S := fRS.comp eR_q.symm.toRingHom
  let algAq'_S : Algebra A_q' S := (fRloc_S.comp (Ideal.Quotient.mk I_A)).toAlgebra
  let : Algebra A_q' S := algAq'_S
  let gS0_alg : T_loc →ₐ[A_q'] S :=
    Algebra.TensorProduct.lift
      { toRingHom := fRloc_S, commutes' := fun _ => rfl }
      { toRingHom := eS_q.symm.toRingHom.comp (Ideal.Quotient.mk I_B), commutes' := fun a => by
          change eS_q.symm (Ideal.Quotient.mk I_B (faAB (eA'.symm a))) =
            fRloc_S (Ideal.Quotient.mk I_A a)
          apply eS_q.injective
          rw [eS_q.apply_symm_apply]
          have hL : Ideal.Quotient.mk I_B (faAB (eA'.symm a)) =
              eS_q (iB_surj (faAB (eA'.symm a))) :=
            ((RingHom.quotientKerEquivOfSurjective hiB_surj).symm_apply_apply
              (Ideal.Quotient.mk I_B (faAB (eA'.symm a)))).symm
          rw [hL, hcomm a]
          have h1 : eR_q.symm (Ideal.Quotient.mk I_A a) = iA_surj a := rfl
          change eS_q (fRS (iA_surj a)) = eS_q (fRS (eR_q.symm (Ideal.Quotient.mk I_A a)))
          rw [h1] }
      (fun _ _ => mul_comm _ _)
  let gS0 : T_loc →+* S := gS0_alg.toRingHom
  have hgS0_tmul : ∀ (r : R_loc) (b : B_x),
      gS0 (r ⊗ₜ[A_q'] b) = fRloc_S r * eS_q.symm (Ideal.Quotient.mk I_B b) := fun r b =>
    Algebra.TensorProduct.lift_tmul _ _ _ r b
  have hgS0_alg : ∀ (r : R_loc), gS0 (algebraMap R_loc T_loc r) = fRS (eR_q.symm r) := fun r => by
    change gS0 (r ⊗ₜ[A_q'] (1 : B_x)) = fRS (eR_q.symm r)
    rw [hgS0_tmul r 1, map_one, map_one, mul_one]
    rfl
  have hgS0_B : ∀ (b : B_x), gS0 (1 ⊗ₜ[A_q'] b) = eS_q.symm (Ideal.Quotient.mk I_B b) := fun b => by
    rw [hgS0_tmul 1 b, map_one, one_mul]
  let P_T : Ideal T_loc := Ideal.comap gS0 (maximalIdeal S)
  have hPT_prime : P_T.IsPrime := Ideal.IsPrime.comap gS0
  let B' := Localization.AtPrime P_T
  let : CommRing B' := OreLocalization.instCommRing
  have hRloc_B'_fe : Algebra.FormallyEtale R_loc B' := by
    have : Algebra.FormallyEtale T_loc B' := Algebra.FormallyEtale.of_isLocalization P_T.primeCompl
    exact Algebra.FormallyEtale.comp R_loc T_loc B'
  have hRloc_B'_flat : Module.Flat R_loc B' := Module.Flat.trans R_loc T_loc B'
  have hB'_ess : Algebra.EssFiniteType R_loc B' := by
    let : Algebra B_x T_loc := Algebra.TensorProduct.rightAlgebra
    have hAqBx : (algebraMap A_q' B_x).EssFiniteType :=
      RingHom.essFiniteType_algebraMap.mpr inferInstance
    have h1 : Algebra.EssFiniteType R_loc T_loc :=
      RingHom.essFiniteType_algebraMap.mp
        (RingHom.EssFiniteType.isStableUnderBaseChange (R := A_q') (S := B_x) (R' := R_loc) (S' := T_loc) hAqBx)
    have : Algebra.EssFiniteType T_loc B' := Algebra.EssFiniteType.of_isLocalization B' P_T.primeCompl
    exact Algebra.EssFiniteType.comp R_loc T_loc B'
  have hB'_max_comap : (maximalIdeal B').comap (algebraMap R_loc B') = maximalIdeal R_loc := by
    ext r
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R_loc T_loc B' r,
      IsLocalization.AtPrime.to_map_mem_maximal_iff B' P_T]
    change gS0 (algebraMap R_loc T_loc r) ∈ maximalIdeal S ↔ r ∈ maximalIdeal R_loc
    rw [hgS0_alg r]
    constructor
    · intro hr
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        ((IsLocalRing.mem_maximalIdeal _).mp hr) (hu.map (fRS.comp eR_q.symm.toRingHom))
    · intro hr
      exact (IsLocalRing.mem_maximalIdeal (fRS (eR_q.symm r))).mpr (by
        rw [mem_nonunits_iff]
        intro hu
        have hu_er : IsUnit (eR_q.symm r) :=
          (inferInstance : IsLocalHom fRS).map_nonunit (eR_q.symm r) hu
        have hu_r : IsUnit r := by
          obtain ⟨u, hu_eq⟩ := hu_er
          exact isUnit_iff_exists_inv.mpr ⟨eR_q (↑u⁻¹ : Rˣ), by
            apply eR_q.symm.injective
            rw [map_mul, map_one, ← hu_eq, eR_q.symm_apply_apply, Units.mul_inv]⟩
        exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal r).mp hr) hu_r)
  have : IsLocalHom (algebraMap R_loc B') := by
    refine ⟨fun a ha => ?_⟩
    have hnot : algebraMap R_loc B' a ∉ maximalIdeal B' :=
      IsLocalRing.notMem_maximalIdeal.mpr ha
    have ha_not : a ∉ maximalIdeal R_loc := by
      intro hmem
      have : a ∈ (maximalIdeal B').comap (algebraMap R_loc B') := by
        rwa [hB'_max_comap]
      exact hnot this
    exact IsLocalRing.notMem_maximalIdeal.mp ha_not
  have hB'_reg : IsRegularLocalRing B' :=
    (RingHom.formallyEtale_algebraMap.mpr hRloc_B'_fe).formallySmooth.regular
      (RingHom.essFiniteType_algebraMap.mpr hB'_ess)
  have : IsDomain B' := IsRegularLocalRing.isDomain B'
  have : Nontrivial (B_x ⧸ I_B) :=
    ⟨⟨0, 1, fun h => zero_ne_one (eS_q.injective (by rw [map_zero, map_one]; exact h))⟩⟩
  have : IsLocalRing (B_x ⧸ I_B) :=
    IsLocalRing.of_surjective' (R := S) (S := B_x ⧸ I_B) eS_q.toRingHom eS_q.surjective
  have : IsDomain (B_x ⧸ I_B) := by
    have h01 : (0 : B_x ⧸ I_B) ≠ 1 := fun h =>
      zero_ne_one (eS_q.injective (by rw [map_zero, map_one]; exact h))
    have : Nontrivial (B_x ⧸ I_B) := ⟨⟨0, 1, h01⟩⟩
    have : NoZeroDivisors (B_x ⧸ I_B) := ⟨fun {x y} hxy => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        by_contra hy
        apply hx
        exact eS_q.symm.injective (a₁ := x) (a₂ := 0) (by
          rw [map_zero]
          have hmul : eS_q.symm x * eS_q.symm y = 0 := by rw [← map_mul, hxy, map_zero]
          exact (mul_eq_zero.mp hmul).resolve_right (fun h0 => hy (eS_q.symm.injective (a₁ := y) (a₂ := 0) (h0.trans (map_zero _).symm))))⟩
    exact NoZeroDivisors.to_isDomain (B_x ⧸ I_B)
  let fRloc_IB : R_loc →+* B_x ⧸ I_B := eS_q.toRingHom.comp fRloc_S
  let : Algebra R_loc (B_x ⧸ I_B) := fRloc_IB.toAlgebra
  let π_T_alg : T_loc →ₐ[A_q'] B_x ⧸ I_B :=
    Algebra.TensorProduct.lift
      { toRingHom := fRloc_IB, commutes' := fun a => by
          change fRloc_IB (Ideal.Quotient.mk I_A a) = Ideal.Quotient.mk I_B (faAB (eA'.symm a))
          have hB : Ideal.Quotient.mk I_B (faAB (eA'.symm a)) = eS_q (iB_surj (faAB (eA'.symm a))) :=
            ((RingHom.quotientKerEquivOfSurjective hiB_surj).symm_apply_apply _).symm
          rw [hB]
          have h1 : eR_q.symm (Ideal.Quotient.mk I_A a) = iA_surj a := rfl
          change eS_q (fRS (eR_q.symm (Ideal.Quotient.mk I_A a))) = eS_q (iB_surj (faAB (eA'.symm a)))
          rw [h1, hcomm a] }
      { toRingHom := Ideal.Quotient.mk I_B, commutes' := fun a => by
          change Ideal.Quotient.mk I_B (faAB (eA'.symm a)) = Ideal.Quotient.mk I_B (faAq' a)
          rfl }
      (fun _ _ => mul_comm _ _)
  let π_T : T_loc →+* B_x ⧸ I_B := π_T_alg.toRingHom
  have hπ_T_eq_gS0 : eS_q.symm.toRingHom.comp π_T = gS0 := by
    apply RingHom.ext
    intro z
    refine TensorProduct.inductionOn (motive := fun z =>
      (eS_q.symm.toRingHom.comp π_T) z = gS0 z) z ?_ ?_
    · intro r b
      have hmul : (r ⊗ₜ[A_q'] b : T_loc) = (r ⊗ₜ[A_q'] (1 : B_x)) * ((1 : R_loc) ⊗ₜ[A_q'] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hmul, map_mul, map_mul]
      have hpart1 : eS_q.symm (π_T (r ⊗ₜ[A_q'] (1 : B_x))) = gS0 (r ⊗ₜ[A_q'] (1 : B_x)) := by
        change eS_q.symm (π_T (algebraMap R_loc T_loc r)) = gS0 (algebraMap R_loc T_loc r)
        rw [hgS0_alg r]
        change eS_q.symm (fRloc_IB r * 1) = fRS (eR_q.symm r)
        rw [mul_one]
        exact eS_q.symm_apply_apply _
      have hpart2 : eS_q.symm (π_T ((1 : R_loc) ⊗ₜ[A_q'] b)) = gS0 ((1 : R_loc) ⊗ₜ[A_q'] b) := by
        rw [hgS0_B b]
        change eS_q.symm (fRloc_IB 1 * Ideal.Quotient.mk I_B b) =
          eS_q.symm (Ideal.Quotient.mk I_B b)
        rw [map_one, one_mul]
      exact congrArg₂ (· * ·) hpart1 hpart2
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
  have hPT_comap_π : Ideal.comap π_T (maximalIdeal (B_x ⧸ I_B)) = P_T := by
    ext x
    change π_T x ∈ maximalIdeal (B_x ⧸ I_B) ↔ gS0 x ∈ maximalIdeal S
    have hgx : gS0 x = eS_q.symm (π_T x) :=
      (congrArg (fun f : T_loc →+* S => f x) hπ_T_eq_gS0).symm
    constructor
    · intro hx
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu => by
        have hu' : IsUnit (eS_q (gS0 x)) := hu.map eS_q.toRingHom
        rw [hgx, eS_q.apply_symm_apply] at hu'
        exact ((IsLocalRing.mem_maximalIdeal _).mp hx) hu'
    · intro hx
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu => by
        have hu' : IsUnit (eS_q.symm (π_T x)) := hu.map eS_q.symm.toRingHom
        rw [← hgx] at hu'
        exact ((IsLocalRing.mem_maximalIdeal _).mp hx) hu'
  have hπ_T_surj : Function.Surjective π_T := fun z => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨1 ⊗ₜ[A_q'] b, by
      change fRloc_IB 1 * Ideal.Quotient.mk I_B b = Ideal.Quotient.mk I_B b
      rw [map_one, one_mul]⟩
  let π_B' : B' →+* B_x ⧸ I_B :=
    IsLocalization.lift (M := P_T.primeCompl) (g := π_T) (fun u => by
      have hnu : u.1 ∉ P_T := u.2
      have hmem : π_T u.1 ∉ maximalIdeal (B_x ⧸ I_B) := fun h => by
        have h1 : u.1 ∈ Ideal.comap π_T (maximalIdeal (B_x ⧸ I_B)) := h
        rw [hPT_comap_π] at h1
        exact hnu h1
      by_contra hnu'
      exact hmem ((IsLocalRing.mem_maximalIdeal _).mpr hnu'))
  have hπ_B'_comp : ∀ t : T_loc, π_B' (algebraMap T_loc B' t) = π_T t := fun t =>
    IsLocalization.lift_eq (M := P_T.primeCompl) _ t
  have hπ_B'_surj : Function.Surjective π_B' := fun z => by
    obtain ⟨t, rfl⟩ := hπ_T_surj z
    exact ⟨algebraMap T_loc B' t, hπ_B'_comp t⟩
  have hR_inj : Function.Injective (π_B'.comp (algebraMap R_loc B')) := by
    intro r₁ r₂ h12
    dsimp only [RingHom.comp_apply] at h12
    rw [IsScalarTower.algebraMap_apply R_loc T_loc B' r₁,
      IsScalarTower.algebraMap_apply R_loc T_loc B' r₂, hπ_B'_comp, hπ_B'_comp] at h12
    have hπ_T_alg : ∀ r : R_loc, π_T (algebraMap R_loc T_loc r) = eS_q (fRS (eR_q.symm r)) := fun r => by
      change fRloc_IB r * Ideal.Quotient.mk I_B 1 = eS_q (fRS (eR_q.symm r))
      rw [map_one, mul_one]
      rfl
    rw [hπ_T_alg r₁, hπ_T_alg r₂] at h12
    exact eR_q.symm.injective (hfRS_inj (eS_q.injective h12))
  have hπ_B'_inj : Function.Injective π_B' :=
    ker_eq_bot_of_formallyEtale_local_over_maximal π_B' hB'_max_comap hR_inj
  let eB'_IB : B' ≃+* B_x ⧸ I_B := RingEquiv.ofBijective π_B' ⟨hπ_B'_inj, hπ_B'_surj⟩
  let eB'_IB_alg : B' ≃ₐ[R_loc] B_x ⧸ I_B :=
    { toRingEquiv := eB'_IB
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply R_loc T_loc B' r]
        change π_B' (algebraMap T_loc B' (algebraMap R_loc T_loc r)) = fRloc_IB r
        rw [hπ_B'_comp]
        change fRloc_IB r * 1 = fRloc_IB r
        rw [mul_one] }
  have hRloc_IB_fe : Algebra.FormallyEtale R_loc (B_x ⧸ I_B) := by
    let : Algebra B' (B_x ⧸ I_B) := eB'_IB_alg.toRingHom.toAlgebra
    have : IsScalarTower R_loc B' (B_x ⧸ I_B) := IsScalarTower.of_algebraMap_eq fun r => (eB'_IB_alg.commutes r).symm
    let eIB : B' ≃ₐ[B'] (B_x ⧸ I_B) := { toRingEquiv := eB'_IB_alg.toRingEquiv, commutes' := fun _ => rfl }
    have : Algebra.FormallyEtale B' (B_x ⧸ I_B) := Algebra.FormallyEtale.of_equiv eIB
    exact Algebra.FormallyEtale.comp R_loc B' (B_x ⧸ I_B)
  have hRloc_IB_flat : Module.Flat R_loc (B_x ⧸ I_B) :=
    Module.Flat.of_linearEquiv eB'_IB_alg.symm.toLinearEquiv
  let algRloc_S : Algebra R_loc S := fRloc_S.toAlgebra
  let : Algebra R_loc S := algRloc_S
  let : Algebra R R_loc := eR_q.toRingHom.toAlgebra
  have : IsScalarTower R R_loc S := IsScalarTower.of_algebraMap_eq (S := R_loc) (A := S) fun r => by
    change fRS r = fRS (eR_q.symm (eR_q r))
    rw [eR_q.symm_apply_apply]
  let eS_q_alg : (B_x ⧸ I_B) ≃ₐ[R_loc] S :=
    { toRingEquiv := eS_q.symm
      commutes' := fun r => by
        apply eS_q.injective
        change eS_q (eS_q.symm (eS_q (fRloc_S r))) = eS_q (fRloc_S r)
        rw [eS_q.apply_symm_apply] }
  have hRloc_S_fe : Algebra.FormallyEtale R_loc S := by
    let : Algebra (B_x ⧸ I_B) S := eS_q_alg.toRingHom.toAlgebra
    have : IsScalarTower R_loc (B_x ⧸ I_B) S := IsScalarTower.of_algebraMap_eq fun r => (eS_q_alg.commutes r).symm
    let eSq : (B_x ⧸ I_B) ≃ₐ[(B_x ⧸ I_B)] S := { toRingEquiv := eS_q_alg.toRingEquiv, commutes' := fun _ => rfl }
    have : Algebra.FormallyEtale (B_x ⧸ I_B) S := Algebra.FormallyEtale.of_equiv eSq
    exact Algebra.FormallyEtale.comp R_loc (B_x ⧸ I_B) S
  have hRloc_S_flat : Module.Flat R_loc S :=
    Module.Flat.of_linearEquiv eS_q_alg.symm.toLinearEquiv
  obtain ⟨hR_Rloc_fe, hR_Rloc_flat⟩ := formallyEtale_flat_of_ringEquiv eR_q
  exact ⟨Algebra.FormallyEtale.comp R R_loc S, Module.Flat.trans R R_loc S⟩


/-- Stalk of `Sp L` at any point `z0 : Sp L` is isomorphic to `L`. -/
private lemma sp_field_stalk_equiv (L : Type) [Field L] (z0 : Sp L) :
    ∃ e : (Sp L).Os z0 ≃+* L,
      ∀ x : Γ(Sp L, ⊤), e (((Sp L).presheaf.germ ⊤ z0 (Set.mem_univ z0)).hom x) =
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom x := by
  have hz0 : z0 = IsLocalRing.closedPoint L := Subsingleton.elim _ _
  let g_SpL : L →+* (Sp L).Os z0 :=
    ((Sp L).presheaf.germ ⊤ z0 (Set.mem_univ z0)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
  have hg_SpL_bij : Function.Bijective g_SpL := by
    refine ⟨RingHom.injective g_SpL, fun s => ?_⟩
    have hU0 : IsAffineOpen (⊤ : (Sp L).Opens) := AlgebraicGeometry.isAffineOpen_top (Sp L)
    let P0 := (hU0.primeIdealOf ⟨z0, Set.mem_univ z0⟩).asIdeal
    let : Algebra Γ(Sp L, ⊤) ((Sp L).Os z0) := (Sp L).presheaf.algebra_section_stalk ⟨z0, Set.mem_univ z0⟩
    have : IsLocalization.AtPrime ((Sp L).Os z0) P0 := hU0.isLocalization_stalk ⟨z0, Set.mem_univ z0⟩
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.mk'_surjective (S := (Sp L).Os z0) P0.primeCompl s
    let bL : L := (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom b
    let aL : L := (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom a
    have hinv_id : (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom = RingHom.id Γ(Sp L, ⊤) := by
      rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
    have ha_eq : g_SpL aL = algebraMap Γ(Sp L, ⊤) ((Sp L).Os z0) a := by
      change ((Sp L).presheaf.germ ⊤ z0 (Set.mem_univ z0)).hom
        (((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom) a) = _
      rw [hinv_id, RingHom.id_apply]
      rfl
    have hb_eq : g_SpL bL = algebraMap Γ(Sp L, ⊤) ((Sp L).Os z0) b := by
      change ((Sp L).presheaf.germ ⊤ z0 (Set.mem_univ z0)).hom
        (((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom) b) = _
      rw [hinv_id, RingHom.id_apply]
      rfl
    have hb_unit : IsUnit (g_SpL bL) := by
      rw [hb_eq]
      exact IsLocalization.map_units ((Sp L).Os z0) ⟨b, hb⟩
    have hb_nz : bL ≠ 0 := fun h0 => hb_unit.ne_zero (by rw [h0, map_zero])
    refine ⟨aL * bL⁻¹, ?_⟩
    dsimp only at hab
    rw [map_mul]
    have hb_inv : g_SpL bL⁻¹ * g_SpL bL = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hb_nz, map_one]
    have hspec : s * g_SpL bL = g_SpL aL := by
      have h1 := IsLocalization.mk'_spec (S := (Sp L).Os z0) a ⟨b, hb⟩
      dsimp only at h1
      rw [← hab, ha_eq, hb_eq]
      exact h1
    have h1 : g_SpL aL * g_SpL bL⁻¹ * ↑hb_unit.unit = s * ↑hb_unit.unit := by
      change g_SpL aL * g_SpL bL⁻¹ * g_SpL bL = s * g_SpL bL
      rw [mul_assoc, hb_inv, mul_one, hspec]
    have h2 := congrArg (· * (↑hb_unit.unit⁻¹ : (Sp L).Os z0)) h1
    rw [mul_assoc, Units.mul_inv, mul_one, mul_assoc, Units.mul_inv, mul_one] at h2
    exact h2
  refine ⟨(RingEquiv.ofBijective g_SpL hg_SpL_bij).symm, fun x => ?_⟩
  apply (RingEquiv.ofBijective g_SpL hg_SpL_bij).injective
  refine ((RingEquiv.ofBijective g_SpL hg_SpL_bij).apply_symm_apply _).trans ?_
  change ((Sp L).presheaf.germ ⊤ z0 (Set.mem_univ z0)).hom x =
    ((Sp L).presheaf.germ ⊤ z0 (Set.mem_univ z0)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom x))
  congr 1
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom = RingHom.id Γ(Sp L, ⊤) := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
  exact (RingHom.congr_fun hcomp x).symm

/-- An integral scheme stalk inside a field `L` has `L` as its fraction ring. -/
private lemma isFractionRing_of_stalk_to_field
    {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z] {L : Type} [Field L]
    (eL : Z.Os (genericPoint Z) ≃+* L)
    (z : Z) [Algebra (Z.Os z) L] (φ_z : Z.Os z →+* L)
    (hφ_eq : ∀ a : Z.Os z, algebraMap (Z.Os z) L a = φ_z a)
    (hφ_inj : Function.Injective φ_z)
    (hφ_spec : ∀ a : Z.Os z,
      eL (Z.presheaf.stalkSpecializes ((genericPoint_spec Z).specializes (Set.mem_univ z) : genericPoint Z ⤳ z) a) = φ_z a) :
    IsFractionRing (Z.Os z) L := by
  have hsp : genericPoint Z ⤳ z := (genericPoint_spec Z).specializes (Set.mem_univ z)
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact isUnit_iff_ne_zero.mpr (fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp w.2 (hφ_inj (by rw [← hφ_eq w.1, h0, map_zero])))
  · intro l
    obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
    let Pz := (hU.primeIdealOf ⟨z, hzU⟩).asIdeal
    let : Algebra Γ(Z, U) (Z.Os z) := Z.presheaf.algebra_section_stalk ⟨z, hzU⟩
    have : IsLocalization.AtPrime (Z.Os z) Pz := hU.isLocalization_stalk ⟨z, hzU⟩
    have hξU : genericPoint Z ∈ U := hsp.mem_open U.2 hzU
    let Pξ := (hU.primeIdealOf ⟨genericPoint Z, hξU⟩).asIdeal
    let : Algebra Γ(Z, U) (Z.Os (genericPoint Z)) := Z.presheaf.algebra_section_stalk ⟨genericPoint Z, hξU⟩
    have : IsLocalization.AtPrime (Z.Os (genericPoint Z)) Pξ := hU.isLocalization_stalk ⟨genericPoint Z, hξU⟩
    have : Nonempty U := ⟨⟨z, hzU⟩⟩
    have hdomU : IsDomain Γ(Z, U) := inferInstance
    obtain ⟨⟨b, ⟨s, hs⟩⟩, hab⟩ := IsLocalization.mk'_surjective Pξ.primeCompl (eL.symm l)
    dsimp only at hab
    have hs_nz : algebraMap Γ(Z, U) (Z.Os z) s ∈ nonZeroDivisors (Z.Os z) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 => hs (by
        have h1 := Z.presheaf.germ_stalkSpecializes (U := U) hzU hsp
        have h2 := congrArg (fun φ : Γ(Z, U) ⟶ Z.presheaf.stalk (genericPoint Z) => φ.hom s) h1
        change (Z.presheaf.stalkSpecializes hsp).hom (algebraMap Γ(Z, U) (Z.Os z) s) =
          algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) s at h2
        have hξ0 : algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) s = 0 := by
          rw [← h2, h0]
          exact map_zero (Z.presheaf.stalkSpecializes hsp).hom
        have hm : algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) s ∈ maximalIdeal (Z.Os (genericPoint Z)) := by
          rw [hξ0]; exact zero_mem _
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Z.Os (genericPoint Z)) Pξ s).mp hm)
    refine ⟨⟨algebraMap Γ(Z, U) (Z.Os z) b, ⟨algebraMap Γ(Z, U) (Z.Os z) s, hs_nz⟩⟩, ?_⟩
    change l * (algebraMap (Z.Os z) L) (algebraMap Γ(Z, U) (Z.Os z) s) =
      (algebraMap (Z.Os z) L) (algebraMap Γ(Z, U) (Z.Os z) b)
    rw [hφ_eq (algebraMap Γ(Z, U) (Z.Os z) s), hφ_eq (algebraMap Γ(Z, U) (Z.Os z) b)]
    have hab' : eL.symm l * algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) s =
        algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) b :=
      (IsLocalization.mk'_eq_iff_eq_mul.mp hab).symm
    have hspec := congrArg eL hab'
    rw [map_mul, eL.apply_symm_apply] at hspec
    have hL1 : eL (algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) s) =
        φ_z (algebraMap Γ(Z, U) (Z.Os z) s) := by
      have h1 := Z.presheaf.germ_stalkSpecializes (U := U) hzU hsp
      have h2 := congrArg (fun φ : Γ(Z, U) ⟶ Z.presheaf.stalk (genericPoint Z) => φ.hom s) h1
      change (Z.presheaf.stalkSpecializes hsp).hom (algebraMap Γ(Z, U) (Z.Os z) s) =
        algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) s at h2
      rw [← h2, hφ_spec]
    have hL2 : eL (algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) b) =
        φ_z (algebraMap Γ(Z, U) (Z.Os z) b) := by
      have h1 := Z.presheaf.germ_stalkSpecializes (U := U) hzU hsp
      have h2 := congrArg (fun φ : Γ(Z, U) ⟶ Z.presheaf.stalk (genericPoint Z) => φ.hom b) h1
      change (Z.presheaf.stalkSpecializes hsp).hom (algebraMap Γ(Z, U) (Z.Os z) b) =
        algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) b at h2
      rw [← h2, hφ_spec]
    rw [hL1, hL2] at hspec
    exact hspec
  · intro a b hab
    have hsub : φ_z (a - b) = 0 := by rw [map_sub, ← hφ_eq a, ← hφ_eq b, hab, sub_self]
    exact ⟨1, by
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp (hφ_inj (hsub.trans (map_zero φ_z).symm))⟩

private lemma primeIdeal_generic_eq_bot {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (U : Z.Opens) (hU : IsAffineOpen U) (hξU : genericPoint Z ∈ U) :
    (hU.primeIdealOf ⟨genericPoint Z, hξU⟩).asIdeal = ⊥ := by
  have : Nonempty U := ⟨⟨genericPoint Z, hξU⟩⟩
  have : IsDomain Γ(Z, U) := inferInstance
  rw [eq_bot_iff]
  intro x hx
  by_contra hx0
  have hbot : Z.basicOpen x = ⊥ := by
    by_contra hne
    have hne_set : ((Z.basicOpen x : Z.Opens) : Set Z).Nonempty := by
      by_contra hemp
      exact hne (SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hemp))
    have hgp : IsGenericPoint (genericPoint Z) (univ : Set Z) := genericPoint_spec Z
    have hξ_bx : genericPoint Z ∈ (Z.basicOpen x : Set Z) :=
      (hgp.mem_open_set_iff (Z.basicOpen x).2).mpr ⟨hne_set.choose, Set.mem_univ _, hne_set.choose_spec⟩
    have hmem_pre : hU.fromSpec (hU.primeIdealOf ⟨genericPoint Z, hξU⟩) ∈ (Z.basicOpen x : Set Z) := by
      rw [hU.fromSpec_primeIdealOf ⟨genericPoint Z, hξU⟩]; exact hξ_bx
    have hp_mem : (hU.primeIdealOf ⟨genericPoint Z, hξU⟩ : PrimeSpectrum Γ(Z, U)) ∈ PrimeSpectrum.basicOpen x := by
      change (hU.primeIdealOf ⟨genericPoint Z, hξU⟩ : PrimeSpectrum Γ(Z, U)) ∈ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum Γ(Z, U)))
      have hpre : hU.fromSpec ⁻¹' (Z.basicOpen x : Set Z) = (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum Γ(Z, U))) :=
        congrArg SetLike.coe (hU.fromSpec_preimage_basicOpen x)
      rw [← hpre]
      exact hmem_pre
    exact hp_mem hx
  have hpb : (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum Γ(Z, U))) = ∅ := by
    have h1 : (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum Γ(Z, U))) =
        hU.fromSpec ⁻¹' ((⊥ : Z.Opens) : Set Z) := by
      rw [← hbot]
      exact (congrArg SetLike.coe (hU.fromSpec_preimage_basicOpen x)).symm
    rw [h1]
    rfl
  have hnil : IsNilpotent x :=
    (PrimeSpectrum.basicOpen_eq_bot_iff x).mp (SetLike.coe_injective (hpb.trans rfl))
  exact hx0 ((isReduced_iff Γ(Z, U)).mp inferInstance x hnil)

/-- If `v` is integral over `A` in `Localization.Away f`, then there exist `a : A` and `n : ℕ`
such that `algebraMap A (Localization.Away f) a = algebraMap A (Localization.Away f) (f ^ n) * v`. -/
private lemma exists_pow_mul_eq_of_isIntegral_away
    {A : Type*} [CommRing A] (f : A) {v : Localization.Away f}
    (hv : _root_.IsIntegral A v) :
    ∃ (a : A) (n : ℕ), algebraMap A (Localization.Away f) a =
      algebraMap A (Localization.Away f) (f ^ n) * v := by
  by_cases htriv : (1 : Localization.Away f) = 0
  · refine ⟨0, 0, ?_⟩
    rw [map_zero, pow_zero, map_one, htriv, zero_mul]
  have : Nontrivial (Localization.Away f) := ⟨⟨1, 0, htriv⟩⟩
  obtain ⟨p, hpm, hpe⟩ := hv
  let d := p.natDegree
  have hlow : ∀ i < d, ∃ k : ℕ, ∃ a : A,
      algebraMap A (Localization.Away f) a = algebraMap A (Localization.Away f) (f ^ k) * v ^ i := by
    intro i _
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hfk⟩ := IsLocalization.surj (Submonoid.powers f) (v ^ i)
    obtain ⟨k, rfl⟩ := hs
    exact ⟨k, a, by simpa [map_pow, mul_comm] using hfk.symm⟩
  choose k_fn a_fn ha_fn using fun i : Fin d => hlow i.1 i.2
  let K : ℕ := Finset.sup Finset.univ k_fn
  have hK : ∀ i : Fin d, ∃ b : A,
      algebraMap A (Localization.Away f) b = algebraMap A (Localization.Away f) (f ^ K) * v ^ i.1 := by
    intro i
    refine ⟨a_fn i * f ^ (K - k_fn i), ?_⟩
    rw [map_mul, ha_fn i, map_pow, mul_right_comm, ← map_pow, ← map_mul, ← pow_add,
      Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))]
  choose b_fn hb_fn using hK
  have hpow : ∀ n : ℕ, ∃ c : A,
      algebraMap A (Localization.Away f) c = algebraMap A (Localization.Away f) (f ^ (K * d)) * v ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hnd : n < d
      · refine ⟨b_fn ⟨n, hnd⟩ * f ^ (K * d - K), ?_⟩
        rw [map_mul, hb_fn ⟨n, hnd⟩, map_pow, mul_right_comm, ← map_pow, ← map_mul, ← pow_add]
        have hle : K ≤ K * d := Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero (by
          intro hd0
          have hp1 : p = 1 := by
            ext n
            cases n with
            | zero =>
              have hlc : p.coeff 0 = 1 := by rw [← hd0]; exact hpm.leadingCoeff
              simpa using hlc
            | succ k =>
              simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hpe1 : (1 : Localization.Away f) = 0 := by
            have h0 : Polynomial.aeval v (1 : Polynomial A) = 0 := hp1 ▸ hpe
            rwa [Polynomial.aeval_one] at h0
          exact one_ne_zero hpe1))
        rw [Nat.add_sub_of_le hle]
      · have hsum : v ^ n = -∑ i ∈ Finset.range d,
            algebraMap A (Localization.Away f) (p.coeff i) * v ^ (n - d + i) := by
          have h1 : Polynomial.aeval v p = 0 := hpe
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← Polynomial.leadingCoeff,
            hpm.leadingCoeff, one_smul] at h1
          have h2 : (∑ i ∈ Finset.range d,
              algebraMap A (Localization.Away f) (p.coeff i) * v ^ (n - d + i)) + v ^ n = 0 := by
            have hmul0 : v ^ (n - d) * (∑ x ∈ Finset.range p.natDegree, p.coeff x • v ^ x + v ^ p.natDegree) = 0 := by
              rw [h1, mul_zero]
            have hlhs : v ^ (n - d) * (∑ x ∈ Finset.range p.natDegree, p.coeff x • v ^ x + v ^ p.natDegree) =
                (∑ i ∈ Finset.range d, algebraMap A (Localization.Away f) (p.coeff i) * v ^ (n - d + i)) + v ^ n := by
              rw [mul_add, Finset.mul_sum, ← pow_add, Nat.sub_add_cancel (by omega)]
              congr 1
              refine Finset.sum_congr rfl fun i hi => ?_
              have hid : i < d := Finset.mem_range.mp hi
              rw [Algebra.smul_def, ← mul_assoc, mul_comm (v ^ (n - d)), mul_assoc, ← pow_add]
            rw [← hlhs, hmul0]
          exact eq_neg_of_add_eq_zero_right h2
        choose c_fn hc_fn using fun i : Fin d =>
          ih (n - d + i.1) (by have := i.2; omega)
        refine ⟨-∑ i : Fin d, p.coeff i.1 * c_fn i, ?_⟩
        rw [hsum, mul_neg, Finset.mul_sum, map_neg, map_sum]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hc_fn i, mul_left_comm]
  obtain ⟨a, ha⟩ := hpow 1
  exact ⟨a, K * d, by simpa using ha⟩

/-- If `Z` is an integral scheme whose stalks are all regular local rings, then
the coordinate ring of every nonempty affine open of `Z` is integrally closed. -/
private lemma isIntegrallyClosed_sections_of_regular
    {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (hreg : ∀ q : Z, IsRegularLocalRing (Z.Os q))
    (U : Z.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(Z, U) := by
  have : IsDomain Γ(Z, U) := inferInstance
  let A := Γ(Z, U)
  let K_A := FractionRing A
  rw [isIntegrallyClosed_iff K_A]
  intro x hx
  let J : Ideal A :=
    { carrier := { r : A | ∃ a : A, x * algebraMap A K_A r = algebraMap A K_A a }
      add_mem' := fun {r₁ r₂} ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => ⟨a₁ + a₂, by
        rw [map_add, mul_add, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero, mul_zero]⟩
      smul_mem' := fun c {r} ⟨a, h⟩ => ⟨c * a, by
        rw [smul_eq_mul, map_mul,
          show x * (algebraMap A K_A c * algebraMap A K_A r) =
            algebraMap A K_A c * (x * algebraMap A K_A r) by ring, h, map_mul]⟩ }
  have hJ_top : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J hne
    let q : Z := hU.fromSpec ⟨m, hm_max.isPrime⟩
    have hqU : q ∈ U := by
      have hr : Set.range hU.fromSpec = (U : Set Z) := hU.range_fromSpec
      change q ∈ (U : Set Z)
      rw [← hr]
      exact ⟨⟨m, hm_max.isPrime⟩, rfl⟩
    have hP_eq : (hU.primeIdealOf ⟨q, hqU⟩).asIdeal = m :=
      congrArg PrimeSpectrum.asIdeal (hU.fromSpec.injective (hU.fromSpec_primeIdealOf ⟨q, hqU⟩))
    let P_q := (hU.primeIdealOf ⟨q, hqU⟩).asIdeal
    let : Algebra A (Z.Os q) := Z.presheaf.algebra_section_stalk ⟨q, hqU⟩
    have : IsLocalization.AtPrime (Z.Os q) P_q := hU.isLocalization_stalk ⟨q, hqU⟩
    have hq_reg := hreg q
    have : IsDomain (Z.Os q) := IsRegularLocalRing.isDomain (Z.Os q)
    have : IsIntegrallyClosed (Z.Os q) := (isIntegrallyClosed_of_isRegularLocalRing (Z.Os q)).2
    let : Algebra A K_A := inferInstance
    have hle : P_q.primeCompl ≤ nonZeroDivisors A :=
      fun s hs => mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hs (by rw [h0]; exact P_q.zero_mem)
    have hloc_inj : Function.Injective (algebraMap A (Z.Os q)) :=
      IsLocalization.injective (M := P_q.primeCompl) (Z.Os q)
        (fun t ht => mem_nonZeroDivisors_iff_ne_zero.mpr fun ht0 => ht (by rw [ht0]; exact P_q.zero_mem))
    let φ_q : (Z.Os q) →+* K_A :=
      IsLocalization.lift (M := P_q.primeCompl)
        (fun s : P_q.primeCompl => IsLocalization.map_units K_A ⟨s.1, hle s.2⟩)
    have hφ_q_A : ∀ a : A, φ_q (algebraMap A (Z.Os q) a) = algebraMap A K_A a := fun a => by
      dsimp only [φ_q]
      exact IsLocalization.lift_eq (fun s : P_q.primeCompl =>
        IsLocalization.map_units K_A ⟨s.1, hle s.2⟩) a
    have hφ_q_inj : Function.Injective φ_q := by
      intro u₁ u₂ hu
      obtain ⟨⟨a₁, ⟨s₁, hs₁⟩⟩, h₁⟩ := IsLocalization.surj P_q.primeCompl u₁
      obtain ⟨⟨a₂, ⟨s₂, hs₂⟩⟩, h₂⟩ := IsLocalization.surj P_q.primeCompl u₂
      dsimp only at h₁ h₂
      have hu₁ : u₁ * algebraMap A (Z.Os q) s₁ = algebraMap A (Z.Os q) a₁ := h₁
      have hu₂ : u₂ * algebraMap A (Z.Os q) s₂ = algebraMap A (Z.Os q) a₂ := h₂
      have hs₁_nz : algebraMap A (Z.Os q) s₁ ≠ 0 := fun h0 => by
        have h0' : s₁ = 0 := hloc_inj (h0.trans (map_zero _).symm)
        exact hs₁ (h0' ▸ P_q.zero_mem)
      have hs₂_nz : algebraMap A (Z.Os q) s₂ ≠ 0 := fun h0 => by
        have h0' : s₂ = 0 := hloc_inj (h0.trans (map_zero _).symm)
        exact hs₂ (h0' ▸ P_q.zero_mem)
      have hφ1 : φ_q u₁ * algebraMap A K_A s₁ = algebraMap A K_A a₁ := by
        rw [← hφ_q_A s₁, ← hφ_q_A a₁, ← map_mul, hu₁]
      have hφ2 : φ_q u₂ * algebraMap A K_A s₂ = algebraMap A K_A a₂ := by
        rw [← hφ_q_A s₂, ← hφ_q_A a₂, ← map_mul, hu₂]
      have hKA : algebraMap A K_A s₁ * algebraMap A K_A a₂ =
          algebraMap A K_A s₂ * algebraMap A K_A a₁ := by
        calc algebraMap A K_A s₁ * algebraMap A K_A a₂
            = algebraMap A K_A s₁ * (φ_q u₂ * algebraMap A K_A s₂) := by rw [← hφ2]
          _ = (algebraMap A K_A s₁ * φ_q u₂) * algebraMap A K_A s₂ := by ring
          _ = (algebraMap A K_A s₁ * φ_q u₁) * algebraMap A K_A s₂ := by rw [hu]
          _ = (φ_q u₁ * algebraMap A K_A s₁) * algebraMap A K_A s₂ := by ring
          _ = algebraMap A K_A a₁ * algebraMap A K_A s₂ := by rw [hφ1]
          _ = algebraMap A K_A s₂ * algebraMap A K_A a₁ := mul_comm _ _
      have hprodA : s₁ * a₂ = s₂ * a₁ :=
        IsFractionRing.injective A K_A (by rw [map_mul, map_mul, hKA])
      have hmul : u₁ * (algebraMap A (Z.Os q) s₁ * algebraMap A (Z.Os q) s₂) =
          u₂ * (algebraMap A (Z.Os q) s₁ * algebraMap A (Z.Os q) s₂) := by
        calc u₁ * (algebraMap A (Z.Os q) s₁ * algebraMap A (Z.Os q) s₂)
            = (u₁ * algebraMap A (Z.Os q) s₁) * algebraMap A (Z.Os q) s₂ := (mul_assoc _ _ _).symm
          _ = algebraMap A (Z.Os q) a₁ * algebraMap A (Z.Os q) s₂ := by rw [hu₁]
          _ = algebraMap A (Z.Os q) (a₁ * s₂) := (map_mul _ _ _).symm
          _ = algebraMap A (Z.Os q) (s₂ * a₁) := by rw [mul_comm]
          _ = algebraMap A (Z.Os q) (s₁ * a₂) := by rw [hprodA]
          _ = algebraMap A (Z.Os q) s₁ * (u₂ * algebraMap A (Z.Os q) s₂) := by rw [map_mul, hu₂]
          _ = u₂ * (algebraMap A (Z.Os q) s₁ * algebraMap A (Z.Os q) s₂) := by ring
      have hsub0 : (u₁ - u₂) * (algebraMap A (Z.Os q) s₁ * algebraMap A (Z.Os q) s₂) = 0 := by
        rw [sub_mul, hmul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right (mul_ne_zero hs₁_nz hs₂_nz))
    let : Algebra (Z.Os q) K_A := φ_q.toAlgebra
    have : IsScalarTower A (Z.Os q) K_A := IsScalarTower.of_algebraMap_eq (fun a => (hφ_q_A a).symm)
    have : IsFractionRing (Z.Os q) K_A := by
      refine ⟨fun ⟨u, hu⟩ => ?_, fun z => ?_, fun {u₁ u₂} h => ?_⟩
      · have hu0 : u ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hu
        exact IsUnit.mk0 _ (fun h0 => hu0 (hφ_q_inj (h0.trans (map_zero φ_q).symm)))
      · obtain ⟨⟨a, ⟨s, hs⟩⟩, hsa⟩ := IsLocalization.surj (nonZeroDivisors A) z
        have hs_q : algebraMap A (Z.Os q) s ∈ nonZeroDivisors (Z.Os q) :=
          mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => by
            have h0' : s = 0 := hloc_inj (h0.trans (map_zero _).symm)
            exact (mem_nonZeroDivisors_iff_ne_zero.mp hs) h0'
        refine ⟨⟨algebraMap A (Z.Os q) a, ⟨algebraMap A (Z.Os q) s, hs_q⟩⟩, ?_⟩
        change z * φ_q (algebraMap A (Z.Os q) s) = φ_q (algebraMap A (Z.Os q) a)
        rw [hφ_q_A, hφ_q_A]; exact hsa
      · exact ⟨1, by change (1 : Z.Os q) * u₁ = (1 : Z.Os q) * u₂; rw [one_mul, one_mul, hφ_q_inj h]⟩
    have hx_q : _root_.IsIntegral (Z.Os q) x := IsIntegral.tower_top hx
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K_A).mp ‹IsIntegrallyClosed (Z.Os q)› hx_q
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hsa⟩ := IsLocalization.surj P_q.primeCompl y
    dsimp only at hsa
    have hy_eq : algebraMap (Z.Os q) K_A y * algebraMap (Z.Os q) K_A (algebraMap A (Z.Os q) s) =
        algebraMap (Z.Os q) K_A (algebraMap A (Z.Os q) a) := by
      rw [← map_mul, hsa]
    rw [hy, ← IsScalarTower.algebraMap_apply A (Z.Os q) K_A s,
      ← IsScalarTower.algebraMap_apply A (Z.Os q) K_A a, mul_comm] at hy_eq
    exact hs (by change s ∈ (hU.primeIdealOf ⟨q, hqU⟩).asIdeal; rw [hP_eq]; exact hJm ⟨a, by rw [mul_comm]; exact hy_eq⟩)
  have h1 : (1 : A) ∈ J := hJ_top.symm ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := h1
  rw [map_one, mul_one] at ha
  exact ⟨a, ha.symm⟩

/-- Compatibility of `eSpL` with `η = Z.fromSpecResidueField ξ` at the closed point `z0`. -/
private lemma eSpL_fromSpecResidueField_eq
    {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (ξ : Z) (hξ : ξ = genericPoint Z)
    (η : Sp (Z.residueField ξ) ⟶ Z)
    (hη_def : η = Z.fromSpecResidueField ξ)
    (z0 : Sp (Z.residueField ξ))
    (hη_z0 : η z0 = ξ)
    (eSpL : (Sp (Z.residueField ξ)).Os z0 ≃+* Z.residueField ξ)
    (heSpL_spec : ∀ x : Γ(Sp (Z.residueField ξ), ⊤),
      eSpL (((Sp (Z.residueField ξ)).presheaf.germ ⊤ z0
        (Set.mem_univ _)).hom x) = (Scheme.ΓSpecIso (CommRingCat.of (Z.residueField ξ))).hom.hom x)
    (c : Z.Os (genericPoint Z)) :
    eSpL (η.mapOs z0
      ((stalkCongr (hη_z0.trans hξ).symm).toRingHom c)) = (Z.residue ξ).hom ((stalkCongr hξ.symm).toRingHom c) := by
  let L : CommRingCat := Z.residueField ξ
  let cξ : Z.Os ξ := (stalkCongr hξ.symm).toRingHom c
  obtain ⟨U, hξU, u, hu⟩ := TopCat.Presheaf.exists_germ_eq Z.presheaf (x := ξ) cξ
  have hu_eq : ∀ (ψ : Sp L ⟶ Z) (hψ_z0 : ψ z0 = ξ),
      (stalkCongr (hψ_z0.trans hξ).symm).toRingHom c =
      (Z.presheaf.germ U (ψ z0) (by rw [hψ_z0]; exact hξU)).hom u := by
    intro ψ hψ_z0
    have hψU : ψ z0 ∈ U := by rw [hψ_z0]; exact hξU
    have hgerm : (Z.presheaf.germ U (ψ z0) hψU).hom u =
        (stalkCongr hψ_z0.symm).toRingHom cξ := by
      have hcongr : ∀ {p q : Z} (h : p = q) (h1 : q ∈ U) (h2 : p ∈ U),
          (Z.presheaf.germ U p h2).hom u = (stalkCongr h.symm).toRingHom ((Z.presheaf.germ U q h1).hom u) := by
        rintro _ _ rfl _ _; rfl
      rw [hcongr hψ_z0 hξU hψU, hu]
    have htr : (stalkCongr (hψ_z0.trans hξ).symm).toRingHom c =
        (stalkCongr hψ_z0.symm).toRingHom cξ := by
      have haux2 : ∀ {a b d : Z} (h1 : b = a) (h2 : d = b) (x : Z.Os a),
          (stalkCongr (h2.trans h1).symm).toRingHom x =
          (stalkCongr h2.symm).toRingHom ((stalkCongr h1.symm).toRingHom x) := by
        rintro _ _ _ rfl rfl x; rfl
      exact haux2 hξ hψ_z0 c
    rw [htr, hgerm]
  have hmain : ∀ (ψ : Sp L ⟶ Z) (hψ_def : ψ = Spec.map (Z.residue ξ) ≫ Z.fromSpecStalk ξ)
      (hψ_z0 : ψ z0 = ξ),
      ((Sp L).presheaf.germ (ψ ⁻¹ᵁ U) z0 (Set.mem_preimage.mpr (by show ψ z0 ∈ U; rw [hψ_z0]; exact hξU))).hom ((ψ.app U).hom u) =
      ((Sp L).presheaf.germ ⊤ z0 (Set.mem_univ z0)).hom
        ((Scheme.ΓSpecIso L).inv.hom ((Z.residue ξ).hom cξ)) := by
    rintro _ rfl hψ_z0
    have hψU : (Spec.map (Z.residue ξ) ≫ Z.fromSpecStalk ξ) z0 ∈ U := by rw [hψ_z0]; exact hξU
    have hpreU : z0 ∈ (Spec.map (Z.residue ξ) ≫ Z.fromSpecStalk ξ) ⁻¹ᵁ U := Set.mem_preimage.mpr hψU
    rw [Scheme.Hom.comp_app, Scheme.fromSpecStalk_app hξU]
    have hstep : ((Spec.map (Z.residue ξ)).app ((Z.fromSpecStalk ξ) ⁻¹ᵁ U)).hom
        (((Spec (Z.presheaf.stalk ξ)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso (Z.presheaf.stalk ξ)).inv.hom cξ)) =
        ((Sp L).presheaf.map (homOfLE (by simp : _ ≤ ⊤)).op).hom
          ((Scheme.ΓSpecIso L).inv.hom ((Z.residue ξ).hom cξ)) := by
      have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (Z.residue ξ)).symm cξ
      change ((Spec.map (Z.residue ξ)).app ⊤).hom ((Scheme.ΓSpecIso (Z.presheaf.stalk ξ)).inv.hom cξ) =
        (Scheme.ΓSpecIso (Z.residueField ξ)).inv.hom ((Z.residue ξ).hom cξ) at hnat
      have h1 := ConcreteCategory.congr_hom
        (Scheme.Hom.naturality (Spec.map (Z.residue ξ)) (homOfLE (le_top : (Z.fromSpecStalk ξ) ⁻¹ᵁ U ≤ ⊤)).op)
        ((Scheme.ΓSpecIso (Z.presheaf.stalk ξ)).inv.hom cξ)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
      exact h1.trans (congrArg _ hnat)
    change ((Sp L).presheaf.germ _ z0 hpreU).hom
      (((Spec.map (Z.residue ξ)).app ((Z.fromSpecStalk ξ) ⁻¹ᵁ U)).hom
        (((Spec (Z.presheaf.stalk ξ)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso (Z.presheaf.stalk ξ)).inv.hom ((Z.presheaf.germ U ξ hξU).hom u)))) = _
    rw [hu, hstep]
    exact ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res (Sp L).presheaf (homOfLE (by simp : _ ≤ ⊤)) z0 hpreU)
      ((Scheme.ΓSpecIso L).inv.hom ((Z.residue ξ).hom cξ))
  have hg := ConcreteCategory.congr_hom
    (Scheme.Hom.germ_stalkMap η U z0 (Set.mem_preimage.mpr (by show η z0 ∈ U; rw [hη_z0]; exact hξU))) u
  dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hg
  rw [hu_eq η hη_z0]
  change eSpL ((η.stalkMap z0).hom ((Z.presheaf.germ U (η z0) (by show η z0 ∈ U; rw [hη_z0]; exact hξU)).hom u)) = _
  rw [hg, hmain η hη_def hη_z0, heSpL_spec]
  have hinv := ConcreteCategory.congr_hom (Scheme.ΓSpecIso L).inv_hom_id ((Z.residue ξ).hom cξ)
  dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hinv
  change (Scheme.ΓSpecIso L).hom.hom ((Scheme.ΓSpecIso L).inv.hom ((Z.residue ξ).hom cξ)) = (Z.residue ξ).hom cξ at hinv
  exact hinv

/-- For an integral scheme `Z` with everywhere-regular stalks, the finite normalization
`η.fromNormalization : η.normalization ⟶ Z` at its generic point is an isomorphism. -/
private lemma isIso_fromNormalization_of_regular
    {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (hreg : ∀ q : Z, IsRegularLocalRing (Z.Os q))
    (ξ : Z) (hξ : ξ = genericPoint Z)
    (η : Sp (Z.residueField ξ) ⟶ Z)
    (hη_def : η = Z.fromSpecResidueField ξ)
    (hη_z0 : η (IsLocalRing.closedPoint (Z.residueField ξ)) = ξ)
    (eL : Z.Os (genericPoint Z) ≃+* Z.residueField ξ)
    (heL_eq : ∀ c : Z.Os (genericPoint Z), eL c = (Z.residue ξ).hom ((stalkCongr hξ.symm).toRingHom c))
    (hfinJ : IsFinite η.fromNormalization) :
    IsIso η.fromNormalization := by
  let L := Z.residueField ξ
  let Y := η.normalization
  let j : Y ⟶ Z := η.fromNormalization
  let t : Sp L ⟶ Y := η.toNormalization
  have ht : t ≫ j = η := η.toNormalization_fromNormalization
  have : IsFinite j := hfinJ
  have : IsDomain L := inferInstance
  have : AlgebraicGeometry.IsIntegral Y := inferInstance
  let z0 : Sp L := IsLocalRing.closedPoint L
  have hη_dom : IsDominant η := by
    rw [isDominant_iff, denseRange_iff_closure_range, ← Set.univ_subset_iff,
      ← genericPoint_closure Z]
    have hmem : genericPoint Z ∈ Set.range η := ⟨z0, by rw [hη_z0, hξ]⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
  have htj_dom : IsDominant (t ≫ j) := by rw [ht]; exact hη_dom
  have : IsDominant j := IsDominant.of_comp t j
  have : IsSchemeTheoreticallyDominant j := IsSchemeTheoreticallyDominant.of_isDominant j
  have hfin_Y : ∀ (U : Z.Opens) (hU : IsAffineOpen U), (j.app U).hom.Finite :=
    fun U hU => IsFinite.finite_app j U hU
  -- Helper: `j.app U₀` is an isomorphism for an affine open `U₀` containing `ξ`.
  have hiso_at_ξ : ∀ (U₀ : Z.Opens) (hU₀ : IsAffineOpen U₀), ξ ∈ U₀ → IsIso (j.app U₀) := by
    intro U₀ hU₀ hξU₀
    have : Nonempty U₀ := ⟨⟨ξ, hξU₀⟩⟩
    have : IsDomain Γ(Z, U₀) := inferInstance
    have : IsIntegrallyClosed Γ(Z, U₀) := isIntegrallyClosed_sections_of_regular hreg U₀ hU₀
    let : Algebra Γ(Z, U₀) Γ(Y, j ⁻¹ᵁ U₀) := (j.app U₀).hom.toAlgebra
    have hfin_U₀ : Module.Finite Γ(Z, U₀) Γ(Y, j ⁻¹ᵁ U₀) := hfin_Y U₀ hU₀
    have hj_inj : Function.Injective (j.app U₀).hom := j.app_injective U₀
    have hgen_ξ : genericPoint Z ∈ U₀ := hξ ▸ hξU₀
    let Pξ := (hU₀.primeIdealOf ⟨genericPoint Z, hgen_ξ⟩).asIdeal
    let : Algebra Γ(Z, U₀) (Z.Os (genericPoint Z)) :=
      Z.presheaf.algebra_section_stalk ⟨genericPoint Z, hgen_ξ⟩
    have : IsLocalization.AtPrime (Z.Os (genericPoint Z)) Pξ :=
      hU₀.isLocalization_stalk ⟨genericPoint Z, hgen_ξ⟩
    have hPξ_bot : Pξ = ⊥ := primeIdeal_generic_eq_bot U₀ hU₀ hgen_ξ
    let φ₀ : Z.Os (genericPoint Z) →+* L := eL.toRingHom
    let : Algebra Γ(Z, U₀) L := (φ₀.comp (algebraMap Γ(Z, U₀) (Z.Os (genericPoint Z)))).toAlgebra
    have : IsFractionRing Γ(Z, U₀) L := by
      refine ⟨fun ⟨s, hs⟩ => ?_, fun l => ?_, fun {a b} hab => ?_⟩
      · rw [mem_nonZeroDivisors_iff_ne_zero] at hs
        have hnz : algebraMap Γ(Z, U₀) L s ≠ 0 := fun h0 => hs (by
          have h1 : algebraMap Γ(Z, U₀) (Z.Os (genericPoint Z)) s = 0 :=
            eL.injective (h0.trans (map_zero eL).symm)
          exact IsLocalization.injective (M := Pξ.primeCompl) (Z.Os (genericPoint Z))
            (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr fun hx0 => hx (by rw [hx0]; exact Pξ.zero_mem))
            (h1.trans (map_zero _).symm))
        exact IsUnit.mk0 _ hnz
      · obtain ⟨⟨b, ⟨s, hs⟩⟩, hbs⟩ := IsLocalization.surj Pξ.primeCompl (eL.symm l)
        dsimp only at hbs
        have hs0 : s ≠ 0 := fun h0 => hs (by change s ∈ Pξ; rw [hPξ_bot, h0]; exact Ideal.zero_mem _)
        refine ⟨⟨b, ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs0⟩⟩, ?_⟩
        have hbs' := congrArg eL hbs
        rw [map_mul, eL.apply_symm_apply] at hbs'
        exact hbs'
      · have hsub : algebraMap Γ(Z, U₀) L (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hsub' : algebraMap Γ(Z, U₀) (Z.Os (genericPoint Z)) (a - b) = 0 :=
          eL.injective (hsub.trans (map_zero eL).symm)
        have h0 : a - b = 0 := IsLocalization.injective (M := Pξ.primeCompl) (Z.Os (genericPoint Z))
          (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr fun hx0 => hx (by rw [hx0]; exact Pξ.zero_mem))
          (hsub'.trans (map_zero _).symm)
        exact ⟨1, by simp [sub_eq_zero.mp h0]⟩
    have hη_U₀ : η z0 ∈ U₀ := by
      rw [hη_z0, hξ]
      exact ((genericPoint_spec Z).mem_open_set_iff U₀.2).mpr ⟨ξ, Set.mem_univ _, hξU₀⟩
    have htz0_V : t z0 ∈ j ⁻¹ᵁ U₀ := by
      change j (t z0) ∈ U₀; rw [← Scheme.Hom.comp_apply, ht]; exact hη_U₀
    have : Nonempty (j ⁻¹ᵁ U₀) := ⟨⟨t z0, htz0_V⟩⟩
    have : IsDomain Γ(Y, j ⁻¹ᵁ U₀) := inferInstance
    have hz0_V : z0 ∈ t ⁻¹ᵁ (j ⁻¹ᵁ U₀) := htz0_V
    obtain ⟨eSpL, heSpL_spec⟩ := sp_field_stalk_equiv L z0
    let ψ₀ : Γ(Y, j ⁻¹ᵁ U₀) →+* L :=
      eSpL.toRingHom.comp (((Sp L).presheaf.germ (t ⁻¹ᵁ (j ⁻¹ᵁ U₀)) z0 hz0_V).hom.comp (t.app (j ⁻¹ᵁ U₀)).hom)
    have heL_res : ∀ d : Z.Os (genericPoint Z),
        (Z.residue ξ).hom ((stalkCongr hξ.symm).toRingHom d) = eL d :=
      fun d => (heL_eq d).symm
    have hη_eq_gen : ∀ c : Z.Os (genericPoint Z),
        eSpL (η.mapOs z0 ((stalkCongr (hη_z0.trans hξ).symm).toRingHom c)) = eL c :=
      fun c => (eSpL_fromSpecResidueField_eq ξ hξ η hη_def z0 hη_z0 eSpL heSpL_spec c).trans (heL_res c)
    have hψ₀_Z : ∀ a : Γ(Z, U₀), ψ₀ ((j.app U₀).hom a) = algebraMap Γ(Z, U₀) L a := fun a => by
      have h1 : ((Sp L).presheaf.germ (t ⁻¹ᵁ (j ⁻¹ᵁ U₀)) z0 hz0_V).hom
          ((t.app (j ⁻¹ᵁ U₀)).hom ((j.app U₀).hom a)) =
          η.mapOs z0 (Z.germOs U₀ (η z0) hη_U₀ a) := by
        change (Sp L).germOs (t ⁻¹ᵁ (j ⁻¹ᵁ U₀)) z0 hz0_V
          ((t.app (j ⁻¹ᵁ U₀)).hom ((j.app U₀).hom a)) = _
        have htz0_U₀ : t z0 ∈ j ⁻¹ᵁ U₀ := hz0_V
        rw [← t.mapOs_germOs (j ⁻¹ᵁ U₀) z0 htz0_U₀ ((j.app U₀).hom a),
          ← j.mapOs_germOs U₀ (t z0) htz0_U₀ a]
        have hcomp_tj : (t ≫ j).mapOs z0 (Z.germOs U₀ ((t ≫ j) z0) hz0_V a) =
            t.mapOs z0 (j.mapOs (t z0) (Z.germOs U₀ (j (t z0)) htz0_U₀ a)) := by
          rw [Scheme.Hom.comp_mapOs]; rfl
        have h2 := RingHom.congr_fun (mapOs_eq_of_hom_eq ht.symm z0 (η z0) rfl
          (congrArg (fun g : Sp L ⟶ Z => g z0) ht)) (Z.germOs U₀ (η z0) hη_U₀ a)
        have h3 : (stalkCongr (congrArg (fun g : Sp L ⟶ Z => g z0) ht).symm).toRingHom
            (Z.germOs U₀ (η z0) hη_U₀ a) = Z.germOs U₀ (j (t z0)) htz0_U₀ a := by
          have haux : ∀ (u : Z) (hu : η z0 = u) (huU : u ∈ U₀),
              (stalkCongr hu).toRingHom (Z.germOs U₀ (η z0) hη_U₀ a) = Z.germOs U₀ u huU a := by
            rintro _ rfl _; rfl
          exact haux (j (t z0)) (congrArg (fun g : Sp L ⟶ Z => g z0) ht.symm) htz0_U₀
        have hL : ((Scheme.Hom.mapOs (t ≫ j) z0).comp
            (stalkCongr (congrArg (fun g : Sp L ⟶ Z => g z0) ht).symm).toRingHom) (Z.germOs U₀ (η z0) hη_U₀ a) =
            t.mapOs z0 (j.mapOs (t z0) (Z.germOs U₀ (j (t z0)) htz0_U₀ a)) :=
          (congrArg ((t ≫ j).mapOs z0) h3).trans hcomp_tj
        exact hL.symm.trans h2.symm
      change eSpL (((Sp L).presheaf.germ (t ⁻¹ᵁ (j ⁻¹ᵁ U₀)) z0 hz0_V).hom
        ((t.app (j ⁻¹ᵁ U₀)).hom ((j.app U₀).hom a))) = _
      rw [h1]
      have hgen_eq : (stalkCongr (hη_z0.trans hξ).symm).toRingHom (Z.germOs U₀ (genericPoint Z) hgen_ξ a) =
          Z.germOs U₀ (η z0) hη_U₀ a := by
        have haux : ∀ (w : Z) (hw : η z0 = w) (hwU : w ∈ U₀),
            (stalkCongr hw.symm).toRingHom (Z.germOs U₀ w hwU a) = Z.germOs U₀ (η z0) hη_U₀ a := by
          rintro _ rfl hwU; rfl
        exact haux (genericPoint Z) (hη_z0.trans hξ) hgen_ξ
      rw [← hgen_eq, hη_eq_gen]
      rfl
    have hψ₀_inj : Function.Injective ψ₀ := by
      intro u₁ u₂ hu
      have ht_mapOs_inj : Function.Injective (t.mapOs z0) := by
        have htz0_gen : t z0 = genericPoint Y := by
          have htz0_bf : ∀ (V : Z.Opens) (hV : IsAffineOpen V) (hV_ne : (V : Set Z).Nonempty)
              (f : Γ(Y, j ⁻¹ᵁ V)), f ≠ 0 → t z0 ∈ Y.basicOpen f := by
            intro V hV hV_ne f hf0
            have hW : IsAffineOpen (j ⁻¹ᵁ V) := hV.preimage j
            have hjtz_eq : j (t z0) = genericPoint Z := by
              rw [← Scheme.Hom.comp_apply, ht, hη_z0, hξ]
            have hgenV : genericPoint Z ∈ V :=
              ((genericPoint_spec Z).mem_open_set_iff V.2).mpr ⟨hV_ne.choose, Set.mem_univ _, hV_ne.choose_spec⟩
            have htzV : t z0 ∈ j ⁻¹ᵁ V := by show j (t z0) ∈ V; rw [hjtz_eq]; exact hgenV
            have : Nonempty V := ⟨⟨genericPoint Z, hgenV⟩⟩
            have : Nonempty (j ⁻¹ᵁ V) := ⟨⟨t z0, htzV⟩⟩
            have : IsDomain Γ(Z, V) := inferInstance
            have : IsDomain Γ(Y, j ⁻¹ᵁ V) := inferInstance
            let A_loc := Γ(Z, V)
            let M_loc := Γ(Y, j ⁻¹ᵁ V)
            let : Algebra A_loc M_loc := (j.app V).hom.toAlgebra
            have hfin_V : Module.Finite A_loc M_loc := hfin_Y V hV
            have hint_V : Algebra.IsIntegral A_loc M_loc := Algebra.IsIntegral.of_finite A_loc M_loc
            let P_tz := (hW.primeIdealOf ⟨t z0, htzV⟩).asIdeal
            have hPtz_bot : P_tz = ⊥ := by
              rw [Submodule.eq_bot_iff]
              intro x hx
              by_contra hx0
              have hx_int : _root_.IsIntegral A_loc x := hint_V.isIntegral x
              let p : Polynomial A_loc := minpoly A_loc x
              have hp_monic : p.Monic := minpoly.monic hx_int
              have hp_eval : Polynomial.aeval x p = 0 := minpoly.aeval A_loc x
              have hpg0 : p.coeff 0 ≠ 0 := by
                intro h0
                obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
                have hqm : q.Monic := by
                  have hlead : (Polynomial.X * q).leadingCoeff = q.leadingCoeff := by
                    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
                  rw [Polynomial.Monic, Polynomial.leadingCoeff, ← hq] at *
                  exact hlead.symm.trans hp_monic
                have hqd : q.natDegree < p.natDegree := by
                  have h1 : p.natDegree = q.natDegree + 1 := by
                    rw [hq, Polynomial.natDegree_X_mul hqm.ne_zero]
                  omega
                have hqe : Polynomial.aeval x q = 0 := by
                  have h2 : Polynomial.aeval x (Polynomial.X * q) = 0 := hq ▸ hp_eval
                  rw [map_mul, Polynomial.aeval_X] at h2
                  exact (mul_eq_zero.mp h2).resolve_left hx0
                have hlt_deg : q.degree < p.degree := by
                  rw [Polynomial.degree_eq_natDegree hqm.ne_zero, Polynomial.degree_eq_natDegree hp_monic.ne_zero]
                  exact WithBot.coe_lt_coe.mpr hqd
                exact not_lt_of_ge (minpoly.min A_loc x hqm hqe) hlt_deg
              have hpe : Polynomial.eval₂ (j.app V).hom x p = 0 := by
                change Polynomial.eval₂ (algebraMap A_loc M_loc) x p = 0
                simpa [Polynomial.aeval_def] using hp_eval
              let d := p.natDegree
              have hpe_sum : (j.app V).hom (p.coeff 0) +
                  ∑ i ∈ Finset.range d, (j.app V).hom (p.coeff (i + 1)) * x ^ (i + 1) = 0 := by
                rw [Polynomial.eval₂_eq_sum_range' (f := (j.app V).hom) (Nat.lt_succ_self d)] at hpe
                rw [Finset.sum_range_succ', add_comm] at hpe
                simpa only [pow_zero, mul_one] using hpe
              have hx_pow : ∀ k : ℕ, x ^ (k + 1) ∈ P_tz := fun k => by
                induction k with
                | zero => rw [zero_add, pow_one]; exact hx
                | succ k ih => rw [pow_succ']; exact P_tz.mul_mem_left x ih
              have hsum_mem : ∑ i ∈ Finset.range d, (j.app V).hom (p.coeff (i + 1)) * x ^ (i + 1) ∈ P_tz := by
                refine Ideal.sum_mem P_tz fun i _ => P_tz.mul_mem_left _ (hx_pow i)
              have hg_mem : (j.app V).hom (p.coeff 0) ∈ P_tz := by
                have h0 : (j.app V).hom (p.coeff 0) =
                    -∑ i ∈ Finset.range d, (j.app V).hom (p.coeff (i + 1)) * x ^ (i + 1) :=
                  eq_neg_of_add_eq_zero_left hpe_sum
                rw [h0]
                exact P_tz.neg_mem hsum_mem
              have hpg_in : p.coeff 0 ∈ (hV.primeIdealOf ⟨j (t z0), htzV⟩).asIdeal := by
                let : Algebra Γ(Z, V) (Z.Os (j (t z0))) := Z.presheaf.algebra_section_stalk ⟨j (t z0), htzV⟩
                let : Algebra Γ(Y, j ⁻¹ᵁ V) (Y.Os (t z0)) := Y.presheaf.algebra_section_stalk ⟨t z0, htzV⟩
                have : IsLocalization.AtPrime (Z.Os (j (t z0))) (hV.primeIdealOf ⟨j (t z0), htzV⟩).asIdeal :=
                  hV.isLocalization_stalk ⟨j (t z0), htzV⟩
                have : IsLocalization.AtPrime (Y.Os (t z0)) P_tz := hW.isLocalization_stalk ⟨t z0, htzV⟩
                rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Z.Os (j (t z0))) (hV.primeIdealOf ⟨j (t z0), htzV⟩).asIdeal]
                rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
                intro hu
                have hY_u : IsUnit (j.mapOs (t z0) (algebraMap Γ(Z, V) (Z.Os (j (t z0))) (p.coeff 0))) := hu.map (j.mapOs (t z0))
                have hY_eq : j.mapOs (t z0) (algebraMap Γ(Z, V) (Z.Os (j (t z0))) (p.coeff 0)) =
                    algebraMap Γ(Y, j ⁻¹ᵁ V) (Y.Os (t z0)) ((j.app V).hom (p.coeff 0)) :=
                  j.mapOs_germOs V (t z0) htzV (p.coeff 0)
                rw [hY_eq] at hY_u
                have hY_max : algebraMap Γ(Y, j ⁻¹ᵁ V) (Y.Os (t z0)) ((j.app V).hom (p.coeff 0)) ∈ maximalIdeal (Y.Os (t z0)) :=
                  (IsLocalization.AtPrime.to_map_mem_maximal_iff (Y.Os (t z0)) P_tz ((j.app V).hom (p.coeff 0))).mpr hg_mem
                rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hY_max
                exact hY_max hY_u
              have hne_bf : ((Z.basicOpen (p.coeff 0) : Opens Z) : Set Z).Nonempty := by
                rw [Set.nonempty_iff_ne_empty]
                intro hemp
                have hbot : Z.basicOpen (p.coeff 0) = ⊥ := SetLike.coe_injective (by simpa using hemp)
                have hpre := hV.fromSpec_preimage_basicOpen (p.coeff 0)
                rw [hbot] at hpre
                have hpre_bot : hV.fromSpec ⁻¹ᵁ (⊥ : Z.Opens) = ⊥ := by ext z; simp
                rw [hpre_bot] at hpre
                have hnil : IsNilpotent (p.coeff 0) :=
                  (PrimeSpectrum.basicOpen_eq_bot_iff (p.coeff 0)).mp hpre.symm
                exact hpg0 hnil.eq_zero
              have hgen_bf : genericPoint Z ∈ Z.basicOpen (p.coeff 0) :=
                ((genericPoint_spec Z).mem_open_set_iff (Z.basicOpen (p.coeff 0)).2).mpr
                  ⟨hne_bf.choose, Set.mem_univ _, hne_bf.choose_spec⟩
              have hpre_bf := hV.fromSpec_preimage_basicOpen (p.coeff 0)
              have hnot_mem : (⟨(hV.primeIdealOf ⟨j (t z0), htzV⟩).asIdeal,
                  (hV.primeIdealOf ⟨j (t z0), htzV⟩).isPrime⟩ : PrimeSpectrum Γ(Z, V)) ∉
                  hV.fromSpec ⁻¹ᵁ Z.basicOpen (p.coeff 0) := by
                rw [hpre_bf]; exact fun hnot => hnot hpg_in
              have hw_bf : hV.fromSpec (hV.primeIdealOf ⟨j (t z0), htzV⟩) ∈ Z.basicOpen (p.coeff 0) := by
                rw [hV.fromSpec_primeIdealOf ⟨j (t z0), htzV⟩]
                change j (t z0) ∈ Z.basicOpen (p.coeff 0)
                rw [hjtz_eq]; exact hgen_bf
              exact hnot_mem hw_bf
            have hf_nmem : f ∉ P_tz := by rw [hPtz_bot]; exact hf0
            have hpre := hW.fromSpec_preimage_basicOpen f
            have hmem : (⟨P_tz, (hW.primeIdealOf ⟨t z0, htzV⟩).isPrime⟩ : PrimeSpectrum Γ(Y, j ⁻¹ᵁ V)) ∈
                hW.fromSpec ⁻¹ᵁ Y.basicOpen f := by
              rw [hpre]; exact hf_nmem
            have hw_bf : (hW.fromSpec (hW.primeIdealOf ⟨t z0, htzV⟩) : Y) ∈ Y.basicOpen f := hmem
            have h1 : hW.fromSpec (hW.primeIdealOf ⟨t z0, htzV⟩) = t z0 :=
              hW.fromSpec_primeIdealOf ⟨t z0, htzV⟩
            rw [h1] at hw_bf
            exact hw_bf
          have htz0_mem : ∀ (y : Y) (O : Y.Opens), y ∈ O → t z0 ∈ O := by
            intro y O hyO
            obtain ⟨V, hV, hjyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := j y) (U := ⊤) (Set.mem_univ (j y))
            have hW : IsAffineOpen (j ⁻¹ᵁ V) := hV.preimage j
            have hyW : y ∈ j ⁻¹ᵁ V := hjyV
            have : Nonempty (j ⁻¹ᵁ V) := ⟨⟨y, hyW⟩⟩
            have : IsDomain Γ(Y, j ⁻¹ᵁ V) := inferInstance
            obtain ⟨f, hf_le, hf_mem⟩ := hW.exists_basicOpen_le (V := O) ⟨y, hyO⟩ hyW
            have hy_bf : y ∈ Y.basicOpen f := hf_mem
            have hf0 : f ≠ 0 := fun h0 => by
              have hbot : Y.basicOpen f = ⊥ := by rw [h0]; exact Y.basicOpen_zero (j ⁻¹ᵁ V)
              rw [hbot] at hy_bf; exact hy_bf
            exact hf_le (htz0_bf V hV ⟨j y, hjyV⟩ f hf0)
          have hcl : closure ({t z0} : Set Y) = univ := by
            rw [eq_univ_iff_forall]
            intro y
            rw [mem_closure_iff]
            intro O hO htzO
            exact ⟨t z0, htz0_mem y ⟨O, hO⟩ htzO, Set.mem_singleton (t z0)⟩
          exact (show IsGenericPoint (t z0) univ from hcl).eq (genericPoint_spec Y)
        have hmul_inv : ∀ x : Y.Os (t z0), x ≠ 0 → ∃ y : Y.Os (t z0), x * y = 1 := by
          intro x hx
          let eF : Y.Os (t z0) ≃+* Y.Os (genericPoint Y) := stalkCongr htz0_gen
          let : Field (Y.Os (genericPoint Y)) := Y.fieldGeneric
          refine ⟨eF.symm (eF x)⁻¹, ?_⟩
          apply eF.injective
          rw [map_mul, eF.apply_symm_apply, mul_inv_cancel₀ (fun h0 => hx (eF.injective (h0.trans (map_zero _).symm))), map_one]
        have : Nontrivial ((Sp L).Os z0) :=
          ⟨⟨eSpL.symm 0, eSpL.symm 1, fun h => zero_ne_one (eSpL.symm.injective h)⟩⟩
        rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
        intro x hx
        by_contra hx0
        obtain ⟨y, hy⟩ := hmul_inv x hx0
        have h1 : t.mapOs z0 x * t.mapOs z0 y = 1 := by rw [← map_mul, hy, map_one]
        rw [show t.mapOs z0 x = 0 from hx, zero_mul] at h1
        exact zero_ne_one h1
      have hu' : (Y.presheaf.germ (j ⁻¹ᵁ U₀) (t z0) hz0_V).hom u₁ =
          (Y.presheaf.germ (j ⁻¹ᵁ U₀) (t z0) hz0_V).hom u₂ := by
        apply ht_mapOs_inj
        have hgt1 := t.mapOs_germOs (j ⁻¹ᵁ U₀) z0 hz0_V u₁
        have hgt2 := t.mapOs_germOs (j ⁻¹ᵁ U₀) z0 hz0_V u₂
        change t.mapOs z0 (Y.germOs (j ⁻¹ᵁ U₀) (t z0) hz0_V u₁) =
          t.mapOs z0 (Y.germOs (j ⁻¹ᵁ U₀) (t z0) hz0_V u₂)
        rw [hgt1, hgt2]
        apply eSpL.injective
        exact hu
      obtain ⟨W₀, hW₀, hw₀, hW₀V⟩ :=
        exists_isAffineOpen_mem_and_subset (x := t z0) (U := j ⁻¹ᵁ U₀) hz0_V
      have : Nonempty W₀ := ⟨⟨t z0, hw₀⟩⟩
      have : IsDomain Γ(Y, W₀) := inferInstance
      let P₀ := (hW₀.primeIdealOf ⟨t z0, hw₀⟩).asIdeal
      let : Algebra Γ(Y, W₀) (Y.Os (t z0)) := Y.presheaf.algebra_section_stalk ⟨t z0, hw₀⟩
      have : IsLocalization.AtPrime (Y.Os (t z0)) P₀ := hW₀.isLocalization_stalk ⟨t z0, hw₀⟩
      have hloc_inj0 : Function.Injective (algebraMap Γ(Y, W₀) (Y.Os (t z0))) :=
        IsLocalization.injective (Y.Os (t z0)) (M := P₀.primeCompl)
          (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr fun hx0 => hx (by rw [hx0]; exact P₀.zero_mem))
      let d₀ : Γ(Y, W₀) := (Y.presheaf.map (homOfLE hW₀V).op).hom (u₁ - u₂)
      have hd₀_map0 : algebraMap Γ(Y, W₀) (Y.Os (t z0)) d₀ = 0 := by
        have hgr := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res Y.presheaf (homOfLE hW₀V) (t z0) hw₀) (u₁ - u₂)
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hgr
        let : Algebra Γ(Y, j ⁻¹ᵁ U₀) (Y.Os (t z0)) := Y.presheaf.algebra_section_stalk ⟨t z0, hz0_V⟩
        have h0 : algebraMap Γ(Y, j ⁻¹ᵁ U₀) (Y.Os (t z0)) (u₁ - u₂) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr hu'
        exact hgr.trans h0
      obtain ⟨⟨a₀, ⟨s₁, hs₁⟩⟩, hsa₀⟩ := IsLocalization.surj P₀.primeCompl (algebraMap Γ(Y, W₀) (Y.Os (t z0)) d₀)
      dsimp only at hsa₀
      have hsa₀0 : algebraMap Γ(Y, W₀) (Y.Os (t z0)) a₀ = 0 := by
        rw [← hsa₀, hd₀_map0, zero_mul]
      have ha₀0 : a₀ = 0 := hloc_inj0 (hsa₀0.trans (map_zero _).symm)
      obtain ⟨⟨b₀, ⟨s₂, hs₂⟩⟩, hsb₀⟩ := IsLocalization.surj P₀.primeCompl (algebraMap Γ(Y, W₀) (Y.Os (t z0)) (s₁ * d₀))
      dsimp only at hsb₀
      have hsb₀0 : algebraMap Γ(Y, W₀) (Y.Os (t z0)) b₀ = 0 := by
        rw [← hsb₀, map_mul, hd₀_map0, mul_zero, zero_mul]
      have hb₀0 : b₀ = 0 := hloc_inj0 (hsb₀0.trans (map_zero _).symm)
      have hP₀_prime : P₀.IsPrime := (hW₀.primeIdealOf ⟨t z0, hw₀⟩).isPrime
      have hs12_nmem : s₂ * s₁ ∉ P₀ := fun hmem => by
        rcases hP₀_prime.mem_or_mem hmem with h2 | h1
        · exact hs₂ h2
        · exact hs₁ h1
      have hs12_nz : s₂ * s₁ ≠ 0 := fun h0 => hs12_nmem (h0 ▸ P₀.zero_mem)
      have hO_ne : (Y.basicOpen (s₂ * s₁) : Set Y).Nonempty := by
        refine ⟨t z0, ?_⟩
        have hpre := hW₀.fromSpec_preimage_basicOpen (s₂ * s₁)
        have hmem : (⟨P₀, hP₀_prime⟩ : PrimeSpectrum Γ(Y, W₀)) ∈
            hW₀.fromSpec ⁻¹ᵁ Y.basicOpen (s₂ * s₁) := by
          rw [hpre]; exact hs12_nmem
        have hw_bf : (hW₀.fromSpec (hW₀.primeIdealOf ⟨t z0, hw₀⟩) : Y) ∈ Y.basicOpen (s₂ * s₁) := hmem
        have h1 : hW₀.fromSpec (hW₀.primeIdealOf ⟨t z0, hw₀⟩) = t z0 :=
          hW₀.fromSpec_primeIdealOf ⟨t z0, hw₀⟩
        rw [h1] at hw_bf
        exact hw_bf
      have hO_le_V : Y.basicOpen (s₂ * s₁) ≤ j ⁻¹ᵁ U₀ := le_trans (Y.basicOpen_le _) hW₀V
      have hO_zero : (Y.presheaf.map (homOfLE hO_le_V).op).hom (u₁ - u₂) = 0 := by
        have hle_OW : Y.basicOpen (s₂ * s₁) ≤ W₀ := Y.basicOpen_le _
        have hmap_eq : (Y.presheaf.map (homOfLE hO_le_V).op).hom (u₁ - u₂) =
            (Y.presheaf.map (homOfLE hle_OW).op).hom d₀ := by
          have h1 := ConcreteCategory.congr_hom
            (Y.presheaf.map_comp (homOfLE hW₀V).op (homOfLE hle_OW).op) (u₁ - u₂)
          simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
          exact h1
        rw [hmap_eq]
        have hpre_bf := hW₀.fromSpec_preimage_basicOpen (s₂ * s₁)
        have hmem_bf : (⟨P₀, hP₀_prime⟩ : PrimeSpectrum Γ(Y, W₀)) ∈
            hW₀.fromSpec ⁻¹ᵁ Y.basicOpen (s₂ * s₁) := by
          rw [hpre_bf]; exact hs12_nmem
        let w_pt : Y := hW₀.fromSpec ⟨P₀, hP₀_prime⟩
        have hw₀_W : w_pt ∈ W₀ :=
          SetLike.mem_coe.mp (hW₀.range_fromSpec ▸ (⟨⟨P₀, hP₀_prime⟩, rfl⟩ : w_pt ∈ Set.range hW₀.fromSpec))
        have hw₀_eq : w_pt = t z0 := hW₀.fromSpec_primeIdealOf ⟨t z0, hw₀⟩
        have hw_mem_O : w_pt ∈ Y.basicOpen (s₂ * s₁) := hmem_bf
        have : Nonempty (Y.basicOpen (s₂ * s₁)) := ⟨⟨w_pt, hw_mem_O⟩⟩
        have : IsDomain Γ(Y, Y.basicOpen (s₂ * s₁)) := inferInstance
        have hinj_OW : Function.Injective (Y.presheaf.map (homOfLE hle_OW).op).hom := by
          have := hW₀.isLocalization_basicOpen (s₂ * s₁)
          exact IsLocalization.injective (M := Submonoid.powers (s₂ * s₁))
            Γ(Y, Y.basicOpen (s₂ * s₁)) (fun s hs => by
              obtain ⟨m, rfl⟩ := hs
              exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero m hs12_nz))
        refine (congrArg (Y.presheaf.map (homOfLE hle_OW).op).hom (hinj_OW ?_)).trans (map_zero _)
        rw [map_zero]
        have hinj_O : Function.Injective (Y.presheaf.germ (Y.basicOpen (s₂ * s₁)) w_pt hw_mem_O).hom := by
          let PO := ((hW₀.basicOpen (s₂ * s₁)).primeIdealOf ⟨w_pt, hw_mem_O⟩).asIdeal
          let _ : Algebra Γ(Y, Y.basicOpen (s₂ * s₁)) (Y.Os w_pt) :=
            Y.presheaf.algebra_section_stalk ⟨w_pt, hw_mem_O⟩
          have _ : IsLocalization.AtPrime (Y.Os w_pt) PO :=
            (hW₀.basicOpen (s₂ * s₁)).isLocalization_stalk ⟨w_pt, hw_mem_O⟩
          exact IsLocalization.injective (Y.Os w_pt) (M := PO.primeCompl)
            (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr fun hx0 => hx (by rw [hx0]; exact PO.zero_mem))
        apply hinj_O
        rw [map_zero]
        have hgr := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res Y.presheaf (homOfLE hle_OW) w_pt hw_mem_O) d₀
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hgr
        rw [hgr]
        have haux : ∀ (w : Y) (hw : w = t z0) (hwW : w ∈ W₀),
            (Y.presheaf.germ W₀ w hwW).hom d₀ =
              (stalkCongr hw.symm).toRingHom (algebraMap Γ(Y, W₀) (Y.Os (t z0)) d₀) := by
          rintro _ rfl _; rfl
        rw [haux w_pt hw₀_eq hw₀_W, hd₀_map0]
        exact (map_zero _).trans rfl
      classical
      let cov : Y → Y.Opens := fun y =>
        if hy : y ∈ j ⁻¹ᵁ U₀ then
          (exists_isAffineOpen_mem_and_subset (x := y) (U := j ⁻¹ᵁ U₀) hy).choose
        else ⊥
      have hcov_le : ∀ y : Y, cov y ≤ j ⁻¹ᵁ U₀ := fun y => by
        by_cases hy : y ∈ j ⁻¹ᵁ U₀ <;> simp only [cov, hy, ↓reduceDIte]
        · exact (exists_isAffineOpen_mem_and_subset (x := y) (U := j ⁻¹ᵁ U₀) hy).choose_spec.2.2
        · exact bot_le
      have hcov_aff : ∀ y : Y, y ∈ j ⁻¹ᵁ U₀ → IsAffineOpen (cov y) := fun y hy => by
        simp only [cov, hy, ↓reduceDIte]
        exact (exists_isAffineOpen_mem_and_subset (x := y) (U := j ⁻¹ᵁ U₀) hy).choose_spec.1
      have hcov_mem : ∀ y : Y, y ∈ j ⁻¹ᵁ U₀ → y ∈ cov y := fun y hy => by
        simp only [cov, hy, ↓reduceDIte]
        exact (exists_isAffineOpen_mem_and_subset (x := y) (U := j ⁻¹ᵁ U₀) hy).choose_spec.2.1
      have hcov_sup : iSup cov = j ⁻¹ᵁ U₀ := le_antisymm (iSup_le hcov_le) (fun y hy => Opens.mem_iSup.mpr ⟨y, hcov_mem y hy⟩)
      have hsub0 : u₁ - u₂ = 0 := by
        let f_cov : Γ(Y, j ⁻¹ᵁ U₀) →+* Γ(Y, iSup cov) :=
          (Y.presheaf.map (eqToIso hcov_sup).op.hom).hom
        let g_cov : Γ(Y, iSup cov) →+* Γ(Y, j ⁻¹ᵁ U₀) :=
          (Y.presheaf.map (eqToIso hcov_sup.symm).op.hom).hom
        have hcomp_id : g_cov (f_cov (u₁ - u₂)) = u₁ - u₂ := by
          have h1 : Y.presheaf.map (eqToIso hcov_sup).op.hom ≫ Y.presheaf.map (eqToIso hcov_sup.symm).op.hom = 𝟙 _ := by
            rw [← Y.presheaf.map_comp]
            have h2 : (eqToIso hcov_sup).op.hom ≫ (eqToIso hcov_sup.symm).op.hom = 𝟙 _ :=
              Iso.hom_inv_id (eqToIso hcov_sup).op
            rw [h2, Y.presheaf.map_id]
          exact ConcreteCategory.congr_hom h1 (u₁ - u₂)
        have hsub0' : f_cov (u₁ - u₂) = f_cov 0 := by
          rw [map_zero, show f_cov (u₁ - u₂) = f_cov u₁ - f_cov u₂ from map_sub f_cov u₁ u₂]
          refine TopCat.Sheaf.eq_of_locally_eq (F := Y.sheaf) cov (f_cov u₁ - f_cov u₂) 0 fun y => ?_
          rw [map_zero]
          by_cases hy : y ∈ j ⁻¹ᵁ U₀
          · have hW := hcov_aff y hy
            have hyW := hcov_mem y hy
            have hWV := hcov_le y
            have hW_ne : ((cov y : Set Y) ∩ (Y.basicOpen (s₂ * s₁) : Set Y)).Nonempty := by
              refine ⟨genericPoint Y, ?_⟩
              exact ⟨((genericPoint_spec Y).mem_open_set_iff (cov y).2).mpr ⟨y, Set.mem_univ _, hyW⟩,
                ((genericPoint_spec Y).mem_open_set_iff (Y.basicOpen (s₂ * s₁)).2).mpr
                  ⟨hO_ne.choose, Set.mem_univ _, hO_ne.choose_spec⟩⟩
            obtain ⟨z, hzW, hzO⟩ := hW_ne
            have hzV : z ∈ j ⁻¹ᵁ U₀ := hWV hzW
            have : Nonempty (cov y) := ⟨⟨z, hzW⟩⟩
            have : IsDomain Γ(Y, cov y) := inferInstance
            let dz : Γ(Y, cov y) := (Y.sheaf.obj.map (Opens.leSupr cov y).op).hom (f_cov u₁ - f_cov u₂)
            have hdz0 : dz = 0 := by
              let Pz := (hW.primeIdealOf ⟨z, hzW⟩).asIdeal
              let _ : Algebra Γ(Y, cov y) (Y.Os z) := Y.presheaf.algebra_section_stalk ⟨z, hzW⟩
              have _ : IsLocalization.AtPrime (Y.Os z) Pz := hW.isLocalization_stalk ⟨z, hzW⟩
              have hloc_z : Function.Injective (algebraMap Γ(Y, cov y) (Y.Os z)) :=
                IsLocalization.injective (Y.Os z) (M := Pz.primeCompl)
                  (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr fun hx0 => hx (by rw [hx0]; exact Pz.zero_mem))
              have hmap_z0 : algebraMap Γ(Y, cov y) (Y.Os z) dz = 0 := by
                change (Y.presheaf.germ (cov y) z hzW).hom dz = 0
                have hz_sup : z ∈ iSup cov := le_of_eq hcov_sup.symm hzV
                have hgr1 := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res Y.presheaf (Opens.leSupr cov y) z hzW)
                  (f_cov u₁ - f_cov u₂)
                have hgr2 := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res Y.presheaf (homOfLE hO_le_V) z hzO)
                  (u₁ - u₂)
                simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hgr1 hgr2
                have hgr3 := ConcreteCategory.congr_hom
                  (TopCat.Presheaf.germ_res Y.presheaf (homOfLE (le_of_eq hcov_sup.symm)) z hzV)
                  (f_cov (u₁ - u₂))
                simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hgr3
                have hgr_eq : (Y.presheaf.germ (cov y) z hzW).hom dz =
                    (Y.presheaf.germ (j ⁻¹ᵁ U₀) z hzV).hom (u₁ - u₂) := by
                  change (Y.presheaf.germ (cov y) z hzW).hom
                    ((Y.presheaf.map (Opens.leSupr cov y).op).hom (f_cov u₁ - f_cov u₂)) = _
                  rw [hgr1]
                  have hf_eq :
                      (Y.presheaf.map (homOfLE (le_of_eq hcov_sup.symm)).op).hom (f_cov (u₁ - u₂)) =
                        u₁ - u₂ := by
                    dsimp only [f_cov]
                    have h1' : Y.presheaf.map (eqToIso hcov_sup).op.hom ≫
                        Y.presheaf.map (homOfLE (le_of_eq hcov_sup.symm)).op = 𝟙 _ := by
                      rw [← Y.presheaf.map_comp]
                      have h2' : (eqToIso hcov_sup).op.hom ≫
                          (homOfLE (le_of_eq hcov_sup.symm)).op = 𝟙 _ := by
                        ext; simp
                      rw [h2', Y.presheaf.map_id]
                    exact ConcreteCategory.congr_hom h1' (u₁ - u₂)
                  rw [hf_eq] at hgr3
                  simpa only [map_sub] using hgr3.symm
                rw [hgr_eq, ← hgr2]
                change (Y.presheaf.germ (Y.basicOpen (s₂ * s₁)) z hzO).hom
                  ((Y.presheaf.map (homOfLE hO_le_V).op).hom (u₁ - u₂)) = 0
                rw [hO_zero, map_zero]
              obtain ⟨⟨az, ⟨cz, hcz⟩⟩, hcz_eq⟩ := IsLocalization.surj Pz.primeCompl (algebraMap Γ(Y, cov y) (Y.Os z) dz)
              dsimp only at hcz_eq
              rw [hmap_z0, zero_mul] at hcz_eq
              have haz0 : az = 0 := hloc_z (hcz_eq.symm.trans (map_zero (algebraMap Γ(Y, cov y) (Y.Os z))).symm)
              obtain ⟨⟨bz, ⟨cz2, hcz2⟩⟩, hcz2_eq⟩ := IsLocalization.surj Pz.primeCompl (algebraMap Γ(Y, cov y) (Y.Os z) (cz * dz))
              dsimp only at hcz2_eq
              have hcz2_alg : algebraMap Γ(Y, cov y) (Y.Os z) dz *
                  (algebraMap Γ(Y, cov y) (Y.Os z) cz * algebraMap Γ(Y, cov y) (Y.Os z) cz2) =
                  algebraMap Γ(Y, cov y) (Y.Os z) bz := by
                rw [← hcz2_eq, map_mul]; ring
              rw [map_mul, hmap_z0, mul_zero, zero_mul] at hcz2_eq
              have hbz0 : bz = 0 := hloc_z (hcz2_eq.symm.trans (map_zero (algebraMap Γ(Y, cov y) (Y.Os z))).symm)
              rw [hbz0, map_zero] at hcz2_alg
              obtain ⟨u1, hu1⟩ := IsLocalization.map_units (Y.Os z) ⟨cz, hcz⟩
              obtain ⟨u2, hu2⟩ := IsLocalization.map_units (Y.Os z) ⟨cz2, hcz2⟩
              have hu1' : (↑u1 : Y.Os z) = algebraMap Γ(Y, cov y) (Y.Os z) cz := hu1
              have hu2' : (↑u2 : Y.Os z) = algebraMap Γ(Y, cov y) (Y.Os z) cz2 := hu2
              rw [← hu1', ← hu2', ← Units.val_mul] at hcz2_alg
              refine hloc_z ?_
              rw [map_zero]
              calc algebraMap Γ(Y, cov y) (Y.Os z) dz
                  = algebraMap Γ(Y, cov y) (Y.Os z) dz * (↑(u1 * u2) * ↑(u1 * u2)⁻¹) := by
                      rw [Units.mul_inv, mul_one]
                _ = (algebraMap Γ(Y, cov y) (Y.Os z) dz * ↑(u1 * u2)) * ↑(u1 * u2)⁻¹ := by ring
                _ = 0 := by rw [hcz2_alg, zero_mul]
            exact hdz0
          · have hbot : cov y = ⊥ := by simp only [cov, hy, ↓reduceDIte]
            have hsub_bot : Subsingleton Γ(Y, ⊥) := inferInstance
            exact @Subsingleton.elim Γ(Y, cov y) (hbot ▸ hsub_bot) _ _
        rw [hsub0', map_zero f_cov, map_zero g_cov] at hcomp_id
        exact hcomp_id.symm
      exact sub_eq_zero.mp hsub0
    have hB_ic : ∀ u : Γ(Y, j ⁻¹ᵁ U₀), ∃ a : Γ(Z, U₀), (j.app U₀).hom a = u := by
      intro u
      obtain ⟨p, hpm, hpe⟩ := (Algebra.IsIntegral.of_finite Γ(Z, U₀) Γ(Y, j ⁻¹ᵁ U₀)).isIntegral u
      have hu_L : _root_.IsIntegral Γ(Z, U₀) (ψ₀ u) := by
        refine ⟨p, hpm, ?_⟩
        have h1 := congrArg ψ₀ hpe
        rw [map_zero, Polynomial.hom_eval₂] at h1
        have hcomp : ψ₀.comp (algebraMap Γ(Z, U₀) Γ(Y, j ⁻¹ᵁ U₀)) = algebraMap Γ(Z, U₀) L := by
          ext a; exact hψ₀_Z a
        rwa [hcomp] at h1
      obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff L).mp ‹IsIntegrallyClosed Γ(Z, U₀)› hu_L
      exact ⟨a, hψ₀_inj ((hψ₀_Z a).trans ha)⟩
    exact (ConcreteCategory.isIso_iff_bijective (j.app U₀)).mpr
      ⟨fun a b h => hj_inj h, fun u => by obtain ⟨a, ha⟩ := hB_ic u; exact ⟨a, ha⟩⟩
  -- Step 2: For ANY affine open `U` of `Z`, `IsIso (j.app U)`.
  have hiso_all : ∀ (U : Z.Opens) (hU : IsAffineOpen U), IsIso (j.app U) := by
    intro U hU
    by_cases hne : (U : Set Z).Nonempty
    · have : Nonempty U := hne.to_subtype
      have : IsDomain Γ(Z, U) := inferInstance
      have : IsIntegrallyClosed Γ(Z, U) := isIntegrallyClosed_sections_of_regular hreg U hU
      obtain ⟨z0, hy0, ⟨y0, hy0_eq⟩⟩ := j.denseRange.inter_open_nonempty (U : Set Z) U.2 hne
      have : Nonempty (j ⁻¹ᵁ U) := ⟨⟨y0, by change j y0 ∈ U; rw [hy0_eq]; exact hy0⟩⟩
      have : IsDomain Γ(Y, j ⁻¹ᵁ U) := inferInstance
      let : Algebra Γ(Z, U) Γ(Y, j ⁻¹ᵁ U) := (j.app U).hom.toAlgebra
      have hfin_U : Module.Finite Γ(Z, U) Γ(Y, j ⁻¹ᵁ U) := hfin_Y U hU
      have hj_inj : Function.Injective (j.app U).hom := j.app_injective U
      obtain ⟨U₀, hU₀, hξU₀, -⟩ :=
        exists_isAffineOpen_mem_and_subset (x := ξ) (U := (⊤ : Z.Opens)) (Set.mem_univ _)
      have : IsIso (j.app U₀) := hiso_at_ξ U₀ hU₀ hξU₀
      have : IsIso (j ∣_ U₀) :=
        (isIso_morphismRestrict_iff_isIso_app (f := j) hU₀).mpr this
      have hξU : ξ ∈ U := by
        rw [hξ]
        exact ((genericPoint_spec Z).mem_open_set_iff U.2).mpr ⟨hne.choose, Set.mem_univ _, hne.choose_spec⟩
      obtain ⟨f, hf_le, hf_mem⟩ := hU.exists_basicOpen_le (V := U ⊓ U₀) ⟨ξ, ⟨hξU, hξU₀⟩⟩ hξU
      have hbf_U : IsAffineOpen (Z.basicOpen f) := hU.basicOpen f
      have hf_le_U₀ : Z.basicOpen f ≤ U₀ := le_trans hf_le inf_le_right
      have hf0 : f ≠ 0 := fun h0 => by
        have hbot : Z.basicOpen f = ⊥ := by rw [h0]; exact Z.basicOpen_zero U
        rw [hbot] at hf_mem; exact hf_mem
      have hiso_bf : IsIso (j.app (Z.basicOpen f)) := by
        let W := Z.basicOpen f
        let V₀ : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ W
        have himg : U₀.ι ''ᵁ V₀ = W := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hz; exact ⟨⟨z, hf_le_U₀ hz⟩, hz, rfl⟩
        have : IsIso ((j ∣_ U₀) ∣_ V₀) := inferInstance
        have : IsIso (j ∣_ W) :=
          (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
            (morphismRestrictRestrict j U₀ V₀ ≪≫ morphismRestrictEq j himg)).mp this
        exact (isIso_morphismRestrict_iff_isIso_app (f := j) hbf_U).mp this
      have : IsIso (j.app (Z.basicOpen f)) := hiso_bf
      have hjf_inj : Function.Injective (j.app (Z.basicOpen f)).hom :=
        j.app_injective (Z.basicOpen f)
      have hf_nz_Y : (j.app U).hom f ≠ 0 := fun h0 =>
        hf0 (hj_inj (h0.trans (map_zero _).symm))
      have hB_surj : ∀ u : Γ(Y, j ⁻¹ᵁ U), ∃ a : Γ(Z, U), (j.app U).hom a = u := by
        intro u
        let A := Γ(Z, U)
        let B := Γ(Y, j ⁻¹ᵁ U)
        have hle_bf : Z.basicOpen f ≤ U := le_trans hf_le inf_le_left
        have hle_Y : j ⁻¹ᵁ (Z.basicOpen f) ≤ j ⁻¹ᵁ U := j.preimage_mono hle_bf
        obtain ⟨p, hpm, hpe⟩ := (Algebra.IsIntegral.of_finite A B).isIntegral u
        let u_bf : Γ(Y, j ⁻¹ᵁ (Z.basicOpen f)) := (Y.presheaf.map (homOfLE hle_Y).op).hom u
        let v : Γ(Z, Z.basicOpen f) := (inv (j.app (Z.basicOpen f))).hom u_bf
        have hv_eq : (j.app (Z.basicOpen f)).hom v = u_bf :=
          ConcreteCategory.congr_hom (IsIso.inv_hom_id (j.app (Z.basicOpen f))) u_bf
        have hv_int_A : _root_.IsIntegral A v := by
          refine ⟨p, hpm, ?_⟩
          apply hjf_inj
          rw [map_zero, Polynomial.hom_eval₂, hv_eq]
          have hcomp : (j.app (Z.basicOpen f)).hom.comp (algebraMap A (Γ(Z, Z.basicOpen f))) =
              ((Y.presheaf.map (homOfLE hle_Y).op).hom).comp (j.app U).hom := by
            ext a
            exact ConcreteCategory.congr_hom (j.naturality (homOfLE hle_bf).op) a
          dsimp only [u_bf]
          rw [hcomp, ← Polynomial.hom_eval₂]
          change (Y.presheaf.map (homOfLE hle_Y).op).hom (Polynomial.eval₂ (algebraMap A B) u p) = 0
          rw [hpe, map_zero]
        have : IsLocalization.Away f Γ(Z, Z.basicOpen f) := hU.isLocalization_basicOpen f
        have hg_units : ∀ y : Submonoid.powers f,
            IsUnit ((algebraMap A (FractionRing A)) (y : A)) := fun ⟨s, hs⟩ => by
          obtain ⟨k, rfl⟩ := hs
          exact IsLocalization.map_units (FractionRing A)
            ⟨f ^ k, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hf0)⟩
        let g_bf : Γ(Z, Z.basicOpen f) →+* FractionRing A :=
          IsLocalization.lift (M := Submonoid.powers f) (S := Γ(Z, Z.basicOpen f)) hg_units
        have hg_bf_A : ∀ a : A, g_bf (algebraMap A Γ(Z, Z.basicOpen f) a) = algebraMap A (FractionRing A) a :=
          fun a => IsLocalization.lift_eq hg_units a
        have hg_bf_inj : Function.Injective g_bf := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          obtain ⟨⟨a, ⟨s, hs⟩⟩, hax⟩ := IsLocalization.surj (Submonoid.powers f) x
          obtain ⟨k, rfl⟩ := hs
          dsimp only at hax
          have h1 : g_bf (algebraMap A Γ(Z, Z.basicOpen f) a) = 0 := by
            rw [← hax, map_mul, hx, zero_mul]
          rw [hg_bf_A] at h1
          have ha0 : a = 0 := IsFractionRing.injective A (FractionRing A) (h1.trans (map_zero _).symm)
          rw [ha0, map_zero] at hax
          have : Nonempty (Z.basicOpen f) := ⟨⟨ξ, hf_mem⟩⟩
          have : IsDomain Γ(Z, Z.basicOpen f) := inferInstance
          have hfk_nz : algebraMap A Γ(Z, Z.basicOpen f) (f ^ k) ≠ 0 := by
            intro h0
            apply pow_ne_zero k hf0
            apply hj_inj
            rw [map_zero]
            have hle_Y' : Y.basicOpen ((j.app U).hom f) ≤ j ⁻¹ᵁ U := Y.basicOpen_le _
            have h1 := ConcreteCategory.congr_hom (j.naturality (homOfLE hle_bf).op) (f ^ k)
            simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
            have h0' : (Z.presheaf.map (homOfLE hle_bf).op).hom (f ^ k) = 0 := h0
            have h2 : (Y.presheaf.map (homOfLE hle_Y').op).hom ((j.app U).hom (f ^ k)) = 0 := by
              have hpbf : j ⁻¹ᵁ Z.basicOpen f = Y.basicOpen ((j.app U).hom f) := j.preimage_basicOpen f
              have h1'' : (Y.presheaf.map ((Opens.map j.base).map (homOfLE hle_bf).op.unop).op).hom
                  ((j.app U).hom (f ^ k)) = 0 := by
                rw [← h1, h0', map_zero]
              have hEq : ∀ (W : Y.Opens) (hW : W = j ⁻¹ᵁ Z.basicOpen f) (hle : W ≤ j ⁻¹ᵁ U),
                  (Y.presheaf.map (homOfLE hle).op).hom ((j.app U).hom (f ^ k)) = 0 := by
                rintro _ rfl hle
                have hmor : (homOfLE hle).op = ((Opens.map j.base).map (homOfLE hle_bf).op.unop).op :=
                  Subsingleton.elim _ _
                rw [hmor]; exact h1''
              exact hEq _ hpbf.symm hle_Y'
            have hinj_loc : Function.Injective (algebraMap Γ(Y, j ⁻¹ᵁ U) Γ(Y, Y.basicOpen ((j.app U).hom f))) := by
              have := (hU.preimage j).isLocalization_basicOpen ((j.app U).hom f)
              exact IsLocalization.injective (M := Submonoid.powers ((j.app U).hom f))
                Γ(Y, Y.basicOpen ((j.app U).hom f)) (fun s hs => by
                  obtain ⟨m, rfl⟩ := hs
                  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero m hf_nz_Y))
            exact hinj_loc (h2.trans (map_zero _).symm)
          exact (mul_eq_zero.mp hax).resolve_right hfk_nz
        let g_alg : Γ(Z, Z.basicOpen f) →ₐ[A] FractionRing A :=
          { toRingHom := g_bf, commutes' := hg_bf_A }
        have hv_FA_int : _root_.IsIntegral A (g_bf v) := hv_int_A.map g_alg
        obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp ‹IsIntegrallyClosed A› hv_FA_int
        have hvb : v = algebraMap A Γ(Z, Z.basicOpen f) b :=
          (hg_bf_inj ((hg_bf_A b).trans hb)).symm
        have hu_eq_bf : u_bf = (Y.presheaf.map (homOfLE hle_Y).op).hom ((j.app U).hom b) := by
          rw [← hv_eq, hvb]
          exact ConcreteCategory.congr_hom (j.naturality (homOfLE hle_bf).op) b
        have hu_eq : u = (j.app U).hom b := by
          let : Algebra Γ(Y, j ⁻¹ᵁ U) Γ(Y, j ⁻¹ᵁ (Z.basicOpen f)) :=
            (Y.presheaf.map (homOfLE hle_Y).op).hom.toAlgebra
          have hpb : Y.basicOpen ((j.app U).hom f) = j ⁻¹ᵁ (Z.basicOpen f) :=
            (j.preimage_basicOpen f).symm
          have hB_inj : Function.Injective ((Y.presheaf.map (homOfLE hle_Y).op).hom) := by
            have h1 := (hU.preimage j).isLocalization_basicOpen ((j.app U).hom f)
            have hinj_loc : Function.Injective (algebraMap Γ(Y, j ⁻¹ᵁ U) Γ(Y, Y.basicOpen ((j.app U).hom f))) :=
              IsLocalization.injective (M := Submonoid.powers ((j.app U).hom f))
                Γ(Y, Y.basicOpen ((j.app U).hom f)) (fun s hs => by
                  obtain ⟨m, rfl⟩ := hs
                  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero m hf_nz_Y))
            intro x₁ x₂ hx
            apply hinj_loc
            have hcomm_res : ∀ x : Γ(Y, j ⁻¹ᵁ U),
                (algebraMap Γ(Y, j ⁻¹ᵁ U) Γ(Y, Y.basicOpen ((j.app U).hom f)) x) =
                ((Y.presheaf.map (eqToHom hpb).op).hom) ((Y.presheaf.map (homOfLE hle_Y).op).hom x) := by
              intro x
              exact ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE hle_Y).op (eqToHom hpb).op) x
            rw [hcomm_res x₁, hcomm_res x₂, hx]
          exact hB_inj hu_eq_bf
        exact ⟨b, hu_eq.symm⟩
      exact (ConcreteCategory.isIso_iff_bijective (j.app U)).mpr
        ⟨fun a b h => hj_inj h, fun u => by obtain ⟨a, ha⟩ := hB_surj u; exact ⟨a, ha⟩⟩
    · have : Subsingleton Γ(Z, U) := ⟨fun a b =>
        TopCat.Presheaf.section_ext Z.sheaf U a b (fun x hx => (hne ⟨x, hx⟩).elim)⟩
      have : Subsingleton Γ(Y, j ⁻¹ᵁ U) := ⟨fun a b =>
        TopCat.Presheaf.section_ext Y.sheaf (j ⁻¹ᵁ U) a b (fun x hx => (hne ⟨j x, hx⟩).elim)⟩
      exact (ConcreteCategory.isIso_iff_bijective (j.app U)).mpr
        ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  have hopen : IsOpenImmersion j :=
    IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
      (fun U : Z.affineOpens => U.1)
      (by rw [iSup_affineOpens_eq_top]; exact Set.subset_univ _)
      fun ⟨U, hU⟩ => by
        have : IsIso (j.app U) := hiso_all U hU
        have : IsIso (j ∣_ U) := (isIso_morphismRestrict_iff_isIso_app (f := j) hU).mpr this
        exact inferInstance
  have hsurj : AlgebraicGeometry.Surjective j := ⟨fun z => by
    obtain ⟨U, hU, hzU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := z) (U := (⊤ : Z.Opens)) (Set.mem_univ _)
    have : IsIso (j.app U) := hiso_all U hU
    have : IsIso (j ∣_ U) := (isIso_morphismRestrict_iff_isIso_app (f := j) hU).mpr this
    let eU : (j ⁻¹ᵁ U : Y.Opens).toScheme ≅ (U : Z.Opens).toScheme := asIso (j ∣_ U)
    let zU : (U : Z.Opens).toScheme := ⟨z, hzU⟩
    let pt : (j ⁻¹ᵁ U : Y.Opens).toScheme := eU.inv zU
    let y : Y := pt.1
    have hy : j y = z := by
      have h1 : (j ∣_ U) pt = zU :=
        congrArg (fun ψ : (U : Z.Opens).toScheme ⟶ (U : Z.Opens).toScheme => ψ zU) eU.inv_hom_id
      simpa [y, zU] using congrArg Subtype.val h1
    exact ⟨y, hy⟩⟩
  exact (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨hopen, hsurj⟩

set_option maxHeartbeats 1600000 in
private lemma ker_subscheme_le_of_periodic
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (T : Closeds X) (I : X.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    (hI : I = vanishingIdeal T)
    (fa : X ⟶ X) [IsAffineHom fa] (hrange_g : ∀ z : I.subscheme, (I.subschemeι ≫ fa) z ∈ (T : Set X)) :
    I.subschemeι.ker ≤ (I.subschemeι ≫ fa).ker := by
  classical
  let g : I.subscheme ⟶ X := I.subschemeι ≫ fa
  rw [show I.subschemeι.ker = I from ker_subschemeι I]
  refine (Scheme.IdealSheafData.le_ofIdeals_iff (I := I) (J := fun U => RingHom.ker (g.app U).hom)).mpr ?_
  intro U s hs
  rw [hI, Scheme.IdealSheafData.vanishingIdeal_ideal] at hs
  have hWU : IsAffineOpen (g ⁻¹ᵁ U.1) := U.2.preimage g
  let cov : I.subscheme → I.subscheme.Opens := fun z =>
    if hz : z ∈ g ⁻¹ᵁ U.1 then
      (exists_isAffineOpen_mem_and_subset (x := z) (U := g ⁻¹ᵁ U.1) hz).choose
    else ⊥
  have hcov_le : ∀ z ∈ g ⁻¹ᵁ U.1, cov z ≤ g ⁻¹ᵁ U.1 := fun z hz => by
    simp only [cov, hz, ↓reduceDIte]
    exact (exists_isAffineOpen_mem_and_subset (x := z) (U := g ⁻¹ᵁ U.1) hz).choose_spec.2.2
  have hcov_aff : ∀ z ∈ g ⁻¹ᵁ U.1, IsAffineOpen (cov z) := fun z hz => by
    simp only [cov, hz, ↓reduceDIte]
    exact (exists_isAffineOpen_mem_and_subset (x := z) (U := g ⁻¹ᵁ U.1) hz).choose_spec.1
  have hcov_mem : ∀ z ∈ g ⁻¹ᵁ U.1, z ∈ cov z := fun z hz => by
    simp only [cov, hz, ↓reduceDIte]
    exact (exists_isAffineOpen_mem_and_subset (x := z) (U := g ⁻¹ᵁ U.1) hz).choose_spec.2.1
  have hcov_sup : iSup cov = g ⁻¹ᵁ U.1 := by
    refine le_antisymm (iSup_le fun z => ?_) (fun z hz => Opens.mem_iSup.mpr ⟨z, hcov_mem z hz⟩)
    by_cases hz : z ∈ g ⁻¹ᵁ U.1
    · exact hcov_le z hz
    · simp only [cov, hz, ↓reduceDIte]; exact bot_le
  change (g.app U.1).hom s = 0
  have h0 : (I.subscheme.presheaf.map (eqToIso hcov_sup).op.hom).hom ((g.app U.1).hom s) = 0 := by
    refine TopCat.Sheaf.eq_of_locally_eq (F := I.subscheme.sheaf) cov
      ((I.subscheme.presheaf.map (eqToIso hcov_sup).op.hom).hom ((g.app U.1).hom s)) 0 fun z => ?_
    by_cases hz : z ∈ g ⁻¹ᵁ U.1
    · have hV := hcov_aff z hz
      have hVU := hcov_le z hz
      let φ : Γ(X, U.1) →+* Γ(I.subscheme, cov z) :=
        (I.subscheme.presheaf.map (homOfLE hVU).op).hom.comp (g.app U.1).hom
      have hres_eq : (I.subscheme.presheaf.map (Opens.leSupr cov z).op).hom
          ((I.subscheme.presheaf.map (eqToIso hcov_sup).op.hom).hom ((g.app U.1).hom s)) =
          φ s := by
        change (I.subscheme.presheaf.map _).hom ((I.subscheme.presheaf.map _).hom ((g.app U.1).hom s)) =
          (I.subscheme.presheaf.map _).hom ((g.app U.1).hom s)
        rw [← ConcreteCategory.comp_apply, ← I.subscheme.presheaf.map_comp]
        rfl
      change (I.subscheme.presheaf.map (Opens.leSupr cov z).op).hom
          ((I.subscheme.presheaf.map (eqToIso hcov_sup).op.hom).hom ((g.app U.1).hom s)) =
        (I.subscheme.presheaf.map (Opens.leSupr cov z).op).hom 0
      rw [hres_eq, map_zero]
      have hSpec : Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec = hV.fromSpec ≫ g := by
        have h1 : Spec.map (g.appLE U.1 (g ⁻¹ᵁ U.1) le_rfl) ≫ U.2.fromSpec = hWU.fromSpec ≫ g :=
          IsAffineOpen.SpecMap_appLE_fromSpec g U.2 hWU le_rfl
        have h2 : Spec.map (I.subscheme.presheaf.map (homOfLE hVU).op) ≫ hWU.fromSpec = hV.fromSpec := by
          have h2' := IsAffineOpen.SpecMap_appLE_fromSpec (𝟙 I.subscheme) hWU hV hVU
          dsimp only [Scheme.Hom.appLE, Scheme.Hom.app] at h2'
          simp only [Category.comp_id] at h2'
          exact h2'
        have hφ_eq : CommRingCat.ofHom φ =
            (g.appLE U.1 (g ⁻¹ᵁ U.1) le_rfl) ≫ (I.subscheme.presheaf.map (homOfLE hVU).op) := by
          apply CommRingCat.hom_ext
          ext r
          dsimp only [φ, Scheme.Hom.appLE, Scheme.Hom.app]
          simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply]
          congr 1
          have hid : (I.subscheme.presheaf.map (homOfLE (le_rfl : g ⁻¹ᵁ U.1 ≤ g ⁻¹ᵁ U.1)).op) = 𝟙 _ := by
            rw [show homOfLE (le_rfl : g ⁻¹ᵁ U.1 ≤ g ⁻¹ᵁ U.1) = 𝟙 _ from rfl, op_id, I.subscheme.presheaf.map_id]
          rw [hid]
          rfl
        rw [hφ_eq, Spec.map_comp, Category.assoc, h1, ← Category.assoc, h2]
      have hmem_van : φ s ∈
          PrimeSpectrum.vanishingIdeal (Set.univ : Set (PrimeSpectrum Γ(I.subscheme, cov z))) := by
        rw [PrimeSpectrum.mem_vanishingIdeal]
        intro p _
        have hpT : U.2.fromSpec (Spec.map (CommRingCat.ofHom φ) p) ∈ (T : Set X) := by
          let p0 : Spec Γ(I.subscheme, cov z) := p
          have hpt : U.2.fromSpec (Spec.map (CommRingCat.ofHom φ) p0) = g (hV.fromSpec p0) :=
            congrArg (fun ψ : Spec Γ(I.subscheme, cov z) ⟶ X => ψ p0) hSpec
          change U.2.fromSpec (Spec.map (CommRingCat.ofHom φ) p0) ∈ (T : Set X)
          rw [hpt]
          exact hrange_g (hV.fromSpec p0)
        exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hs _ hpT
      have hnil : IsNilpotent (φ s) := by
        rw [← mem_nilradical, nilradical_eq_sInf Γ(I.subscheme, cov z), Ideal.mem_sInf]
        intro J hJ
        exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hmem_van ⟨J, hJ⟩ trivial
      have hred_cov : _root_.IsReduced Γ(I.subscheme, cov z) := by
        rw [isReduced_iff]
        intro t ht
        obtain ⟨n, hn⟩ := ht
        let annT : Ideal Γ(I.subscheme, cov z) :=
          { carrier := {a | a * t = 0}
            add_mem' := fun {a b} ha hb => by change (a + b) * t = 0; rw [add_mul, ha, hb, add_zero]
            zero_mem' := zero_mul t
            smul_mem' := fun c {a} ha => by change (c * a) * t = 0; rw [mul_assoc, ha, mul_zero] }
        have hann_top : annT = ⊤ := by
          by_contra hne
          obtain ⟨p, hp_max, hle⟩ := annT.exists_le_maximal hne
          let p0 : Spec Γ(I.subscheme, cov z) := ⟨p, hp_max.isPrime⟩
          let w : I.subscheme := hV.fromSpec p0
          have hwV : w ∈ cov z := by
            change w ∈ (cov z : Set I.subscheme)
            rw [← hV.range_fromSpec]
            exact ⟨p0, rfl⟩
          let Pw := (hV.primeIdealOf ⟨w, hwV⟩).asIdeal
          have hp_eq : p = Pw := by
            have h1 : hV.fromSpec (hV.primeIdealOf ⟨w, hwV⟩) = w := hV.fromSpec_primeIdealOf ⟨w, hwV⟩
            have h2 : hV.primeIdealOf ⟨w, hwV⟩ = p0 := hV.fromSpec.injective h1
            exact (congrArg PrimeSpectrum.asIdeal h2).symm
          let _ : Algebra Γ(I.subscheme, cov z) (I.subscheme.Os w) := I.subscheme.presheaf.algebra_section_stalk ⟨w, hwV⟩
          have : IsLocalization.AtPrime (I.subscheme.Os w) Pw := hV.isLocalization_stalk ⟨w, hwV⟩
          have hred_w : _root_.IsReduced (I.subscheme.Os w) := by
            have hdomZ : IsDomain (I.subscheme.Os w) := by
              let _ : Field (I.subscheme.Os (genericPoint I.subscheme)) := I.subscheme.fieldGeneric
              have hsp : genericPoint I.subscheme ⤳ w := (genericPoint_spec I.subscheme).specializes trivial
              exact (stalkSpecializes_injective hsp).isDomain (I.subscheme.presheaf.stalkSpecializes hsp).hom
            exact ⟨fun u ⟨m, hm⟩ => eq_zero_of_pow_eq_zero hm⟩
          have ht0_w : algebraMap Γ(I.subscheme, cov z) (I.subscheme.Os w) t = 0 :=
            (isReduced_iff (I.subscheme.Os w)).mp hred_w _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
          obtain ⟨⟨s, hs⟩, hst⟩ :=
            (IsLocalization.map_eq_zero_iff Pw.primeCompl (I.subscheme.Os w) t).mp ht0_w
          have hs_ann : s ∈ annT := hst
          have hs_p : s ∈ p := hle hs_ann
          rw [hp_eq] at hs_p
          exact hs hs_p
        have h1 : (1 : Γ(I.subscheme, cov z)) ∈ annT := hann_top.symm ▸ Submodule.mem_top
        exact (one_mul t) ▸ h1
      exact (isReduced_iff Γ(I.subscheme, cov z)).mp hred_cov (φ s) hnil
    · have hsub : ∀ (W : I.subscheme.Opens) (_ : W = ⊥) (a b : Γ(I.subscheme, W)), a = b := by
        rintro _ rfl a b
        exact Subsingleton.elim a b
      have hcov_bot : cov z = ⊥ := by simp only [cov, hz, ↓reduceDIte]
      exact hsub (cov z) hcov_bot _ _
  have h1 : (I.subscheme.presheaf.map (eqToIso hcov_sup).op.inv).hom
      ((I.subscheme.presheaf.map (eqToIso hcov_sup).op.hom).hom ((g.app U.1).hom s)) =
      (I.subscheme.presheaf.map (eqToIso hcov_sup).op.inv).hom 0 := by rw [h0]
  rw [map_zero] at h1
  have h2 : (I.subscheme.presheaf.map (eqToIso hcov_sup).op.inv).hom
      ((I.subscheme.presheaf.map (eqToIso hcov_sup).op.hom).hom ((g.app U.1).hom s)) =
      (g.app U.1).hom s := by
    change ((I.subscheme.presheaf.map (eqToIso hcov_sup).op.hom) ≫
      (I.subscheme.presheaf.map (eqToIso hcov_sup).op.inv)).hom ((g.app U.1).hom s) = _
    rw [← I.subscheme.presheaf.map_comp, Iso.hom_inv_id, I.subscheme.presheaf.map_id]
    rfl
  exact h2.symm.trans h1

private def genericStalk_equiv_residueField
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] :
    Z.Os (genericPoint Z) ≃+* Z.residueField (genericPoint Z) := by
  let L : Type := Z.residueField (genericPoint Z)
  let eL : Z.Os (genericPoint Z) ≃+* L := by
      let res_gen : Z.Os (genericPoint Z) →+* Z.residueField (genericPoint Z) :=
      IsLocalRing.residue (Z.Os (genericPoint Z))
      have hres_inj : Function.Injective res_gen := by
        intro a b hab
        have h0 : res_gen (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hm : a - b ∈ maximalIdeal (Z.Os (genericPoint Z)) :=
          (IsLocalRing.residue_eq_zero_iff (a - b)).mp h0
        obtain ⟨U, hU, hξU, -⟩ := exists_isAffineOpen_mem_and_subset (x := genericPoint Z) (U := ⊤) (Set.mem_univ _)
        let Pξ := (hU.primeIdealOf ⟨genericPoint Z, hξU⟩).asIdeal
        let : Algebra Γ(Z, U) (Z.Os (genericPoint Z)) := Z.presheaf.algebra_section_stalk ⟨genericPoint Z, hξU⟩
        have : IsLocalization.AtPrime (Z.Os (genericPoint Z)) Pξ := hU.isLocalization_stalk ⟨genericPoint Z, hξU⟩
        have hPξ_bot : Pξ = ⊥ := primeIdeal_generic_eq_bot U hU hξU
        obtain ⟨⟨y₁, ⟨y₂, hy₂⟩⟩, hy_eq⟩ := IsLocalization.surj Pξ.primeCompl (a - b)
        dsimp only at hy_eq
        have hy₁_max : algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) y₁ ∈ maximalIdeal (Z.Os (genericPoint Z)) := by
          have hu : IsUnit (algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) y₂) :=
            IsLocalization.map_units (M := Pξ.primeCompl) (Z.Os (genericPoint Z)) ⟨y₂, hy₂⟩
          obtain ⟨u, hu⟩ := hu
          have hy₁_eq : algebraMap Γ(Z, U) (Z.Os (genericPoint Z)) y₁ =
              (a - b) * (↑u : Z.Os (genericPoint Z)) := by
            rw [hu]; exact hy_eq.symm
          rw [hy₁_eq]
          exact Ideal.mul_mem_right _ _ hm
        have hy₁_mem : y₁ ∈ Pξ :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff (Z.Os (genericPoint Z)) Pξ y₁).mp hy₁_max
        rw [hPξ_bot] at hy₁_mem
        have hy₁0 : y₁ = 0 := hy₁_mem
        rw [hy₁0, map_zero] at hy_eq
        obtain ⟨u, hu⟩ := IsLocalization.map_units (M := Pξ.primeCompl) (Z.Os (genericPoint Z)) ⟨y₂, hy₂⟩
        have h1 : (a - b) * (↑u : Z.Os (genericPoint Z)) = 0 := by
          rw [hu]; exact hy_eq
        exact sub_eq_zero.mp (u.mul_left_eq_zero.mp h1)
      exact RingEquiv.ofBijective res_gen ⟨hres_inj, IsLocalRing.residue_surjective⟩

  exact eL

private lemma genericStalk_equiv_residueField_apply
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
    (c : Z.Os (genericPoint Z)) :
    (genericStalk_equiv_residueField Z).toRingHom c =
      (CommRingCat.Hom.hom (Z.residue (genericPoint Z)))
        ((stalkCongr (rfl : genericPoint Z = genericPoint Z)).toRingHom c) := by
  dsimp only [genericStalk_equiv_residueField]
  rfl

set_option maxHeartbeats 800000 in
private lemma etaleAt_of_finite_regular_subscheme
    {K : Type} [Field K] {X Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [IsLocallyNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i]
    (π : X ⟶ Sp K) [LocallyOfFiniteType (i ≫ π)]
    (fa : X ⟶ X) (fZ : Z ⟶ Z) [IsFinite fZ] [IsDominant fZ]
    (hfZ : fZ ≫ i = i ≫ fa)
    (hreg : ∀ q : Z, IsRegularLocalRing (Z.Os q))
    (q : Z) (hfa_et : fa.EtaleAt (i q)) :
    fZ.EtaleAt q := by
  have hi_surj : ∀ (z : Z), Function.Surjective ⇑(Scheme.Hom.mapOs i z) :=
    fun z => (inferInstance : IsClosedImmersion i).stalkMap_surjective z
  let q' : Z := fZ q
  let S : Type := Z.Os q
  let R : Type := Z.Os q'
  let fRS_alg : R →+* S := Scheme.Hom.mapOs fZ q
  let : Algebra R S := fRS_alg.toAlgebra
  let A_x : Type := X.Os (fa (i q))
  let B_x : Type := X.Os (i q)
  let faAB : A_x →+* B_x := Scheme.Hom.mapOs fa (i q)
  let : Algebra A_x B_x := faAB.toAlgebra
  have hAB_fe : Algebra.FormallyEtale A_x B_x := hfa_et.formal
  have hiq'_eq : i q' = fa (i q) := congrArg (fun ψ : Z ⟶ X => ψ q) hfZ
  let A_q' : Type := X.Os (i q')
  let eA' : A_x ≃+* A_q' := stalkCongr hiq'_eq.symm
  let I_A : Ideal A_q' := RingHom.ker (Scheme.Hom.mapOs i q')
  let I_B : Ideal B_x := RingHom.ker (Scheme.Hom.mapOs i q)
  have hcomm_st' : ∀ u : A_q',
      (Scheme.Hom.mapOs i q) (faAB (eA'.symm u)) = fRS_alg ((Scheme.Hom.mapOs i q') u) := by
    intro u
    have h1 : (Scheme.Hom.mapOs i q) (faAB (eA'.symm u)) = (i ≫ fa).mapOs q (eA'.symm u) := by
      have hc := Scheme.Hom.comp_mapOs i fa q
      exact (RingHom.congr_fun hc (eA'.symm u)).symm
    have h2 : fRS_alg ((Scheme.Hom.mapOs i q') u) = (fZ ≫ i).mapOs q u := by
      have hc := Scheme.Hom.comp_mapOs fZ i q
      exact (RingHom.congr_fun hc u).symm
    have h3 : (i ≫ fa).mapOs q (eA'.symm u) = (fZ ≫ i).mapOs q u := by
      have aux : ∀ {f₁ f₂ : Z ⟶ X} (hfg : f₁ = f₂) (v : X.Os (f₂ q)),
          f₁.mapOs q ((stalkCongr (congrArg (fun ψ : Z ⟶ X => ψ q) hfg.symm)).toRingHom v) =
            f₂.mapOs q v := by
        rintro _ _ rfl v; rfl
      rw [show eA'.symm u = (stalkCongr hiq'_eq).toRingHom u from stalkCongr_symm_eq hiq'_eq.symm u]
      exact aux hfZ.symm u
    rw [h1, h2, h3]
  let faAq' : A_q' →+* B_x := faAB.comp eA'.symm.toRingHom
  let : Algebra A_q' B_x := faAq'.toAlgebra
  have hAq'B_fe : Algebra.FormallyEtale A_q' B_x := by
    let : Algebra A_q' A_x := eA'.symm.toRingHom.toAlgebra
    let eA'_symm_alg : A_q' ≃ₐ[A_q'] A_x := { toRingEquiv := eA'.symm, commutes' := fun _ => rfl }
    have h1 : eA'.symm.toRingHom.FormallyEtale :=
      RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_equiv eA'_symm_alg)
    exact RingHom.formallyEtale_algebraMap.mp (RingHom.FormallyEtale.comp h1 hAB_fe)
  let R_loc : Type := A_q' ⧸ I_A
  let eR_q : R ≃+* R_loc :=
    (RingHom.quotientKerEquivOfSurjective (hi_surj q')).symm
  have hfZ_et : fZ.EtaleAt q := by
    refine ⟨⟨⊤, trivial, Iff.mpr LocallyOfFinitePresentation.iff_locallyOfFiniteType inferInstance⟩, ?_⟩
    let fRS_Rloc : R_loc →+* S := fRS_alg.comp eR_q.symm.toRingHom
    let : Algebra R_loc S := fRS_Rloc.toAlgebra
    have heR_q_mk : ∀ u : A_q',
        eR_q (Scheme.Hom.mapOs i q' u) = Ideal.Quotient.mk I_A u := fun u =>
      (RingHom.quotientKerEquivOfSurjective (hi_surj q')).symm_apply_apply
        (Ideal.Quotient.mk I_A u)
    have hcomm_RS : ∀ u : A_q',
        (Scheme.Hom.mapOs i q) (faAq' u) = fRS_Rloc (Ideal.Quotient.mk I_A u) := by
      intro u
      change (Scheme.Hom.mapOs i q) (faAB (eA'.symm u)) = fRS_alg (eR_q.symm (Ideal.Quotient.mk I_A u))
      rw [← heR_q_mk u, eR_q.symm_apply_apply]
      exact hcomm_st' u
    have hS_unram_Rloc : Algebra.FormallyUnramified R_loc S := by
      let : Algebra A_q' S := (fRS_Rloc.comp (Ideal.Quotient.mk I_A)).toAlgebra
      let : Algebra B_x S := (Scheme.Hom.mapOs i q).toAlgebra
      have : IsScalarTower A_q' B_x S :=
        IsScalarTower.of_algebraMap_eq (fun u => (hcomm_RS u).symm)
      have : IsScalarTower A_q' R_loc S :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      refine Algebra.FormallyUnramified.iff_comp_injective_of_small.mpr fun T _ _ J hJ φ₁ φ₂ hagree => ?_
      let : Algebra A_q' T := ((algebraMap R_loc T).comp (algebraMap A_q' R_loc)).toAlgebra
      have : IsScalarTower A_q' R_loc T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      let : Algebra A_q' (T ⧸ J) :=
        ((algebraMap R_loc (T ⧸ J)).comp (algebraMap A_q' R_loc)).toAlgebra
      have : IsScalarTower A_q' R_loc (T ⧸ J) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      let ψ₁ : B_x →ₐ[A_q'] T := (φ₁.restrictScalars A_q').comp (IsScalarTower.toAlgHom A_q' B_x S)
      let ψ₂ : B_x →ₐ[A_q'] T := (φ₂.restrictScalars A_q').comp (IsScalarTower.toAlgHom A_q' B_x S)
      have hagree' : (Ideal.Quotient.mkₐ A_q' J).comp ψ₁ = (Ideal.Quotient.mkₐ A_q' J).comp ψ₂ := by
        ext b
        simp only [AlgHom.comp_apply, ψ₁, ψ₂, AlgHom.restrictScalars_apply]
        have h1 := AlgHom.congr_fun hagree (algebraMap B_x S b)
        simp only [AlgHom.comp_apply] at h1
        exact h1
      have heq_B : ψ₁ = ψ₂ :=
        Algebra.FormallyUnramified.comp_injective (R := A_q') (A := B_x) (I := J) hJ hagree'
      ext s
      obtain ⟨b, hb⟩ := hi_surj q s
      have h1 := AlgHom.congr_fun heq_B b
      change φ₁ (Scheme.Hom.mapOs i q b) = φ₂ (Scheme.Hom.mapOs i q b) at h1
      change φ₁ s = φ₂ s
      rw [← hb]
      exact h1
    have hRS_unram : Algebra.FormallyUnramified R S := by
      have hfe_loc : fRS_Rloc.FormallyUnramified := RingHom.formallyUnramified_algebraMap.mpr hS_unram_Rloc
      have h1 : (fRS_alg.comp eR_q.symm.toRingHom).FormallyUnramified := hfe_loc
      exact RingHom.formallyUnramified_algebraMap.mp (RingHom.FormallyUnramified.of_comp (f := eR_q.symm.toRingHom) h1)
    have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap fZ q
    obtain ⟨U_f, hU_f, hq'U, -⟩ := exists_isAffineOpen_mem_and_subset (x := q') (U := ⊤) (Set.mem_univ _)
    have hqU : q ∈ fZ ⁻¹ᵁ U_f := hq'U
    let P_U := (hU_f.primeIdealOf ⟨q', hq'U⟩).asIdeal
    let P_V := ((hU_f.preimage fZ).primeIdealOf ⟨q, hqU⟩).asIdeal
    let : Algebra Γ(Z, U_f) R := Z.presheaf.algebra_section_stalk ⟨q', hq'U⟩
    let : Algebra Γ(Z, fZ ⁻¹ᵁ U_f) S := Z.presheaf.algebra_section_stalk ⟨q, hqU⟩
    let : Algebra Γ(Z, U_f) Γ(Z, fZ ⁻¹ᵁ U_f) := (fZ.app U_f).hom.toAlgebra
    have : IsLocalization.AtPrime R P_U := hU_f.isLocalization_stalk ⟨q', hq'U⟩
    have : IsLocalization.AtPrime S P_V := (hU_f.preimage fZ).isLocalization_stalk ⟨q, hqU⟩
    have hRS_comm : ∀ a : Γ(Z, U_f),
        fRS_alg (algebraMap Γ(Z, U_f) R a) =
          algebraMap Γ(Z, fZ ⁻¹ᵁ U_f) S ((fZ.app U_f).hom a) := fun a =>
      fZ.mapOs_germOs U_f q hqU a
    have : Nonempty U_f := ⟨⟨q', hq'U⟩⟩
    have : Nonempty (fZ ⁻¹ᵁ U_f) := ⟨⟨q, hqU⟩⟩
    have : IsDomain Γ(Z, U_f) := inferInstance
    have : IsDomain Γ(Z, fZ ⁻¹ᵁ U_f) := inferInstance
    have hPV_prime : P_V.IsPrime := ((hU_f.preimage fZ).primeIdealOf ⟨q, hqU⟩).isPrime
    have hS_loc_inj : Function.Injective (algebraMap Γ(Z, fZ ⁻¹ᵁ U_f) S) :=
      IsLocalization.injective S (M := P_V.primeCompl)
        (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr fun hx0 => hx (by rw [hx0]; exact P_V.zero_mem))
    have hkdim_SR : ringKrullDim S = ringKrullDim R :=
      (ringKrullDim_stalk_eq_of_isFinite (fZ ≫ i ≫ π) (i ≫ π) fZ rfl q).1
    have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom fRS_alg)
    have htr_RS : (ResidueField.map (algebraMap R S)).trdegENat = 0 := by
      let eR_eq : R ≃+* Z.Os q' := RingEquiv.refl R
      have hmap_eq : ResidueField.map (algebraMap R S) =
          (fZ.mapRes q).comp (IsLocalRing.ResidueField.mapEquiv eR_eq).toRingHom := by
        ext x
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
        rfl
      rw [hmap_eq]
      have hcomp := RingHom.trdegENat_comp_field (IsLocalRing.ResidueField.mapEquiv eR_eq).toRingHom (fZ.mapRes q)
      refine hcomp.trans ?_
      convert (add_zero _).trans (RingHom.trdegENat_of_surjective (f := (IsLocalRing.ResidueField.mapEquiv eR_eq).toRingHom)
        (IsLocalRing.ResidueField.mapEquiv eR_eq).surjective)
      exact trdegENat_mapRes_of_isFinite fZ q
    have : IsSchemeTheoreticallyDominant fZ := IsSchemeTheoreticallyDominant.of_isDominant fZ
    have hfRS_inj : Function.Injective fRS_alg := by
      intro a b hab
      have hx0 : fRS_alg (a - b) = 0 := by rw [map_sub, hab, sub_self]
      obtain ⟨⟨u, ⟨s₀, hs₀⟩⟩, hsu⟩ := IsLocalization.surj P_U.primeCompl (a - b)
      dsimp only at hsu
      have hu0_S : algebraMap Γ(Z, fZ ⁻¹ᵁ U_f) S ((fZ.app U_f).hom u) = 0 := by
        have h1 := congrArg fRS_alg hsu
        rw [map_mul, hx0, zero_mul, hRS_comm u] at h1
        exact h1.symm
      have hu0_B : (fZ.app U_f).hom u = 0 := hS_loc_inj (hu0_S.trans (map_zero _).symm)
      have hu0 : u = 0 := fZ.app_injective U_f (hu0_B.trans (map_zero _).symm)
      have hmul0 : (a - b) * algebraMap Γ(Z, U_f) R s₀ = 0 := by rw [hsu, hu0, map_zero]
      obtain ⟨us, hus⟩ := IsLocalization.map_units R ⟨s₀, hs₀⟩
      have hsub0 : a - b = 0 := by
        calc a - b = (a - b) * (algebraMap Γ(Z, U_f) R s₀ * ↑us⁻¹) := by rw [← hus, Units.mul_inv, mul_one]
          _ = ((a - b) * algebraMap Γ(Z, U_f) R s₀) * ↑us⁻¹ := (mul_assoc _ _ _).symm
          _ = 0 := by rw [hmul0, zero_mul]
      exact sub_eq_zero.mp hsub0
    have : IsLocalHom fRS_alg := inferInstance
    have hregS : IsRegularLocalRing S := hreg q
    have hRS_fe : Algebra.FormallyEtale R S :=
      formallyEtale_of_essFiniteType_of_formallyUnramified hkdim_SR htr_RS
    change (algebraMap R S).FormallyEtale
    exact RingHom.formallyEtale_algebraMap.mpr hRS_fe

  exact hfZ_et

theorem normalize_periodic_subvariety_outside_B [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (_hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H ^ d))
    (T : Closeds X) (hirr : IsIrreducible (T : Set X))
    {a : ℕ} (_hpos : 0 < a)
    (hper : closure ((⇑f)^[a] '' (T : Set X)) = (T : Set X))
    (B : Set X) (hBc : IsClosed B)
    (hBet : ∀ x : X, x ∉ B → f.EtaleAt x)
    (hB_inv : ∀ x : X, x ∉ B → ∀ n : ℕ, (⇑f)^[n] x ∉ B)
    (hTB : ¬ (T : Set X) ⊆ B)
    (hreg : ∀ q : (vanishingIdeal T).subscheme,
      IsRegularLocalRing (((vanishingIdeal T).subscheme).Os q)) :
    ∃ (Y : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral Y)
      (ν : Y ⟶ X) (_ : IsFinite ν)
      (h : Y ⟶ Y) (_ : IsFinite h) (_ : IsDominant h),
      Set.range ν = (T : Set X) ∧
      h ≫ ν = ν ≫ morphismIterate f a ∧
      IsProjective (ν ≫ π) ∧
      (∀ y : Y, IsIntegrallyClosed (Y.Os y)) ∧
      (ν.lineMap H).IsAmple ∧
      ((h.lineMap (ν.lineMap H)).Isomorphic ((ν.lineMap H) ^ (d ^ a))) ∧
      IsClosed (ν ⁻¹' B) ∧ (ν ⁻¹' B) ≠ univ ∧
        (∀ y : Y, y ∉ ν ⁻¹' B → ∀ n : ℕ, (⇑h)^[n] y ∉ ν ⁻¹' B) ∧
        ∀ y : Y, y ∉ ν ⁻¹' B → h.EtaleAt y := by
  have : IsQuasiProjective π := IsProjective.isQuasiProjective π
  have : IsNoetherian X := qp_noetherian π
  let I : X.IdealSheafData := vanishingIdeal T
  let Z : Scheme.{0} := I.subscheme
  let i : Z ⟶ X := I.subschemeι
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : IsReduced Z := inferInstanceAs (IsReduced (vanishingIdeal T).subscheme)
  have hsupp : I.support = T := Closeds.ext (coe_support_vanishingIdeal T)
  have hrange_i : Set.range i = (T : Set X) := by
    rw [I.range_subschemeι, hsupp]
  have : Nonempty Z := by
    obtain ⟨t, ht⟩ := hirr.1
    rw [← hrange_i] at ht
    obtain ⟨z, rfl⟩ := ht
    exact ⟨z⟩
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def]
    refine ⟨Set.univ_nonempty, fun u v hu hv hune hvne => ?_⟩
    obtain ⟨u', hu', rfl⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp hu
    obtain ⟨v', hv', rfl⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp hv
    obtain ⟨t, htT, hu't, hv't⟩ :=
      hirr.2 u' v' hu' hv'
        (by obtain ⟨z, hz⟩ := hune; exact ⟨i z, hrange_i ▸ ⟨z, rfl⟩, hz.2⟩)
        (by obtain ⟨z, hz⟩ := hvne; exact ⟨i z, hrange_i ▸ ⟨z, rfl⟩, hz.2⟩)
    have ht : t ∈ Set.range i := hrange_i.symm ▸ htT
    obtain ⟨z, rfl⟩ := ht
    exact ⟨z, Set.mem_univ z, show z ∈ i ⁻¹' u' from hu't, show z ∈ i ⁻¹' v' from hv't⟩
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  have : IsProjective (i ≫ π) := by
    have := AlgebraicGeometry.IsProjective.of_isClosedImmersion i
    exact IsProjective.comp i π
  have : IsQuasiProjective (i ≫ π) := IsProjective.isQuasiProjective (i ≫ π)
  let fa : X ⟶ X := morphismIterate f a
  have : IsFinite fa := isFinite_morphismIterate f a
  have : IsDominant fa := iterate_dominant f a
  let g : Z ⟶ X := i ≫ fa
  have hrg : Set.range g = (⇑f)^[a] '' (T : Set X) := by
    ext y
    simp only [g, Scheme.Hom.comp_apply, Set.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨i z, hrange_i ▸ ⟨z, rfl⟩, (iterate_apply f a (i z)).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨z, rfl⟩ := hrange_i.symm ▸ ht
      exact ⟨z, iterate_apply f a (i z)⟩
  have hker_le : i.ker ≤ g.ker :=
    ker_subscheme_le_of_periodic T I rfl fa fun z => by
      change g z ∈ (T : Set X)
      rw [← hper, ← hrg]
      exact subset_closure ⟨z, rfl⟩
  let fZ : Z ⟶ Z := IsClosedImmersion.lift i g hker_le
  have hfZ : fZ ≫ i = i ≫ fa := IsClosedImmersion.lift_fac i g hker_le
  have : IsFinite (fZ ≫ i) := by rw [hfZ]; infer_instance
  have : IsFinite fZ := IsFinite.of_comp fZ i
  have : IsDominant fZ := by
    rw [isDominant_iff, denseRange_iff_closure_range, eq_univ_iff_forall]
    intro z
    have hcl : closure (i '' Set.range fZ) = Set.range i := by
      have himg_eq : i '' Set.range fZ = Set.range (i ≫ fa) := by
        ext y
        simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          exact ⟨w, by rw [← Scheme.Hom.comp_apply, ← hfZ, Scheme.Hom.comp_apply]⟩
        · rintro ⟨w, rfl⟩
          exact ⟨fZ w, ⟨w, rfl⟩, by rw [← Scheme.Hom.comp_apply, hfZ, Scheme.Hom.comp_apply]⟩
      rw [himg_eq, hrg, hper, hrange_i]
    have hcl_eq : i '' closure (Set.range fZ) = closure (i '' Set.range fZ) := by
      rw [i.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
        Set.image_preimage_eq_of_subset (s := closure (i '' Set.range fZ))
          (by rw [hcl])]
    obtain ⟨w, hw, hwz⟩ : i z ∈ i '' closure (Set.range fZ) := by
      rw [hcl_eq, hcl]
      exact ⟨z, rfl⟩
    exact (i.isClosedEmbedding.injective hwz) ▸ hw
  have hfZ_over : fZ ≫ (i ≫ π) = i ≫ π := by
    rw [← Category.assoc, hfZ, Category.assoc, iterate_over f π hf a]
  let ξ := genericPoint Z
  let L : Type := Z.residueField ξ
  let _ : Field L := inferInstanceAs (Field (IsLocalRing.ResidueField (Z.Os ξ)))
  let η : Sp L ⟶ Z := Z.fromSpecResidueField ξ
  have := IsQuasiProjective.isSeparated (i ≫ π)
  have : LocallyOfFiniteType (i ≫ π) := IsQuasiProjective.locallyOfFiniteType (i ≫ π)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ π)
  have he : (Sp.pre (η ≫ (i ≫ π))).EssFiniteType := ((i ≫ π).fpAt ξ).essFiniteType_res
  let Y : Scheme.{0} := η.normalization
  let j : Y ⟶ Z := η.fromNormalization
  let t : Sp L ⟶ Y := η.toNormalization
  have ht : t ≫ j = η := η.toNormalization_fromNormalization
  have hfinJ : IsFinite j := η.finite_fromNormalization (i ≫ π) he
  let fComp : Z.residueField ξ ⟶ Z.residueField ξ :=
    (Z.residueFieldCongr (fixes_generic fZ).symm).hom ≫ fZ.residueFieldMap ξ
  let ξ_ring : L →+* L := fComp.hom
  let σ : Spec (Z.residueField ξ) ⟶ Spec (Z.residueField ξ) := Spec.map fComp
  have hσ : σ ≫ η = η ≫ fZ := by
    dsimp only [σ, fComp]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hsq : (σ ≫ t) ≫ j = t ≫ j ≫ fZ := by
    rw [Category.assoc, ht, ← Category.assoc t, ht]
    exact hσ
  obtain ⟨h, hj_eq, hgj⟩ := (IntegralLLP.toNormalization η).lift hsq
  have hj : h ≫ j = j ≫ fZ := hgj
  have hsurjJ : Function.Surjective j := by
    apply range_eq_univ.mp
    apply eq_univ_of_univ_subset
    rw [← genericPoint_closure Z]
    apply closure_minimal _ j.isClosedMap.isClosed_range
    apply singleton_subset_iff.mpr
    let z : Sp L := Classical.ofNonempty
    exact ⟨t z, by rw [← Scheme.Hom.comp_apply, ht]; exact Z.fromSpecResidueField_apply ξ z⟩
  have hnormY : ∀ y : Y, IsIntegrallyClosed (Y.Os y) := fun y => (η.normal_normalization y).2
  have hdomH : IsDominant h := by
    have htg : IsDominant (t ≫ h) := by rw [hj_eq]; infer_instance
    exact IsDominant.of_comp (f := t) (g := h)
  let ν : Y ⟶ X := j ≫ i
  have : IsFinite ν := inferInstance
  have hν_range : Set.range ν = (T : Set X) := by
    rw [show Set.range ν = i '' Set.range j from Set.range_comp i j, hsurjJ.range_eq,
      Set.image_univ, hrange_i]
  have hcomm : h ≫ ν = ν ≫ fa := by
    change h ≫ j ≫ i = j ≫ i ≫ fa
    rw [← Category.assoc, hj, Category.assoc, hfZ]
  have : IsFinite (h ≫ ν) := by rw [hcomm]; infer_instance
  have : IsFinite h := IsFinite.of_comp h ν
  have hprojν : IsProjective (ν ≫ π) := by
    have := IsProjective.isProper π
    obtain ⟨L0, hL0⟩ := IsProjective.exists_isAmple π
    exact (isProjective_iff _).mpr ⟨(hL0.pull_affine ν).isQuasiProjective _, inferInstance⟩
  have hHY_ample : (ν.lineMap H).IsAmple := ha.pull_affine ν
  have hHY_pol : (h.lineMap (ν.lineMap H)).Isomorphic ((ν.lineMap H) ^ (d ^ a)) := by
    rw [← MonoidHom.comp_apply (g := h.lineMap), ← Scheme.Hom.comp_lineMap,
      hcomm, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, ← map_pow (ν.lineMap)]
    exact (polarized_iterate_lineMap f hp a).pull ν
  have hB_Y_closed : IsClosed (ν ⁻¹' B) := hBc.preimage ν.continuous
  have hB_Y_ne : (ν ⁻¹' B) ≠ univ := by
    intro huniv
    apply hTB
    intro x hxT
    rw [← hν_range] at hxT
    obtain ⟨y, rfl⟩ := hxT
    have hy : y ∈ ν ⁻¹' B := huniv ▸ Set.mem_univ y
    exact hy
  have hB_Y_inv : ∀ y : Y, y ∉ ν ⁻¹' B → ∀ n : ℕ, (⇑h)^[n] y ∉ ν ⁻¹' B := by
    intro y hy n
    change ν ((⇑h)^[n] y) ∉ B
    have h1 : ∀ z : Y, ν (h z) = (⇑f)^[a] (ν z) := fun z => by
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
      exact morphismIterate_apply_eq_iterate f a (ν z)
    have hiter : ∀ m : ℕ, ν ((⇑h)^[m] y) = (⇑f)^[m * a] (ν y) := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply' h k y, h1, ih, Nat.succ_mul,
          Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm a (k * a),
          Function.iterate_add_apply]
    rw [hiter n]
    exact hB_inv (ν y) hy (n * a)
  have hB_Y_etale : ∀ y : Y, y ∉ ν ⁻¹' B → h.EtaleAt y := by
    intro y hy
    have : IsProjective (ν ≫ π) := hprojν
    have : IsQuasiProjective (ν ≫ π) := IsProjective.isQuasiProjective (ν ≫ π)
    have : LocallyOfFiniteType (ν ≫ π) := IsQuasiProjective.locallyOfFiniteType (ν ≫ π)
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ π)
    have : LocallyOfFinitePresentation f :=
      Iff.mpr LocallyOfFinitePresentation.iff_locallyOfFiniteType inferInstance
    have : LocallyOfFinitePresentation h :=
      Iff.mpr LocallyOfFinitePresentation.iff_locallyOfFiniteType inferInstance
    have hf_iter_etale : ∀ k : ℕ, (morphismIterate f k).EtaleAt (ν y) := by
      intro k
      induction k with
      | zero =>
          rw [show morphismIterate f 0 = 𝟙 X from rfl]
          exact ⟨⟨⊤, trivial, inferInstance⟩, by rw [Scheme.Hom.id_mapOs]; exact .id _⟩
      | succ k ih =>
          rw [morphismIterate]
          have hev : f.EtaleAt ((⇑f)^[k] (ν y)) :=
            hBet ((⇑f)^[k] (ν y)) (hB_inv (ν y) hy k)
          have h1 : (morphismIterate f k ≫ f).EtaleAt (ν y) :=
            ih.comp (by rw [Scheme.Hom.comp_apply, iterate_apply]; exact hev)
          exact h1
    have hfa_et : fa.EtaleAt (ν y) := hf_iter_etale a
    have hi_surj : ∀ (z : Z), Function.Surjective ⇑(Scheme.Hom.mapOs i z) :=
      fun z => (inferInstance : IsClosedImmersion i).stalkMap_surjective z
    let eL : Z.Os (genericPoint Z) ≃+* L := genericStalk_equiv_residueField Z
    have : IsIso j := isIso_fromNormalization_of_regular hreg ξ rfl η rfl
      (Z.fromSpecResidueField_apply ξ (IsLocalRing.closedPoint L)) eL
      (genericStalk_equiv_residueField_apply Z) hfinJ
    -- Prove `fZ.EtaleAt (j y)` via `FormallyUnramified` + `H1Cotangent` + Nakayama:
    -- `A_{q'} → B_x` formally étale ⇒ `R_loc → E := R_loc ⊗[A_q'] B_x` formally étale.
    -- Let `C := B_x ⧸ I_A B_x`, `π_EC : E → C`, `K := ker π_EC`.
    -- Formally étale lifting gives `K = K ^ 2`, so `R_loc → C` is formally étale (smooth + unramified).
    -- `A_{q'} → B_x` formally unramified ⇒ `R_loc → S` formally unramified ⇒ `H1(L_{S/R_loc}) = 0`,
    -- so `P_C := ker(C → S)` satisfies `P_C = P_C ^ 2 ≤ P_C • P_C` and `P_C ≤ jacobson ⊥`,
    -- hence `P_C = ⊥` by Nakayama, so `C ≃ S`!
    have hfZ_et : fZ.EtaleAt (j y) :=
      etaleAt_of_finite_regular_subscheme (i := i) (π := π) fa fZ hfZ hreg (j y) hfa_et
    have hj_et : AlgebraicGeometry.Etale j := inferInstance
    have hjinv_et : AlgebraicGeometry.Etale (inv j) := inferInstance
    have hh_eq : h = j ≫ fZ ≫ inv j := by
      calc h = h ≫ 𝟙 Y := (Category.comp_id h).symm
        _ = h ≫ (j ≫ inv j) := by rw [IsIso.hom_inv_id]
        _ = (h ≫ j) ≫ inv j := (Category.assoc h j (inv j)).symm
        _ = (j ≫ fZ) ≫ inv j := by rw [hj]
        _ = j ≫ fZ ≫ inv j := Category.assoc j fZ (inv j)
    have hh_et : h.EtaleAt y := by
      rw [hh_eq]
      exact ((AlgebraicGeometry.Scheme.Hom.etaleAt j y).comp hfZ_et).comp
        (AlgebraicGeometry.Scheme.Hom.etaleAt (inv j) ((j ≫ fZ) y))
    exact ⟨⟨⊤, trivial, inferInstance⟩, hh_et.formal⟩
  exact ⟨Y, inferInstance, ν, inferInstance, h, inferInstance, hdomH, hν_range, hcomm, hprojν,
    hnormY, hHY_ample, hHY_pol, hB_Y_closed, hB_Y_ne, hB_Y_inv, hB_Y_etale⟩

end PeriodicSubvariety

end DML.EtaleStratum
