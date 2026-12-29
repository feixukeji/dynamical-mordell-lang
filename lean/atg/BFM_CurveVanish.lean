import BoundedFamilyMain
import Mathlib.RingTheory.Nullstellensatz
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof
import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing

noncomputable section

namespace DML.BoundedFamilyMain.CurveVanish

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open TopologicalSpace Order
open scoped Topology Classical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.BoundedFamily
open ModSh

variable (k : Type) [Field k]

/-- Projective space `ℙ^N_k = Sp k ⨯ PSpace (Fin (N + 1))` of relative dimension `N` over `Sp k`. -/
abbrev PN (N : ℕ) : Scheme.{0} := Sp k ⨯ PSpace (Fin (N + 1))
abbrev πPN (N : ℕ) : PN k N ⟶ Sp k := prod.fst
abbrev O1N (N : ℕ) : (PN k N).Line := PSpace.relO1 (Sp k) (Fin (N + 1))

private theorem planeNIsIntegral (N : ℕ) : AlgebraicGeometry.IsIntegral (PN k N) :=
  (πPN k N).isIntegral_of_smooth

private theorem planeNNoetherian (N : ℕ) : IsLocallyNoetherian (PN k N) :=
  QC.Plane.locally_noetherian k (Fin (N + 1))

attribute [local instance] planeNIsIntegral

/-- On `ℙ^N_k` with `N ≥ 1`, `H^1(ℙ^N_k, 𝒪(a)) = 0` for every `a ≥ -1`. -/
theorem H1_PN_O1_vanish {N : ℕ} (_hN : 1 ≤ N) (a : ℤ) (ha : -1 ≤ a) :
    Subsingleton (((O1N k N ^ a).toMod).H 1) := by
  have : IsProjective (πPN k N) := inferInstance
  have hcard : Nat.card (Fin (N + 1)) = N + 1 := Nat.card_fin (N + 1)
  exact (QC.Plane.twist_cohom k (Fin (N + 1))).vanish a 1
    (fun _ h => absurd h (by decide))
    (fun _ h => by
      rw [hcard] at h
      by_cases hN1 : N = 1
      · subst hN1; push_cast at h; omega
      · omega)

/-- On `ℙ^N_k` with `N ≥ 2`, `H^2(ℙ^N_k, 𝒪(a)) = 0` for every `a ≥ -2`. -/
theorem H2_PN_O1_vanish {N : ℕ} (_hN : 2 ≤ N) (a : ℤ) (ha : -2 ≤ a) :
    Subsingleton (((O1N k N ^ a).toMod).H 2) := by
  have : IsProjective (πPN k N) := inferInstance
  have hcard : Nat.card (Fin (N + 1)) = N + 1 := Nat.card_fin (N + 1)
  exact (QC.Plane.twist_cohom k (Fin (N + 1))).vanish a 2
    (fun _ h => absurd h (by decide))
    (fun _ h => by
      rw [hcard] at h
      by_cases hN2 : N = 2
      · subst hN2; push_cast at h; omega
      · omega)

/-- On `ℙ^N_k`, `H^i(ℙ^N_k, M) = 0` for all `i > N` and any quasi-coherent `M`. -/
theorem Hi_PN_vanish {N : ℕ} {M : ModSh (PN k N).𝒪} (hM : M.QC) (i : ℤ) (hi : (N : ℤ) < i) :
    Subsingleton (M.H i) :=
  (QC.Plane.good_qc hM).vanish i (by
    have hcard : Nat.card (Fin (N + 1)) = N + 1 := Nat.card_fin (N + 1)
    omega)

/-- Serre vanishing on any closed subscheme `j : C ↪ ℙ^N_k`: for `M.FP` on `C`,
`H^1(C, M(m)) = 0` for `m ≫ 0`. -/
theorem eventually_H1_curve_vanish {N : ℕ} {C : Scheme.{0}} (πC : C ⟶ Sp k)
    (j : C ⟶ PSpace (Fin (N + 1))) [IsClosedImmersion (prod.lift πC j)]
    {M : ModSh C.𝒪} (hM : M.FP) :
    ∀ᶠ m : ℕ in atTop,
      Subsingleton ((M.twist ((j.lineMap (PSpace.O1 (Fin (N + 1)))) ^ (m : ℤ))).H 1) := by
  have hvan := PeriodRelations.Proper.Twists.vanishing_affine πC j hM
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp hvan
  filter_upwards [eventually_ge_atTop m0] with m hm
  rw [zpow_natCast]
  exact hm0 m hm 1 (by decide)

/-- Elementary linear-algebra lifting lemma: given exact `B' →[i] B →[p] B''` and
`f : A →[+] B` such that `p ∘ f` is surjective and `ker (p ∘ f)` maps surjectively onto `ker p`,
`f` is surjective. -/
lemma surjective_of_exact_lift {A B B' B'' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup B'] [AddCommGroup B'']
    (i : B' →+ B) (p : B →+ B'') (f : A →+ B)
    (hex : Exact i p)
    (hpf : Surjective (p.comp f))
    (hker : ∀ y : B, p y = 0 → ∃ a : A, p (f a) = 0 ∧ f a = y) :
    Surjective f := by
  intro b
  obtain ⟨a₁, ha₁⟩ := hpf (p b)
  have hp0 : p (b - f a₁) = 0 := by
    rw [map_sub, ← AddMonoidHom.comp_apply, ha₁, sub_self]
  obtain ⟨b', hb'⟩ := (hex (b - f a₁)).mp hp0
  obtain ⟨a₂, ha₂p, ha₂f⟩ := hker (i b') (hex (i b') |>.mpr ⟨b', rfl⟩)
  refine ⟨a₁ + a₂, ?_⟩
  rw [map_add, ha₂f, hb', add_sub_cancel]

/-- Multiplication of regular sections of powers of a line bundle `L`:
if `s` is regular for `L ^ a` and `t` is regular for `L ^ b`, then `s * t` is regular for `L ^ (a + b)`. -/
private lemma regAt_zpow_mul {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) (a b : ℤ) {x : X} {s t : R.Raw}
    (hs : (L ^ a).RegAt x s) (ht : (L ^ b).RegAt x t) :
    (L ^ (a + b)).RegAt x (fun z => s z * t z) := by
  rw [zpow_add]
  exact hs.smul_twist ht

/-- Global section product in `(L ^ (a + b)).powMod` from sections of `L.powMod a` and `L.powMod b`. -/
def powModMulSec {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) {a b : ℤ}
    (s : (L.powMod a).Sections) (t : (L.powMod b).Sections) :
    (L.powMod (a + b)).Sections :=
  (L.powMod (a + b)).sheets.mkGlobal
    (fun z => (show R z from s.app z ()) * (show R z from t.app z ()))
    (Sheets.global_of_regAt fun z =>
      regAt_zpow_mul L a b ((L ^ a).reg_sections s z) ((L ^ b).reg_sections t z))

lemma powModMulSec_apply {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) {a b : ℤ}
    (s : (L.powMod a).Sections) (t : (L.powMod b).Sections) (z : X) :
    (show R z from (powModMulSec L s t).app z ()) =
      (show R z from s.app z ()) * (show R z from t.app z ()) := by
  simp [powModMulSec, Sheets.mkGlobal]

/-- Unit-power section of `(L.powMod 0)` from a global ring section `c : R.Sections`. -/
def powModConstSec {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) (c : R.Sections) : (L.powMod 0).Sections :=
  (L.powMod 0).sheets.mkGlobal (fun z => (show R z from c.app z ()))
    (Sheets.global_of_regAt fun z => by
      show ((L ^ (0 : ℤ)).toMod).RegAt z (fun w => (show R w from c.app w ()))
      rw [zpow_zero]
      exact (1 : LineBundle R).reg_sections c z)

lemma powModConstSec_apply {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) (c : R.Sections) (z : X) :
    (show R z from (powModConstSec L c).app z ()) = (show R z from c.app z ()) := by
  simp [powModConstSec, Sheets.mkGlobal]

/-- Degree-1 section from a section of `L.toMod`. -/
def powModOneSec {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) (s : L.toMod.Sections) : (L.powMod 1).Sections :=
  (L.powMod 1).sheets.mkGlobal (fun z => (show R z from s.app z ()))
    (Sheets.global_of_regAt fun z => by
      show ((L ^ (1 : ℤ)).toMod).RegAt z (fun w => (show R w from s.app w ()))
      rw [zpow_one]
      exact L.reg_sections s z)

lemma powModOneSec_apply {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) (s : L.toMod.Sections) (z : X) :
    (show R z from (powModOneSec L s).app z ()) = (show R z from s.app z ()) := by
  simp [powModOneSec, Sheets.mkGlobal]

/-- Power of a section of `L.toMod` as a section of `(L.powMod n)`. -/
def powModPowSec {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) (n : ℕ) (s : L.toMod.Sections) : (L.powMod (n : ℤ)).Sections :=
  (L.powMod (n : ℤ)).sheets.mkGlobal
    (fun z => (show R z from s.app z ()) ^ n)
    (Sheets.global_of_regAt fun z => by
      show ((L ^ (n : ℤ)).toMod).RegAt z (fun w => (show R w from s.app w ()) ^ n)
      rw [zpow_natCast]
      exact (L.reg_sections s z).pow n)

lemma powModPowSec_apply {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    (L : LineBundle R) (n : ℕ) (s : L.toMod.Sections) (z : X) :
    (show R z from (powModPowSec L n s).app z ()) = (show R z from s.app z ()) ^ n := by
  simp [powModPowSec, Sheets.mkGlobal]

/-- Finite product of sections of `O1N` indexed by a finset `T` with map `f : ι → Fin (N + 1)` and exponents `e : ι → ℕ`. -/
private lemma exists_prodRelX {ι : Type*} (N : ℕ) (T : Finset ι) (f : ι → Fin (N + 1)) (e : ι → ℕ) :
    ∃ s : ((O1N k N).powMod (∑ j ∈ T, (e j : ℤ))).Sections,
      ∀ z : PN k N, (show (PN k N).Os z from s.app z ()) =
        ∏ j ∈ T, (PSpace.relX (Sp k) (f j) z) ^ (e j) := by
  induction T using Finset.induction with
  | empty =>
    refine ⟨powModConstSec (O1N k N) 1, fun z => ?_⟩
    simp [powModConstSec_apply]
  | @insert a t ha ih =>
    obtain ⟨st, hst⟩ := ih
    let sa : ((O1N k N).powMod (e a : ℤ)).Sections :=
      powModPowSec (O1N k N) (e a)
        ((O1N k N).sectionOfReg (PSpace.relX (Sp k) (f a)) (PSpace.reg_relX (Sp k) (f a)))
    have hsum : (e a : ℤ) + ∑ j ∈ t, (e j : ℤ) = ∑ j ∈ insert a t, (e j : ℤ) := by
      rw [Finset.sum_insert ha]
    refine ⟨hsum ▸ powModMulSec (O1N k N) sa st, fun z => ?_⟩
    have hval : (show (PN k N).Os z from (hsum ▸ powModMulSec (O1N k N) sa st).app z ()) =
        (show (PN k N).Os z from sa.app z ()) * (show (PN k N).Os z from st.app z ()) := by
      have hgen : ∀ (u v : ℤ) (h : u = v) (s : ((O1N k N).powMod u).Sections),
          (show (PN k N).Os z from (h ▸ s).app z ()) = (show (PN k N).Os z from s.app z ()) := by
        rintro u _ rfl s; rfl
      rw [hgen _ _ hsum, powModMulSec_apply]
    rw [hval, hst z, Finset.prod_insert ha]
    rfl

/-- Helper: if `g ∈ P` for `P = (hU.primeIdealOf ⟨x, hxi⟩).asIdeal`, then
`X.germOs U x hxi g ∈ IsLocalRing.maximalIdeal (X.Os x)`. -/
private lemma germOs_mem_maximalIdeal_of_mem_primeIdeal {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hxi : x ∈ U) {g : Γ(X, U)}
    (hg : g ∈ (hU.primeIdealOf ⟨x, hxi⟩).asIdeal) :
    X.germOs U x hxi g ∈ IsLocalRing.maximalIdeal (X.Os x) := by
  let P : Ideal Γ(X, U) := (hU.primeIdealOf ⟨x, hxi⟩).asIdeal
  let : Algebra Γ(X, U) (X.Os x) := (X.germOs U x hxi).toAlgebra
  have hloc : IsLocalization P.primeCompl (X.Os x) := hU.isLocalization_stalk ⟨x, hxi⟩
  have hmap_ne_top : Ideal.map (algebraMap Γ(X, U) (X.Os x)) P ≠ ⊤ := by
    intro htop
    have h1 : (1 : X.Os x) ∈ Ideal.map (algebraMap Γ(X, U) (X.Os x)) P := htop ▸ Submodule.mem_top
    have hclear : ∀ z ∈ Ideal.map (algebraMap Γ(X, U) (X.Os x)) P,
        ∃ s ∈ P.primeCompl, ∃ a ∈ P,
          z * algebraMap Γ(X, U) (X.Os x) s = algebraMap Γ(X, U) (X.Os x) a := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ =>
          ∃ s ∈ P.primeCompl, ∃ a ∈ P,
            z * algebraMap Γ(X, U) (X.Os x) s = algebraMap Γ(X, U) (X.Os x) a) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨1, P.primeCompl.one_mem, a, ha, by rw [map_one, mul_one]⟩
      · exact ⟨1, P.primeCompl.one_mem, 0, P.zero_mem, by rw [zero_mul, map_zero]⟩
      · rintro z₁ z₂ _ _ ⟨s₁, hs₁, a₁, ha₁, eq₁⟩ ⟨s₂, hs₂, a₂, ha₂, eq₂⟩
        refine ⟨s₁ * s₂, P.primeCompl.mul_mem hs₁ hs₂, a₁ * s₂ + a₂ * s₁,
          P.add_mem (Ideal.mul_mem_right _ P ha₁) (Ideal.mul_mem_right _ P ha₂), ?_⟩
        calc (z₁ + z₂) * algebraMap Γ(X, U) (X.Os x) (s₁ * s₂)
            = (z₁ * algebraMap Γ(X, U) (X.Os x) s₁) * algebraMap Γ(X, U) (X.Os x) s₂ +
              (z₂ * algebraMap Γ(X, U) (X.Os x) s₂) * algebraMap Γ(X, U) (X.Os x) s₁ := by
                rw [map_mul]; ring
          _ = algebraMap Γ(X, U) (X.Os x) (a₁ * s₂ + a₂ * s₁) := by
                rw [eq₁, eq₂, map_add, map_mul, map_mul]
      · rintro c z _ ⟨s, hs, a, ha, eqz⟩
        obtain ⟨⟨b, sc⟩, hbc⟩ := IsLocalization.surj P.primeCompl c
        refine ⟨s * sc.1, P.primeCompl.mul_mem hs sc.2, b * a, Ideal.mul_mem_left _ b ha, ?_⟩
        calc (c • z) * algebraMap Γ(X, U) (X.Os x) (s * sc.1)
            = (c * algebraMap Γ(X, U) (X.Os x) sc.1) *
                (z * algebraMap Γ(X, U) (X.Os x) s) := by rw [smul_eq_mul, map_mul]; ring
          _ = algebraMap Γ(X, U) (X.Os x) (b * a) := by rw [hbc, eqz, map_mul]
    obtain ⟨s, hs, a, ha, heq⟩ := hclear 1 h1
    rw [one_mul] at heq
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl (S := X.Os x)).mp heq
    have hmem : t.1 * a ∈ P := Ideal.mul_mem_left _ t.1 ha
    have hts : t.1 * s ∈ P := by
      have h1 : t.1 * s = t.1 * a := by
        simpa [mul_one] using ht
      rw [h1]; exact hmem
    rcases (hU.primeIdealOf ⟨x, hxi⟩).isPrime.mem_or_mem hts with htP | hsP
    · exact t.2 htP
    · exact hs hsP
  have hle : Ideal.map (algebraMap Γ(X, U) (X.Os x)) P ≤ IsLocalRing.maximalIdeal (X.Os x) := by
    intro z hz
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hmap_ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
  exact hle (Ideal.mem_map_of_mem _ hg)

/-- For any affine open `U ⊆ X` and any closed point `x ∈ U` (`IsClosed ({x} : Set X)`),
the prime ideal `(hU.primeIdealOf ⟨x, hxi⟩).asIdeal` is maximal. -/
private lemma isMaximal_primeIdealOf_of_isClosed {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hxi : x ∈ U) (hx : IsClosed ({x} : Set X)) :
    (hU.primeIdealOf ⟨x, hxi⟩).asIdeal.IsMaximal := by
  let P : Ideal Γ(X, U) := (hU.primeIdealOf ⟨x, hxi⟩).asIdeal
  have hP_prime : P.IsPrime := (hU.primeIdealOf ⟨x, hxi⟩).isPrime
  refine Ideal.isMaximal_iff.mpr
    ⟨fun h1 => hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one), fun M g hPM hgP hgM => ?_⟩
  by_contra h1
  have hMne : M ≠ ⊤ := fun htop => h1 (htop ▸ Submodule.mem_top)
  obtain ⟨N, hN_max, hM_le_N⟩ := Ideal.exists_le_maximal M hMne
  have hspec : (⟨P, hP_prime⟩ : Spec Γ(X, U)) ⤳ ⟨N, hN_max.isPrime⟩ :=
    (PrimeSpectrum.le_iff_specializes ⟨P, hP_prime⟩ ⟨N, hN_max.isPrime⟩).mp (hPM.trans hM_le_N)
  have hspec_x : x ⤳ hU.fromSpec ⟨N, hN_max.isPrime⟩ := by
    have h' := hspec.map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf ⟨x, hxi⟩] at h'
  have hx_eq : hU.fromSpec ⟨N, hN_max.isPrime⟩ = x :=
    Set.mem_singleton_iff.mp (hx.closure_eq ▸ specializes_iff_mem_closure.mp hspec_x)
  have hPN : P = N := congrArg PrimeSpectrum.asIdeal
    (hU.fromSpec.injective ((hU.fromSpec_primeIdealOf ⟨x, hxi⟩).trans hx_eq.symm))
  have hPM_eq : P = M := le_antisymm hPM (hPN ▸ hM_le_N)
  exact hgP (by change g ∈ P; rw [hPM_eq]; exact hgM)

/-- Over an algebraically closed field `k`, every maximal ideal `P` of `MvPolynomial ι k` (`ι` finite)
is the kernel of `MvPolynomial.aeval a` for some `a : ι → k`. -/
private lemma mvPoly_maximal_exists_eval [IsAlgClosed k] {ι : Type*} [Finite ι]
    (P : Ideal (MvPolynomial ι k)) [hP : P.IsMaximal] :
    ∃ a : ι → k, ∀ p : MvPolynomial ι k, p ∈ P ↔ MvPolynomial.aeval a p = 0 := by
  obtain ⟨a, ha⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hP
  refine ⟨a, fun p => ?_⟩
  rw [ha, MvPolynomial.mem_vanishingIdeal_singleton_iff]

/-- For any closed point `x` (`IsClosed {x}`) and any distinct point `y ≠ x` in `ℙ^N_k` over an
algebraically closed field `k`, there exists a degree-1 section `ℓ : ((O1N k N).powMod 1).Sections`
such that `ℓ x () ∈ 𝔪_x` and `IsUnit (ℓ y ())`. -/
theorem exists_linear_form_vanishing_at_of_ne [IsAlgClosed k] {N : ℕ}
    {x y : PN k N} (hx : IsClosed ({x} : Set (PN k N))) (hxy : y ≠ x) :
    ∃ ℓ : ((O1N k N).powMod 1).Sections,
      (show (PN k N).Os x from ℓ.app x ()) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) ∧
      IsUnit (show (PN k N).Os y from ℓ.app y ()) := by
  have hmain : ∀ (i : Fin (N + 1)), x ∈ PSpace.relChart (Sp k) i → y ∈ PSpace.relChart (Sp k) i →
      ∃ ℓ : ((O1N k N).powMod 1).Sections,
        (show (PN k N).Os x from ℓ.app x ()) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) ∧
        IsUnit (show (PN k N).Os y from ℓ.app y ()) := by
    intro i hxi hyi
    let Ui : (PN k N).Opens := PSpace.relChart (Sp k) i
    have hUi : IsAffineOpen Ui := PSpace.isAffineOpen_relChart (Sp k) i
    let Px : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨x, hxi⟩).asIdeal
    let Py : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨y, hyi⟩).asIdeal
    have hPx_max : Px.IsMaximal := isMaximal_primeIdealOf_of_isClosed hUi hxi hx
    have hPy_prime : Py.IsPrime := (hUi.primeIdealOf ⟨y, hyi⟩).isPrime
    let e : MvPolynomial { l : Fin (N + 1) // l ≠ i } k ≃+* Γ(PN k N, Ui) :=
      PSpace.relChartSpecEquiv (CommRingCat.of k) i
    let Qx : Ideal (MvPolynomial { l : Fin (N + 1) // l ≠ i } k) := Px.comap e.toRingHom
    have hQx_max : Qx.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
    obtain ⟨a, ha⟩ := mvPoly_maximal_exists_eval k Qx
    let : Algebra k (Γ(PN k N, Ui) ⧸ Py) :=
      (RingHom.comp (Ideal.Quotient.mk Py)
        ((πPN k N).appLE ⊤ Ui le_top |>.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
    have hex_l : ∃ l : { l : Fin (N + 1) // l ≠ i },
        PSpace.relRatio (Sp k) i l.1 -
          (πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l)) ∉ Py := by
      by_contra hall
      push Not at hall
      let ev_y : MvPolynomial { l : Fin (N + 1) // l ≠ i } k →+* (Γ(PN k N, Ui) ⧸ Py) :=
        (Ideal.Quotient.mk Py).comp e.toRingHom
      have hev_eq : ev_y = (algebraMap k (Γ(PN k N, Ui) ⧸ Py)).comp (MvPolynomial.aeval a).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [ev_y, RingHom.comp_apply]
          have h1 : e (MvPolynomial.C c) =
              (πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) :=
            PSpace.relChartSpecEquiv_C (CommRingCat.of k) i c
          change Ideal.Quotient.mk Py (e (MvPolynomial.C c)) =
            algebraMap k (Γ(PN k N, Ui) ⧸ Py) ((MvPolynomial.aeval a) (MvPolynomial.C c))
          rw [MvPolynomial.aeval_C, h1]
          rfl
        · intro l
          simp only [ev_y, RingHom.comp_apply]
          have hX : e (MvPolynomial.X l) = PSpace.relRatio (Sp k) i l.1 :=
            PSpace.relChartSpecEquiv_X (CommRingCat.of k) i l
          change Ideal.Quotient.mk Py (e (MvPolynomial.X l)) =
            algebraMap k (Γ(PN k N, Ui) ⧸ Py) ((MvPolynomial.aeval a) (MvPolynomial.X l))
          rw [MvPolynomial.aeval_X, hX]
          have hmem := hall l
          have h0 : Ideal.Quotient.mk Py (PSpace.relRatio (Sp k) i l.1 -
              (πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          rw [map_sub, sub_eq_zero] at h0
          exact h0
      have hQ_eq : Py.comap e.toRingHom = Qx := by
        ext p
        rw [Ideal.mem_comap, show Qx = Px.comap e.toRingHom from rfl, Ideal.mem_comap]
        change e p ∈ Py ↔ e p ∈ Px
        have h0 : e p ∈ Py ↔ ev_y p = 0 := (Ideal.Quotient.eq_zero_iff_mem).symm
        rw [h0]
        change ev_y p = 0 ↔ e p ∈ Px
        rw [hev_eq, RingHom.comp_apply, map_eq_zero_iff _ (RingHom.injective _)]
        change (MvPolynomial.aeval a) p = 0 ↔ e p ∈ Px
        rw [← ha p]
        rfl
      have hPy_eq_Px : Py = Px := by
        ext f
        have hf := Ideal.ext_iff.mp hQ_eq (e.symm f)
        rw [Ideal.mem_comap, Ideal.mem_comap] at hf
        change e (e.symm f) ∈ Py ↔ e (e.symm f) ∈ Px at hf
        simpa using hf
      exact hxy (by
        have h1 : (⟨x, hxi⟩ : Ui) = ⟨y, hyi⟩ := by
          apply hUi.isoSpec.hom.injective
          exact PrimeSpectrum.ext hPy_eq_Px.symm
        exact (congrArg Subtype.val h1).symm)
    obtain ⟨l, hl⟩ := hex_l
    let c : (PN k N).𝒪.Sections := (πPN k N).spSections (a l)
    let r_lin : (PN k N).Raw := fun w =>
      PSpace.relX (Sp k) l.1 w - (show (PN k N).Os w from c.app w ()) * PSpace.relX (Sp k) i w
    have hr_reg : (O1N k N).Reg r_lin := fun w => by
      have hc : ((O1N k N) ^ (0 : ℤ)).RegAt w (fun z => (show (PN k N).Os z from c.app z ())) := by
        show ((O1N k N) ^ (0 : ℤ)).toMod.RegAt w (fun z => (show (PN k N).Os z from c.app z ()))
        rw [zpow_zero]
        exact (1 : (PN k N).Line).reg_sections c w
      have hXi : ((O1N k N) ^ (1 : ℤ)).RegAt w (PSpace.relX (Sp k) i) := by
        rw [zpow_one]; exact PSpace.reg_relX (Sp k) i w
      have hmul : ((O1N k N) ^ (0 + 1 : ℤ)).RegAt w
          (fun z => (show (PN k N).Os z from c.app z ()) * PSpace.relX (Sp k) i z) :=
        regAt_zpow_mul (O1N k N) 0 1 hc hXi
      have hmul' : (O1N k N).RegAt w
          (fun z => (show (PN k N).Os z from c.app z ()) * PSpace.relX (Sp k) i z) := by
        simpa [zero_add] using hmul
      exact (PSpace.reg_relX (Sp k) l.1 w).sub hmul'
    refine ⟨powModOneSec (O1N k N) ((O1N k N).sectionOfReg r_lin hr_reg), ?_, ?_⟩
    · rw [powModOneSec_apply, LineBundle.sectionOfReg_apply]
      have hmul : r_lin x = PSpace.relX (Sp k) i x *
          (PN k N).germOs Ui x hxi (PSpace.relRatio (Sp k) i l.1 -
            (πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) := by
        have h1 := PSpace.relX_mul_relRatio (Sp k) i l.1 x hxi
        have hC : (PN k N).germOs Ui x hxi
            ((πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) =
            (show (PN k N).Os x from c.app x ()) := by
          have hres := (PN k N).germOs_res (homOfLE (le_top : Ui ≤ (πPN k N) ⁻¹ᵁ ⊤)) x hxi
            ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l)))
          have hsp : (show (PN k N).Os x from (πPN k N).spStalk x (a l)) =
              (PN k N).germOs ((πPN k N) ⁻¹ᵁ ⊤) x trivial
                ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) := by
            change (πPN k N).mapOs x (Sp.raw (a l) (πPN k N x)) = _
            rw [Sp.raw_eq_germ]
            exact (πPN k N).mapOs_germOs ⊤ x trivial _
          exact hres.trans hsp.symm
        rw [map_sub, hC, mul_sub, h1, mul_comm (PSpace.relX (Sp k) i x)]
      change r_lin x ∈ IsLocalRing.maximalIdeal ((PN k N).Os x)
      rw [hmul]
      refine Ideal.mul_mem_left _ _ (germOs_mem_maximalIdeal_of_mem_primeIdeal hUi hxi ?_)
      have heq : PSpace.relRatio (Sp k) i l.1 -
          (πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l)) =
          e (MvPolynomial.X l - MvPolynomial.C (a l)) := by
        dsimp only [e]
        rw [map_sub, PSpace.relChartSpecEquiv_X, PSpace.relChartSpecEquiv_C]
      rw [heq]
      have ha_mem : MvPolynomial.X l - MvPolynomial.C (a l) ∈ Qx := (ha _).mpr (by simp)
      exact ha_mem
    · rw [powModOneSec_apply, LineBundle.sectionOfReg_apply]
      have hmul : r_lin y = PSpace.relX (Sp k) i y *
          (PN k N).germOs Ui y hyi (PSpace.relRatio (Sp k) i l.1 -
            (πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) := by
        have h1 := PSpace.relX_mul_relRatio (Sp k) i l.1 y hyi
        have hC : (PN k N).germOs Ui y hyi
            ((πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) =
            (show (PN k N).Os y from c.app y ()) := by
          have hres := (PN k N).germOs_res (homOfLE (le_top : Ui ≤ (πPN k N) ⁻¹ᵁ ⊤)) y hyi
            ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l)))
          have hsp : (show (PN k N).Os y from (πPN k N).spStalk y (a l)) =
              (PN k N).germOs ((πPN k N) ⁻¹ᵁ ⊤) y trivial
                ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a l))) := by
            change (πPN k N).mapOs y (Sp.raw (a l) (πPN k N y)) = _
            rw [Sp.raw_eq_germ]
            exact (πPN k N).mapOs_germOs ⊤ y trivial _
          exact hres.trans hsp.symm
        rw [map_sub, hC, mul_sub, h1, mul_comm (PSpace.relX (Sp k) i y)]
      change IsUnit (r_lin y)
      rw [hmul]
      have hXi_u : IsUnit (PSpace.relX (Sp k) i y) := (PSpace.isUnit_relX (Sp k) i y).mpr hyi
      refine hXi_u.mul ?_
      let : Algebra Γ(PN k N, Ui) ((PN k N).Os y) := ((PN k N).germOs Ui y hyi).toAlgebra
      have hloc : IsLocalization Py.primeCompl ((PN k N).Os y) := hUi.isLocalization_stalk ⟨y, hyi⟩
      exact IsLocalization.map_units (M := Py.primeCompl) (S := (PN k N).Os y) ⟨_, hl⟩
  obtain ⟨j, hyj⟩ := PSpace.exists_mem_relChart (Sp k) y
  by_cases hxj : x ∈ PSpace.relChart (Sp k) j
  · exact hmain j hxj hyj
  · let s_j : ((O1N k N).powMod 1).Sections :=
      powModOneSec (O1N k N) ((O1N k N).sectionOfReg (PSpace.relX (Sp k) j) (PSpace.reg_relX (Sp k) j))
    refine ⟨s_j, ?_, ?_⟩
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      rw [powModOneSec_apply, LineBundle.sectionOfReg_apply] at hu
      exact hxj ((PSpace.isUnit_relX (Sp k) j x).mp hu)
    · rw [powModOneSec_apply, LineBundle.sectionOfReg_apply]
      exact (PSpace.isUnit_relX (Sp k) j y).mpr hyj

/-- For any finite set `S : Finset (PN k N)` of closed points and `x ∉ S`, there exists a global
section `s` of `(O1N k N).powMod S.card` vanishing at every `y ∈ S` (`s y () ∈ 𝔪_y`) and a unit at `x`. -/
theorem exists_section_O1N_pow_vanishing_on_finset_ne [IsAlgClosed k] {N : ℕ}
    (S : Finset (PN k N)) (hSclosed : ∀ y ∈ S, IsClosed ({y} : Set (PN k N)))
    {x : PN k N} (hx : x ∉ S) :
    ∃ s : ((O1N k N).powMod (S.card : ℤ)).Sections,
      (∀ y ∈ S, (show (PN k N).Os y from s.app y ()) ∈ IsLocalRing.maximalIdeal ((PN k N).Os y)) ∧
      IsUnit (show (PN k N).Os x from s.app x ()) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨powModConstSec (O1N k N) 1, by simp, ?_⟩
    rw [powModConstSec_apply]
    exact isUnit_one
  | @insert y T hy ih =>
    have hxT : x ∉ T := fun h => hx (Finset.mem_insert_of_mem h)
    have hxy : y ≠ x := fun h => hx (h ▸ Finset.mem_insert_self y T)
    have hyclosed : IsClosed ({y} : Set (PN k N)) := hSclosed y (Finset.mem_insert_self y T)
    obtain ⟨ℓ, hℓy, hℓx⟩ := exists_linear_form_vanishing_at_of_ne k hyclosed (Ne.symm hxy)
    obtain ⟨s₂, hs₂T, hs₂x⟩ := ih (fun z hz => hSclosed z (Finset.mem_insert_of_mem hz)) hxT
    have hcard : (1 : ℤ) + (T.card : ℤ) = ((insert y T).card : ℤ) := by
      rw [Finset.card_insert_of_notMem hy]; push_cast; ring
    let ℓ1 : ((O1N k N).powMod (1 : ℤ)).Sections := ℓ
    refine ⟨hcard ▸ powModMulSec (O1N k N) ℓ1 s₂, ?_, ?_⟩
    · intro z hz
      have hgen : ∀ {u v : ℤ} (h : u = v) (t : ((O1N k N).powMod u).Sections) (w : PN k N),
          (show (PN k N).Os w from (h ▸ t).app w ()) = (show (PN k N).Os w from t.app w ()) := by
        rintro u _ rfl t w; rfl
      rw [hgen hcard _ z, powModMulSec_apply]
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · exact Ideal.mul_mem_right _ _ hℓy
      · exact Ideal.mul_mem_left _ _ (hs₂T z hzT)
    · have hgen : ∀ {u v : ℤ} (h : u = v) (t : ((O1N k N).powMod u).Sections) (w : PN k N),
          (show (PN k N).Os w from (h ▸ t).app w ()) = (show (PN k N).Os w from t.app w ()) := by
        rintro u _ rfl t w; rfl
      rw [hgen hcard _ x, powModMulSec_apply]
      exact hℓx.mul hs₂x

/-- For any morphism `j : C ⟶ PN k N`, any closed point `x` of `ℙ^N_k`, and any
`y : C` with `j y ≠ x`, there exists a degree-1 section `ℓ` of `(O1N k N).powMod 1` such that
`ℓ x () ∈ 𝔪_x` and `IsUnit (ℓ (j y) ())`. -/
theorem exists_hyperplane_through_x_not_vanishing_at [IsAlgClosed k] {N : ℕ} {C : Scheme.{0}}
    (j : C ⟶ PN k N) {x : PN k N} (hx : IsClosed ({x} : Set (PN k N)))
    {y : C} (hy : j y ≠ x) :
    ∃ ℓ : ((O1N k N).powMod 1).Sections,
      (show (PN k N).Os x from ℓ.app x ()) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) ∧
      IsUnit (show (PN k N).Os (j y) from ℓ.app (j y) ()) :=
  exists_linear_form_vanishing_at_of_ne k hx hy

/-- Any quasi-coherent sheaf on `ℙ^N_k` supported on a finite set `S` of closed points
has vanishing cohomology in all positive degrees (`Q.Acyclic`). -/
theorem acyclic_of_finite_support {N : ℕ} {Q : ModSh (PN k N).𝒪} (hQ : Q.QC)
    (S : Finset (PN k N)) (hSclosed : ∀ x ∈ S, IsClosed ({x} : Set (PN k N)))
    (hsupp : ∀ x ∉ S, Subsingleton (Q x)) :
    Q.Acyclic := by
  have hQ_ac_zero : ∀ (U : (PN k N).Opens), (∀ x ∈ U, x ∉ S) →
      ∀ i : ℤ, Subsingleton (((Q.ab.single 0).openCx U).H i) := by
    intro U hU i
    refine (Q.ab.single 0).cochains_H_zero ((TopSite (PN k N)).yon U) i fun p hp j _ => ?_
    rw [Cx.exact_iff]
    intro x _
    have hsub : Subsingleton (((Q.ab.single 0).stalk p).E j) := by
      refine ⟨fun a b => ?_⟩
      apply Cx.single.ext
      have := hsupp p (hU p hp.down)
      exact Subsingleton.elim (α := Q p) (Cx.single.val a) (Cx.single.val b)
    exact ⟨0, @Subsingleton.elim _ hsub _ x⟩
  have hfin_closed : ∀ (T : Finset (PN k N)), (∀ x ∈ T, IsClosed ({x} : Set (PN k N))) →
      IsClosed (T : Set (PN k N)) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp only [Finset.coe_empty]; exact isClosed_empty
    | @insert a t ha ih =>
      intro ht
      rw [Finset.coe_insert]
      exact (ht a (Finset.mem_insert_self a t)).union
        (ih fun z hz => ht z (Finset.mem_insert_of_mem hz))
  have hS_cl : IsClosed (S : Set (PN k N)) := hfin_closed S hSclosed
  let U0 : (PN k N).Opens := ⟨(S : Set (PN k N))ᶜ, hS_cl.isOpen_compl⟩
  have hW_ex : ∀ x : PN k N, ∃ W : (PN k N).Opens,
      x ∈ S → IsAffineOpen W ∧ x ∈ W ∧ ∀ z ∈ W, z ∈ S → z = x := by
    intro x
    by_cases hxS : x ∈ S
    · have hopen_nhds : (((S.erase x : Finset (PN k N)) : Set (PN k N))ᶜ) ∈ 𝓝 x :=
        (hfin_closed (S.erase x) fun z hz =>
          hSclosed z (Finset.mem_of_mem_erase hz)).isOpen_compl.mem_nhds
          (by simp)
      obtain ⟨W, hW_aff, hxW, hW_sub⟩ := ModSh.exists_affine hopen_nhds
      refine ⟨W, fun _ => ⟨hW_aff, hxW, fun z hz hzS => ?_⟩⟩
      by_contra hne
      exact hW_sub hz (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hzS⟩))
    · exact ⟨⊥, fun h => (hxS h).elim⟩
  choose W hW using hW_ex
  have hmem_sup : ∀ {T : Finset (PN k N)} {z : PN k N},
      z ∈ (T.sup W : (PN k N).Opens) → ∃ y ∈ T, z ∈ W y := by
    intro T
    induction T using Finset.induction with
    | empty => intro z hz; simp at hz
    | @insert a t ha ih =>
      intro z hz
      rw [Finset.sup_insert] at hz
      rcases hz with hza | hzt
      · exact ⟨a, Finset.mem_insert_self a t, hza⟩
      · obtain ⟨y, hyt, hzy⟩ := ih hzt
        exact ⟨y, Finset.mem_insert_of_mem hyt, hzy⟩
  have hcov : ∀ (T : Finset (PN k N)), T ⊆ S →
      ∀ i : ℤ, 0 < i → Subsingleton (((Q.ab.single 0).openCx (U0 ⊔ T.sup W)).H i) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ i _
      simp only [Finset.sup_empty, sup_bot_eq]
      exact hQ_ac_zero U0 (fun _ hx => hx) i
    | @insert x T' hx ih =>
      intro hTS i hi
      have hreassoc : U0 ⊔ (insert x T').sup W = (U0 ⊔ T'.sup W) ⊔ W x := by
        rw [Finset.sup_insert, sup_comm (W x), ← sup_assoc]
      rw [hreassoc]
      have h1 : Subsingleton (((Q.ab.single 0).openCx (U0 ⊔ T'.sup W)).H i) :=
        ih (Finset.Subset.trans (Finset.subset_insert x T') hTS) i hi
      have hxS : x ∈ S := hTS (Finset.mem_insert_self x T')
      have h2 : Subsingleton (((Q.ab.single 0).openCx (W x)).H i) :=
        hQ.acyclicOn (hW x hxS).1 i hi
      have h3 : Subsingleton (((Q.ab.single 0).openCx ((U0 ⊔ T'.sup W) ⊓ W x)).H (i - 1)) := by
        refine hQ_ac_zero _ (fun z hz hzS => ?_) (i - 1)
        have hzx : z = x := (hW x hxS).2.2 z hz.2 hzS
        subst hzx
        rcases hz.1 with hzU0 | hzSup
        · exact hzU0 hzS
        · obtain ⟨y, hyT', hzy⟩ := hmem_sup hzSup
          have hyS : y ∈ S := hTS (Finset.mem_insert_of_mem hyT')
          have hzy_eq : z = y := (hW y hyS).2.2 z hzy hzS
          exact hx (hzy_eq ▸ hyT')
      exact CxSh.vanishes_sup (Q.ab.single 0) (U0 ⊔ T'.sup W) (W x) i h1 h2 h3
  have htop : U0 ⊔ S.sup W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hxS : x ∈ S
    · exact Or.inr (Finset.le_sup (f := W) hxS (hW x hxS).2.1)
    · exact Or.inl hxS
  intro i hi
  have hsup_ac := hcov S Finset.Subset.rfl i hi
  rw [htop] at hsup_ac
  exact ((Q.ab.single 0).topRes_qiso i).1.subsingleton

/-- Underlying `(PN k N).𝒪.stalk x` value of a global section of `(O1N k N).powMod a`. -/
def powModVal (a : ℤ) (s : ((O1N k N).powMod a).Sections) : (PN k N).Raw :=
  fun x => s.app x ()

/-- Twist-multiplication homomorphism `(M.twist (O1N^b)) → (M.twist (O1N^(a+b)))`
induced by a global section `s` of `(O1N k N).powMod a`. -/
def mulTwistHom {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (a b : ℕ)
    (s : ((O1N k N).powMod (a : ℤ)).Sections) :
    (M.twist (O1N k N ^ (b : ℤ))).Hom (M.twist (O1N k N ^ ((a + b : ℕ) : ℤ))) where
  stalk x :=
    { toFun := fun v => powModVal k (a : ℤ) s x • v
      map_add' := fun u v => smul_add _ u v
      map_smul' := fun r v => by
        let ax : (PN k N).𝒪.stalk x := powModVal k (a : ℤ) s x
        change ax • (r • v) = r • (ax • v)
        exact smul_comm ax r v }
  good := Sheets.map_iff_regAt.mpr fun y m hm => by
    have hs : (O1N k N ^ (a : ℤ)).RegAt y (powModVal k (a : ℤ) s) :=
      (O1N k N ^ (a : ℤ)).reg_sections s y
    have hm' : M.TwRegAt (O1N k N ^ (b : ℤ)) y m := hm
    have hmul : M.TwRegAt ((O1N k N ^ (a : ℤ)) * (O1N k N ^ (b : ℤ))) y
        (powModVal k (a : ℤ) s • m) :=
      hm'.smul hs
    have heq : (O1N k N ^ (a : ℤ)) * (O1N k N ^ (b : ℤ)) = O1N k N ^ ((a + b : ℕ) : ℤ) := by
      rw [← zpow_add, Nat.cast_add]
    rw [heq] at hmul
    exact hmul

@[simp] lemma mulTwistHom_apply {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (a b : ℕ)
    (s : ((O1N k N).powMod (a : ℤ)).Sections) (x : PN k N) (v : (M.twist (O1N k N ^ (b : ℤ))) x) :
    (mulTwistHom k M a b s x v : (M.twist (O1N k N ^ ((a + b : ℕ) : ℤ))) x) =
      powModVal k (a : ℤ) s x • v := rfl

/-- Canonical identification of `M.Sections` with `(M.twist (O1N k N ^ (0 : ℤ))).Sections`. -/
def twistZeroSec {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (s₀ : M.Sections) :
    (M.twist (O1N k N ^ (0 : ℤ))).Sections where
  app x _ := s₀.app x ()
  map U _ _ := by
    have hgood : (M.twist (O1N k N ^ (0 : ℤ))).sheets.Good (U := ⊤) (fun x _ => s₀.app x ()) :=
      fun p _ => ⟨fun w => s₀.app w (),
        ⟨1, by rw [zpow_zero]; exact LineBundle.regAt_one (PN k N).𝒪 p,
          by rw [inv_one, Units.val_one, one_smul]
             exact ⟨⊤, trivial, s₀.isGlobal ⊤⟩⟩,
        Eventually.of_forall fun _ _ => rfl⟩
    have hres := hgood.res (homOfLE (le_top : U ≤ ⊤))
    have hEq : (fun p (_ : (TopSite (PN k N)).ptOver U p) => s₀.app p ()) =
        fun p _ => s₀.app p () := by
      funext p z; rfl
    exact hEq.symm ▸ hres

@[simp] lemma twistZeroSec_apply {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪)
    (s₀ : M.Sections) (x : PN k N) :
    (twistZeroSec k M s₀).app x () = s₀.app x () := rfl

/-- Evaluation map `H^0(ℙ^N, O(m)) → H^0(ℙ^N, M(m))` sending `u` to `u • s₀`,
where `s₀ : M.Sections` is a fixed global section of `M` (e.g., `1` on `𝒪_C` or a generator on a skyscraper). -/
def evalQSec {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (m : ℕ) (s₀ : M.Sections)
    (u : ((O1N k N).powMod (m : ℤ)).Sections) :
    (M.twist (O1N k N ^ (m : ℤ))).Sections :=
  (mulTwistHom k M m 0 u).sections (twistZeroSec k M s₀)

@[simp] lemma evalQSec_apply {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (m : ℕ) (s₀ : M.Sections)
    (u : ((O1N k N).powMod (m : ℤ)).Sections) (x : PN k N) :
    (evalQSec k M m s₀ u).app x () = powModVal k (m : ℤ) u x • s₀.app x () := rfl

lemma evalQSec_add {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (m : ℕ) (s₀ : M.Sections)
    (u₁ u₂ : ((O1N k N).powMod (m : ℤ)).Sections) :
    evalQSec k M m s₀ (u₁ + u₂) = evalQSec k M m s₀ u₁ + evalQSec k M m s₀ u₂ := by
  apply Sheets.Hom.ext
  funext x u
  cases u
  rw [evalQSec_apply]
  change powModVal k (m : ℤ) (u₁ + u₂) x • s₀.app x () =
    (evalQSec k M m s₀ u₁).app x () + (evalQSec k M m s₀ u₂).app x ()
  rw [evalQSec_apply, evalQSec_apply]
  let a₁ : (PN k N).Os x := powModVal k (m : ℤ) u₁ x
  let a₂ : (PN k N).Os x := powModVal k (m : ℤ) u₂ x
  change (a₁ + a₂) • s₀.app x () = a₁ • s₀.app x () + a₂ • s₀.app x ()
  exact add_smul a₁ a₂ (s₀.app x ())

lemma evalQSec_smul {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (m : ℕ) (s₀ : M.Sections) (c : k)
    (u : ((O1N k N).powMod (m : ℤ)).Sections) :
    let _ : Module k ((O1N k N).powMod (m : ℤ)).Sections :=
      Module.compHom ((O1N k N).powMod (m : ℤ)).Sections (πPN k N).spSections
    let _ : Module k (M.twist (O1N k N ^ (m : ℤ))).Sections :=
      Module.compHom (M.twist (O1N k N ^ (m : ℤ))).Sections (πPN k N).spSections
    evalQSec k M m s₀ (c • u) = c • evalQSec k M m s₀ u := by
  let _ : Module k ((O1N k N).powMod (m : ℤ)).Sections :=
    Module.compHom ((O1N k N).powMod (m : ℤ)).Sections (πPN k N).spSections
  let _ : Module k (M.twist (O1N k N ^ (m : ℤ))).Sections :=
    Module.compHom (M.twist (O1N k N ^ (m : ℤ))).Sections (πPN k N).spSections
  apply Sheets.Hom.ext
  funext x u'
  cases u'
  rw [evalQSec_apply]
  let cx : (PN k N).Os x := ((πPN k N).spSections c).app x ()
  let ux : (PN k N).Os x := powModVal k (m : ℤ) u x
  have hmul : powModVal k (m : ℤ) (c • u) x = cx * ux := rfl
  change powModVal k (m : ℤ) (c • u) x • s₀.app x () = cx • (evalQSec k M m s₀ u).app x ()
  rw [hmul, evalQSec_apply]
  change (cx * ux) • s₀.app x () = cx • (ux • s₀.app x ())
  rw [mul_smul]

lemma evalQSec_zero {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (m : ℕ) (s₀ : M.Sections) :
    evalQSec k M m s₀ 0 = 0 := by
  apply Sheets.Hom.ext
  funext x u
  cases u
  rw [evalQSec_apply]
  change (0 : (PN k N).Os x) • s₀.app x () = 0
  exact zero_smul _ _

lemma evalQSec_comp {N : ℕ} {M M' : ModSh.{0, 0, 0} (PN k N).𝒪} (f : M.Hom M') (m : ℕ)
    (s₀ : M.Sections) (u : ((O1N k N).powMod (m : ℤ)).Sections) :
    (f.twist (O1N k N ^ (m : ℤ))).sections (evalQSec k M m s₀ u) = evalQSec k M' m (f.sections s₀) u := by
  apply Sheets.Hom.ext
  funext x u'
  cases u'
  simp only [ModSh.Hom.sections_apply, evalQSec_apply]
  change f x (powModVal k (m : ℤ) u x • s₀.app x ()) = powModVal k (m : ℤ) u x • f x (s₀.app x ())
  rw [map_smul]

lemma evalQSec_mul {N : ℕ} (M : ModSh.{0, 0, 0} (PN k N).𝒪) (a b : ℕ) (s₀ : M.Sections)
    (s : ((O1N k N).powMod (a : ℤ)).Sections)
    (u : ((O1N k N).powMod (b : ℤ)).Sections) :
    (mulTwistHom k M a b s).sections (evalQSec k M b s₀ u) =
      (show (a : ℤ) + (b : ℤ) = ((a + b : ℕ) : ℤ) from by push_cast; rfl) ▸
        evalQSec k M (a + b) s₀ (powModMulSec (O1N k N) s u) := by
  apply Sheets.Hom.ext
  funext x u'
  cases u'
  simp only [ModSh.Hom.sections_apply, evalQSec_apply]
  let sa : (PN k N).Os x := powModVal k (a : ℤ) s x
  let ub : (PN k N).Os x := powModVal k (b : ℤ) u x
  have hmul_val : powModVal k ((a + b : ℕ) : ℤ) (powModMulSec (O1N k N) s u) x = sa * ub :=
    powModMulSec_apply (O1N k N) s u x
  change sa • (ub • s₀.app x ()) =
    powModVal k ((a + b : ℕ) : ℤ) (powModMulSec (O1N k N) s u) x • s₀.app x ()
  rw [hmul_val, mul_smul]

/-- For any finite set `S` of closed points in `ℙ^N_k` and any `x ∈ S`, there exists an affine open
neighborhood `W` of `x` isolating `x` inside `S` (`∀ z ∈ W, z ∈ S → z = x`). -/
private lemma exists_affine_isolating_point {N : ℕ} (S : Finset (PN k N))
    (hSclosed : ∀ y ∈ S, IsClosed ({y} : Set (PN k N)))
    {x : PN k N} (_hxS : x ∈ S) :
    ∃ W : (PN k N).Opens, IsAffineOpen W ∧ x ∈ W ∧ ∀ z ∈ W, z ∈ S → z = x := by
  have hfin_closed : ∀ (T : Finset (PN k N)), (∀ y ∈ T, IsClosed ({y} : Set (PN k N))) →
      IsClosed (T : Set (PN k N)) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp only [Finset.coe_empty]; exact isClosed_empty
    | @insert a t ha ih =>
      intro ht; rw [Finset.coe_insert]
      exact (ht a (Finset.mem_insert_self a t)).union
        (ih fun z hz => ht z (Finset.mem_insert_of_mem hz))
  have hopen : (((S.erase x : Finset (PN k N)) : Set (PN k N))ᶜ) ∈ 𝓝 x :=
    (hfin_closed (S.erase x) fun z hz =>
      hSclosed z (Finset.mem_of_mem_erase hz)).isOpen_compl.mem_nhds (by simp)
  obtain ⟨W, hW_aff, hxW, hW_sub⟩ := ModSh.exists_affine hopen
  refine ⟨W, hW_aff, hxW, fun z hz hzS => ?_⟩
  by_contra hne
  exact hW_sub hz (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hzS⟩))

/-- Local section representation of a stalk element: for any `x : PN k N` and `a : Q x`,
there exist an open neighborhood `V` of `x` and a section `sV : Q.Sec V` with `sV.app x ⟨hxV⟩ = a`. -/
private lemma exists_open_sec_eq {N : ℕ} {Q : ModSh.{0, 0, 0} (PN k N).𝒪}
    (x : PN k N) (a : Q x) :
    ∃ (V : (PN k N).Opens) (hxV : x ∈ V) (sV : Q.Sec V), sV.app x ⟨hxV⟩ = a := by
  obtain ⟨U0, hxU0, r, hr, he⟩ := Q.sheets.exists_good a
  exact ⟨U0, hxU0.down, Sheets.mkSec Q.sheets r hr, he⟩

/-- For any sheaf `Q` supported on a finite set `S` of closed points, any `x ∈ S` and any `a : Q x`,
there exists a global section `s : Q.Sections` with `s.app x () = a`. -/
theorem sections_to_stalk_surj {N : ℕ} {Q : ModSh.{0, 0, 0} (PN k N).𝒪}
    (S : Finset (PN k N)) (hSclosed : ∀ y ∈ S, IsClosed ({y} : Set (PN k N)))
    (hsupp : ∀ x ∉ S, Subsingleton (Q x))
    {x : PN k N} (_hxS : x ∈ S) (a : Q x) :
    ∃ s : Q.Sections, s.app x () = a := by
  have hfin_closed : ∀ (T : Finset (PN k N)), (∀ y ∈ T, IsClosed ({y} : Set (PN k N))) →
      IsClosed (T : Set (PN k N)) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp only [Finset.coe_empty]; exact isClosed_empty
    | @insert a t ha ih =>
      intro ht; rw [Finset.coe_insert]
      exact (ht a (Finset.mem_insert_self a t)).union
        (ih fun z hz => ht z (Finset.mem_insert_of_mem hz))
  have hEr_cl : IsClosed ((S.erase x : Finset (PN k N)) : Set (PN k N)) :=
    hfin_closed (S.erase x) fun z hz => hSclosed z (Finset.mem_of_mem_erase hz)
  let UEr : (PN k N).Opens := ⟨((S.erase x : Finset (PN k N)) : Set (PN k N))ᶜ, hEr_cl.isOpen_compl⟩
  obtain ⟨V0, hxV0, sV0, hsV0⟩ := exists_open_sec_eq k x a
  let Wx : (PN k N).Opens := V0 ⊓ UEr
  have hxWx : x ∈ Wx := ⟨hxV0, by simp [UEr]⟩
  let sW : Q.Sec Wx := sV0.res (homOfLE inf_le_left)
  have hsW : sW.app x ⟨hxWx⟩ = a := hsV0
  have hcl : IsClosed (S : Set (PN k N)) := hfin_closed S hSclosed
  let U0 : (PN k N).Opens := ⟨(S : Set (PN k N))ᶜ, hcl.isOpen_compl⟩
  have hW_ex : ∀ y : PN k N, ∃ W : (PN k N).Opens,
      y ∈ S.erase x → IsAffineOpen W ∧ y ∈ W ∧ ∀ z ∈ W, z ∈ S → z = y := by
    intro y
    by_cases hyS : y ∈ S.erase x
    · obtain ⟨W, hW1, hW2, hW3⟩ :=
        exists_affine_isolating_point k S hSclosed (Finset.mem_of_mem_erase hyS)
      exact ⟨W, fun _ => ⟨hW1, hW2, hW3⟩⟩
    · exact ⟨⊥, fun h => (hyS h).elim⟩
  choose W hW using hW_ex
  let fam : (TopSite (PN k N)).Fam Q ⊤ := fun p _ =>
    if h : p ∈ Wx then sW.app p ⟨h⟩ else 0
  have hfam_good : Q.sheets.Good (U := ⊤) fam := by
    refine Q.sheets.locality fun p _ => ?_
    by_cases hpS : p ∈ S
    · by_cases hpWx : p ∈ Wx
      · refine ⟨Wx, ⟨hpWx⟩, homOfLE le_top, rfl, ?_⟩
        have hEq : (fun q (z : (TopSite (PN k N)).ptOver Wx q) =>
            fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = (fun q z => sW.app q z) := by
          funext q z
          change (if h : q ∈ Wx then sW.app q ⟨h⟩ else 0) = sW.app q z
          simp [z.down]
        rw [hEq]
        exact sW.map (U := Wx) (s := fun _ z => z) ((TopSite (PN k N)).chart_good_id Wx)
      · have hpEr : p ∈ S.erase x := Finset.mem_erase.mpr ⟨fun h => hpWx (h ▸ hxWx), hpS⟩
        refine ⟨W p, ⟨(hW p hpEr).2.1⟩, homOfLE le_top, rfl, ?_⟩
        have hEq : (fun q (z : (TopSite (PN k N)).ptOver (W p) q) =>
            fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = 0 := by
          funext q z
          change (if h : q ∈ Wx then sW.app q ⟨h⟩ else 0) = 0
          split_ifs with hqWx
          · have hqnotS : q ∉ S := by
              intro hqS
              have hqp : q = p := (hW p hpEr).2.2 q z.down hqS
              exact hqWx.2 (hqp ▸ hpEr)
            exact @Subsingleton.elim (Q q) (hsupp q hqnotS) _ 0
          · rfl
        rw [hEq]
        exact Q.sheets.good_zero (W p)
    · refine ⟨U0, ⟨hpS⟩, homOfLE le_top, rfl, ?_⟩
      have hEq : (fun q (z : (TopSite (PN k N)).ptOver U0 q) =>
          fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = 0 := by
        funext q z
        change (if h : q ∈ Wx then sW.app q ⟨h⟩ else 0) = 0
        split_ifs with hqWx
        · exact @Subsingleton.elim (Q q) (hsupp q z.down) _ 0
        · rfl
      rw [hEq]
      exact Q.sheets.good_zero U0
  let s : Q.Sections :=
    { app := fun p _ => fam p ⟨trivial⟩
      map := fun U _ _ => by
        have hres := hfam_good.res (homOfLE (le_top : U ≤ ⊤))
        have hEq : (fun p (_ : (TopSite (PN k N)).ptOver U p) => fam p ⟨trivial⟩) =
            fun p z => fam p ⟨(homOfLE (le_top : U ≤ ⊤)).le z.down⟩ := by
          funext p z; rfl
        exact hEq.symm ▸ hres }
  refine ⟨s, ?_⟩
  have hEq : s.app x () = sW.app x ⟨hxWx⟩ := by
    change (if h : x ∈ Wx then sW.app x ⟨h⟩ else 0) = sW.app x ⟨hxWx⟩
    simp [hxWx]
  exact hEq.trans hsW

/-- Two global sections of a sheaf `Q` supported on a finite set `S` that agree at every point
of `S` are equal. -/
theorem sections_restrict_inj {N : ℕ} {Q : ModSh.{0, 0, 0} (PN k N).𝒪}
    (S : Finset (PN k N)) (hsupp : ∀ x ∉ S, Subsingleton (Q x))
    {s₁ s₂ : Q.Sections} (h : ∀ x ∈ S, s₁.app x () = s₂.app x ()) :
    s₁ = s₂ := by
  apply Sheets.Hom.ext
  funext p u
  cases u
  by_cases hpS : p ∈ S
  · exact h p hpS
  · exact @Subsingleton.elim (Q p) (hsupp p hpS) _ _

/-- Local `k`-module structure on stalks of a `ModSh` on `ℙ^N_k`. -/
local instance instModuleKStalkPN {N : ℕ} (Q : ModSh.{0, 0, 0} (PN k N).𝒪) (x : PN k N) :
    Module k (Q x) :=
  Module.compHom (Q x) ((πPN k N).spStalk x)

/-- For `Q.FP` supported on a finite set `S` of closed points, `Q x` is finite-dimensional over `k`
for every `x : PN k N`. -/
theorem finite_stalk_of_fp_finite_support {N : ℕ} {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (hQ : Q.FP)
    (S : Finset (PN k N)) (hSclosed : ∀ y ∈ S, IsClosed ({y} : Set (PN k N)))
    (hsupp : ∀ x ∉ S, Subsingleton (Q x)) (x : PN k N) :
    Module.Finite k (Q x) := by
  by_cases hxS : x ∈ S
  · have hsurj : ∀ a : Q x, ∃ s : Q.Sections, s.app x () = a := fun a =>
      sections_to_stalk_surj k S hSclosed hsupp hxS a
    choose s_of hs_of using hsurj
    let _ : Module k (Q.Sections) := Module.compHom (Q.Sections) (πPN k N).spSections
    have hfinS : Module.Finite k (Q.Sections) := finite_S (πPN k N) hQ
    let ev : Q.Sections →ₗ[k] Q x :=
      { toFun := fun t => t.app x ()
        map_add' := fun _ _ => rfl
        map_smul' := fun c t => by
          change ((πPN k N).spSections c).app x () • t.app x () =
            ((πPN k N).spStalk x c) • t.app x ()
          rfl }
    exact Module.Finite.of_surjective ev (fun a => ⟨s_of a, hs_of a⟩)
  · have : Subsingleton (Q x) := hsupp x hxS
    exact Module.Finite.of_surjective (0 : k →ₗ[k] Q x) (fun a => ⟨0, Subsingleton.elim _ a⟩)

/-- For `Q.FP` supported on a finite set `pts` of closed points and any line bundle `L` on `ℙ^N_k`,
`(Q.twist L).Sections` is finite-dimensional over `k` and has the same `finrank` as `Q.Sections`. -/
theorem finrank_twist_eq {N : ℕ} {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (hQ : Q.FP)
    (pts : Finset (PN k N)) (hSclosed : ∀ y ∈ pts, IsClosed ({y} : Set (PN k N)))
    (hsupp : ∀ x ∉ pts, Subsingleton (Q x)) (L : (PN k N).Line) :
    Module.Finite k (S (πPN k N) (Q.twist L)) ∧
      Module.finrank k (S (πPN k N) (Q.twist L)) = Module.finrank k (S (πPN k N) Q) := by
  have hQt_FP : (Q.twist L).FP := hQ.twist L
  have hQt_supp : ∀ x ∉ pts, Subsingleton ((Q.twist L) x) := fun x hxS => by
    have : Subsingleton (Q x) := hsupp x hxS
    refine ⟨fun a b => ?_⟩
    obtain ⟨u, _⟩ := L.exists_frame x
    have hu1 : (show (PN k N).Os x from u.val x) * (show (PN k N).Os x from (u⁻¹).val x) = 1 :=
      congrFun (congrArg Units.val (mul_inv_cancel u)) x
    have h1 : (show (PN k N).Os x from (u⁻¹).val x) • a =
        (show (PN k N).Os x from (u⁻¹).val x) • b :=
      @Subsingleton.elim (Q x) (hsupp x hxS) _ _
    calc a = ((show (PN k N).Os x from u.val x) * (show (PN k N).Os x from (u⁻¹).val x)) • a := by
          rw [hu1, one_smul]
      _ = (show (PN k N).Os x from u.val x) • ((show (PN k N).Os x from (u⁻¹).val x) • a) :=
          mul_smul _ _ _
      _ = (show (PN k N).Os x from u.val x) • ((show (PN k N).Os x from (u⁻¹).val x) • b) := by
          rw [h1]
      _ = ((show (PN k N).Os x from u.val x) * (show (PN k N).Os x from (u⁻¹).val x)) • b :=
          (mul_smul _ _ _).symm
      _ = b := by rw [hu1, one_smul]
  have hfinQt : Module.Finite k (S (πPN k N) (Q.twist L)) := finite_S (πPN k N) hQt_FP
  refine ⟨hfinQt, ?_⟩
  have hpi_finrank : ∀ (M : ModSh.{0, 0, 0} (PN k N).𝒪) (hM : M.FP) (hMs : ∀ x ∉ pts, Subsingleton (M x)),
      Module.finrank k (S (πPN k N) M) = ∑ x ∈ pts, Module.finrank k (M x) := by
    intro M hM hMs
    have : ∀ i : pts, Module.Finite k (M.stalk i.1) := fun i =>
      finite_stalk_of_fp_finite_support k hM pts hSclosed hMs i.1
    let eM : S (πPN k N) M ≃ₗ[k] (∀ x : pts, M x.1) :=
      { toFun := fun s x => s.app x.1 ()
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => by
          have hfin_closed : ∀ (T : Finset (PN k N)), (∀ y ∈ T, IsClosed ({y} : Set (PN k N))) →
              IsClosed (T : Set (PN k N)) := by
            intro T
            induction T using Finset.induction with
            | empty => intro _; simp only [Finset.coe_empty]; exact isClosed_empty
            | @insert a t ha ih =>
              intro ht; rw [Finset.coe_insert]
              exact (ht a (Finset.mem_insert_self a t)).union
                (ih fun z hz => ht z (Finset.mem_insert_of_mem hz))
          have hsec_y : ∀ y : pts, ∃ W : (PN k N).Opens,
              ∃ hyW : y.1 ∈ W, ∃ sW : M.Sec W,
                (∀ z (hz : z ∈ W), sW.app z ⟨hz⟩ = if h : z ∈ pts then f ⟨z, h⟩ else (0 : M z)) := by
            intro y
            have hEr_cl : IsClosed ((pts.erase y.1 : Finset (PN k N)) : Set (PN k N)) :=
              hfin_closed (pts.erase y.1) fun z hz => hSclosed z (Finset.mem_of_mem_erase hz)
            let UEr : (PN k N).Opens := ⟨((pts.erase y.1 : Finset (PN k N)) : Set (PN k N))ᶜ, hEr_cl.isOpen_compl⟩
            obtain ⟨V0, hyV0, sV0, hsV0⟩ := exists_open_sec_eq k y.1 (f y)
            let W : (PN k N).Opens := V0 ⊓ UEr
            have hyW : y.1 ∈ W := ⟨hyV0, by simp [UEr]⟩
            refine ⟨W, hyW, sV0.res (homOfLE inf_le_left), fun z hz => ?_⟩
            split_ifs with hzpts
            · have hzy : z = y.1 := by
                by_contra hne
                exact hz.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hzpts⟩))
              subst hzy
              exact hsV0
            · exact @Subsingleton.elim (M z) (hMs z hzpts) _ 0
          choose W hW sW hsW using hsec_y
          have hmem_sup : ∀ {T : Finset pts} {z : PN k N},
              z ∈ (T.sup W : (PN k N).Opens) → ∃ y : pts, z ∈ W y := by
            intro T
            induction T using Finset.induction with
            | empty => intro z hz; simp at hz
            | @insert b t hb ih =>
              intro z hz; rw [Finset.sup_insert] at hz
              rcases hz with hzb | hzt
              · exact ⟨b, hzb⟩
              · exact ih hzt
          let Wcov : (PN k N).Opens := Finset.univ.sup W
          let fam_cov : (TopSite (PN k N)).Fam M Wcov := fun z hz =>
            let y := (hmem_sup hz.down).choose
            have hy := (hmem_sup hz.down).choose_spec
            (sW y).app z ⟨hy⟩
          have hW_le_cov : ∀ y : pts, W y ≤ Wcov := fun y =>
            Finset.le_sup (f := W) (Finset.mem_univ y)
          have hfam_cov_good : M.sheets.Good (U := Wcov) fam_cov := by
            refine M.sheets.locality fun p hp => ?_
            obtain ⟨y, hpy⟩ := hmem_sup hp.down
            refine ⟨W y, ⟨hpy⟩, homOfLE (hW_le_cov y), rfl, ?_⟩
            have hEq : (fun q (z : (TopSite (PN k N)).ptOver (W y) q) =>
                fam_cov q ((TopSite (PN k N)).map (homOfLE (hW_le_cov y)) q z)) =
                (fun q z => (sW y).app q z) := by
              funext q z
              dsimp only [fam_cov]
              have h1 := hsW y q z.down
              have h2 := hsW (hmem_sup (hW_le_cov y z.down)).choose q (hmem_sup (hW_le_cov y z.down)).choose_spec
              exact h2.trans h1.symm
            rw [hEq]
            exact (sW y).map (U := W y) (s := fun _ z => z) ((TopSite (PN k N)).chart_good_id (W y))
          let fam : (TopSite (PN k N)).Fam M ⊤ := fun p _ =>
            if h : p ∈ pts then f ⟨p, h⟩ else (0 : M p)
          have hgood : M.sheets.Good (U := ⊤) fam := by
            refine M.sheets.locality fun p _ => ?_
            by_cases hpS : p ∈ pts
            · refine ⟨Wcov, ⟨hW_le_cov ⟨p, hpS⟩ (hW ⟨p, hpS⟩)⟩, homOfLE le_top, rfl, ?_⟩
              have hEq : (fun q (z : (TopSite (PN k N)).ptOver Wcov q) =>
                  fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = fam_cov := by
                funext q z
                obtain ⟨y, hqy⟩ := hmem_sup z.down
                have h1 := hsW y q hqy
                dsimp only [fam_cov]
                have h2 := hsW (hmem_sup z.down).choose q (hmem_sup z.down).choose_spec
                change (if h : q ∈ pts then f ⟨q, h⟩ else (0 : M q)) = _
                rw [← h2]
              rw [hEq]
              exact hfam_cov_good
            · refine ⟨⟨(pts : Set (PN k N))ᶜ, (hfin_closed pts hSclosed).isOpen_compl⟩, ⟨hpS⟩,
                homOfLE le_top, rfl, ?_⟩
              have hEq : (fun q (z : (TopSite (PN k N)).ptOver ⟨(pts : Set (PN k N))ᶜ, (hfin_closed pts hSclosed).isOpen_compl⟩ q) =>
                  fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = 0 := by
                funext q z
                change (if h : q ∈ pts then f ⟨q, h⟩ else (0 : M q)) = 0
                have hqnot : q ∉ pts := z.down
                simp [hqnot]
              rw [hEq]
              exact M.sheets.good_zero _
          exact ({ app := fun p _ => fam p ⟨trivial⟩
                   map := fun U _ _ => by
                     have hres := hgood.res (homOfLE (le_top : U ≤ ⊤))
                     have hEq : (fun p (_ : (TopSite (PN k N)).ptOver U p) => fam p ⟨trivial⟩) =
                         fun p z => fam p ⟨(homOfLE (le_top : U ≤ ⊤)).le z.down⟩ := by
                       funext p z; rfl
                     exact hEq.symm ▸ hres } : M.Sections)
        left_inv := fun s => by
          apply sections_restrict_inj k pts hMs
          intro x hxS
          change (if h : x ∈ pts then s.app x () else (0 : M x)) = s.app x ()
          simp [hxS]
        right_inv := fun f => by
          funext ⟨x, hxS⟩
          change (if h : x ∈ pts then f ⟨x, h⟩ else (0 : M x)) = f ⟨x, hxS⟩
          simp [hxS] }
    rw [eM.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort pts (fun x => Module.finrank k (M x))
  rw [hpi_finrank (Q.twist L) hQt_FP hQt_supp, hpi_finrank Q hQ hsupp]

end DML.BoundedFamilyMain.CurveVanish
