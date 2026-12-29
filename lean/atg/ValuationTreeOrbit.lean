import ValuationTreeCoords
import InverseDepth
import PowerSupport

/-!
# Orbit Closure and Convergence on the Valuation Tree (§8.2)

This module proves the height-1 factorization, orbit-closure, and orbit-convergence theorems for
the valuation-tree action `g_•` at a closed fixed point `z` of a finite dominant polarized
endomorphism `g : space K ⟶ space K`:

- `exists_height_one_prime_of_irreducible`, `exists_height_one_factor`: every irreducible (resp.
  nonzero nonunit) element in `(space K).Os z` is associated to (resp. divisible by)
  `primeEquation y z` for a height-1 point `y ⤳ z`.
- `localIdeal_eq_map_pow`, `map_maximalIdeal_le_sq_of_localIdeal`: explicit generators for
  `localIdeal g z k` and stalk-level superattraction `m_z.map φ ≤ m_z^2`.
- `orbitRoot_eq_iterate_push`, `exists_orbit_upper_bound`, `orbit_closure_subset_proper`: under
  `∀ y, Order.height y = 1 → g y ≠ y`, every nonzero stalk element has uniformly bounded orbit
  `(step^[k] v₀)(h) ≤ B`, so every weak cluster point of `{g_•^k(ordRoot)}` lies in `V₁`.
- `orbit_converges_to_fixed`: if `{g_•^k(ordRoot)}` converges weakly to `v_* ∈ V̄₁`, then
  `v_* ∈ V₁` is a fixed point of `g_•` with `c(g, v_*) = d`.
-/

noncomputable section

namespace DML.ValuationTree

open AlgebraicGeometry CategoryTheory Set IsLocalRing Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.ProjectivePlane DML.Ramification DML.Eigen
open scoped ENat

attribute [local instance] integral

section ProperOrbitClosure

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

/-- Every irreducible element `p` in `(space K).Os z` is associated to `primeEquation y z` for some
height-1 point `y : space K` with `y ⤳ z` and `¬ IsUnit (primeEquation y z)`. -/
theorem exists_height_one_prime_of_irreducible {u : Axes K} {z : space K} (hu : u.Centered z)
    (hcl : IsClosed {z}) {p : (space K).Os z} (hp_irr : Irreducible p) :
    ∃ y : space K, Order.height y = 1 ∧ y ⤳ z ∧ primeEquation y z ∣ p ∧ ¬ IsUnit (primeEquation y z) := by
  classical
  have _ := (base K).isRegularLocalRing z
  have _ := (base K).isDomain_os z
  let _ : UniqueFactorizationMonoid ((space K).Os z) :=
    IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os z)
  let P : Ideal ((space K).Os z) := Ideal.span ({p} : Set ((space K).Os z))
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_irr.ne_zero).mpr hp_irr.prime
  have hkrull : ringKrullDim ((space K).Os z) = 2 := by
    obtain ⟨_, _, _, _, _, he⟩ := exists_stalk_coords hu hcl
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := (space K).Os z)
    rw [← IsLocalRing.embeddingDim_eq_spanFinrank, he] at h1
    exact_mod_cast h1.symm
  have hm_ht : (maximalIdeal ((space K).Os z)).height = 2 := by
    have h1 : ((maximalIdeal ((space K).Os z)).height : WithBot ℕ∞) = ringKrullDim ((space K).Os z) :=
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := (space K).Os z)
    rw [hkrull] at h1
    exact WithBot.coe_injective h1
  have hP_height : P.height = 1 := by
    have hbot_lt : (⊥ : Ideal ((space K).Os z)) < P := by
      refine lt_of_le_of_ne bot_le fun hbot => hp_irr.ne_zero ?_
      have hmem : p ∈ (⊥ : Ideal ((space K).Os z)) := hbot.symm ▸ Ideal.subset_span (Set.mem_singleton p)
      exact (Submodule.mem_bot _).mp hmem
    have hP_lt_m : P < maximalIdeal ((space K).Os z) := by
      refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP_prime.ne_top) ?_
      intro heq
      have hspan : maximalIdeal ((space K).Os z) = Ideal.span ({p} : Set ((space K).Os z)) := heq.symm
      have hfin := IsRegularLocalRing.spanFinrank_maximalIdeal (R := (space K).Os z)
      rw [hkrull] at hfin
      have hle1 : Submodule.spanFinrank (maximalIdeal ((space K).Os z)) ≤ 1 := by
        have h1 : Submodule.spanFinrank (maximalIdeal ((space K).Os z)) = 1 :=
          (Submodule.spanFinrank_eq_one_iff _).mpr
            ⟨⟨p, hspan⟩, fun hbot => hp_irr.ne_zero ((Submodule.mem_bot _).mp
              (hbot ▸ IsLocalRing.le_maximalIdeal hP_prime.ne_top (Ideal.subset_span (Set.mem_singleton p))))⟩
        omega
      have hfin_nat : Submodule.spanFinrank (maximalIdeal ((space K).Os z)) = 2 := by
        exact_mod_cast hfin
      omega
    have h1 : (⊥ : Ideal ((space K).Os z)).height + 1 ≤ P.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
    have h2 : P.height + 1 ≤ (maximalIdeal ((space K).Os z)).height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hP_lt_m
    rw [hm_ht] at h2
    cases hP_ht : P.height with
    | top => rw [hP_ht] at h2; exact absurd h2 (by simp)
    | coe nP =>
      rw [hP_ht] at h1 h2
      cases hb_ht : (⊥ : Ideal ((space K).Os z)).height with
      | top => rw [hb_ht, top_add] at h1; exact absurd h1 (by simp)
      | coe nb =>
        rw [hb_ht] at h1
        have h1' : nb + 1 ≤ nP := by
          have hc : ((nb + 1 : ℕ) : ℕ∞) ≤ (nP : ℕ∞) := by
            exact_mod_cast (by simpa [Nat.cast_add, Nat.cast_one] using h1 :
              ((nb : ℕ∞) + (1 : ℕ∞)) ≤ (nP : ℕ∞))
          exact_mod_cast hc
        have h2' : nP + 1 ≤ 2 := by
          have hc : ((nP + 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by
            exact_mod_cast (by simpa [Nat.cast_add, Nat.cast_one] using h2 :
              ((nP : ℕ∞) + (1 : ℕ∞)) ≤ ((2 : ℕ) : ℕ∞))
          exact_mod_cast hc
        exact congrArg (fun k : ℕ => (k : ℕ∞)) (show nP = 1 by omega)
  let U := PSpace.relChart (Sp K) u.i
  have hpU : z ∈ U := (PSpace.isUnit_relX (Sp K) u.i z).mp hu.1
  have hU_aff : IsAffineOpen U := PSpace.isAffineOpen_relChart (Sp K) u.i
  let germ : Γ(space K, U) →+* (space K).Os z := (space K).germOs U z hpU
  let _ := germ.toAlgebra
  have hloc : IsLocalization.AtPrime ((space K).Os z) (hU_aff.primeIdealOf ⟨z, hpU⟩).asIdeal :=
    hU_aff.isLocalization_stalk ⟨z, hpU⟩
  let PA : Ideal Γ(space K, U) := P.comap germ
  have hPA_prime : PA.IsPrime := hP_prime.comap germ
  have hPA_height : PA.height = 1 := by
    have hu_eq : Ideal.under Γ(space K, U) P = PA := rfl
    have h := IsLocalization.height_under (hU_aff.primeIdealOf ⟨z, hpU⟩).asIdeal.primeCompl P
    rw [← hu_eq, h, hP_height]
  let ySpec : Spec Γ(space K, U) := ⟨PA, hPA_prime⟩
  let zSpec : Spec Γ(space K, U) := hU_aff.primeIdealOf ⟨z, hpU⟩
  let yU : U := (IsAffineOpen.isoSpec hU_aff).inv ySpec
  let y : space K := yU.1
  have hySpec_eq : hU_aff.primeIdealOf yU = ySpec :=
    congrArg (fun φ : Spec Γ(space K, U) ⟶ Spec Γ(space K, U) => φ ySpec)
      (IsAffineOpen.isoSpec hU_aff).inv_hom_id
  have hPA_le_mU : PA ≤ zSpec.asIdeal := by
    intro s hs
    by_contra hnot
    have hunit : IsUnit (algebraMap Γ(space K, U) ((space K).Os z) s) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff ((space K).Os z) zSpec.asIdeal s).mpr hnot
    have hmem_m : algebraMap Γ(space K, U) ((space K).Os z) s ∈ maximalIdeal ((space K).Os z) :=
      IsLocalRing.le_maximalIdeal hP_prime.ne_top hs
    exact (mem_nonunits_iff.mp hmem_m) hunit
  have hy_from : hU_aff.fromSpec ySpec = y := by
    have h1' : hU_aff.fromSpec (hU_aff.primeIdealOf yU) = y := hU_aff.fromSpec_primeIdealOf yU
    rwa [hySpec_eq] at h1'
  have hy_ht : Order.height y = 1 := by
    have h1 : Order.height y = Order.height ySpec := by
      rw [← hy_from]
      exact AlgebraicGeometry.Scheme.Hom.height_eq_of_isOpenImmersion (base K) hU_aff.fromSpec ySpec
    have h2 : (Order.height ySpec : WithBot ℕ∞) = ringKrullDim (Γ(space K, U) ⧸ PA) :=
      AlgebraicGeometry.Sp.height_eq_ringKrullDim ySpec
    have h3 : ((Order.height y + Order.coheight y : ℕ∞) : WithBot ℕ∞) =
        topologicalKrullDim (space K) :=
      Scheme.Hom.height_add_coheight (base K) y
    rw [surface K] at h3
    have h4 : (Order.coheight y : WithBot ℕ∞) = ringKrullDim ((space K).Os y) :=
      (ringKrullDim_stalk_eq_coheight y).symm
    let _ := ((space K).germOs U yU.1 yU.2).toAlgebra
    have hloc_y : IsLocalization.AtPrime ((space K).Os y) PA := by
      have h1' := hU_aff.isLocalization_stalk yU
      rwa [hySpec_eq] at h1'
    have h5 : ringKrullDim ((space K).Os y) = PA.height :=
      IsLocalization.AtPrime.ringKrullDim_eq_height PA ((space K).Os y)
    rw [hPA_height] at h5
    have hco1 : Order.coheight y = 1 := by
      apply WithBot.coe_injective
      rw [h4, h5]
    rw [hco1] at h3
    have hsum : Order.height y + 1 = 2 := by
      apply WithBot.coe_injective
      exact h3
    cases hh : Order.height y with
    | top => rw [hh, top_add] at hsum; exact absurd hsum (by simp)
    | coe m =>
      rw [hh] at hsum
      have hm2 : m + 1 = 2 := by exact_mod_cast hsum
      exact congrArg (fun k : ℕ => (k : ℕ∞)) (show m = 1 by omega)
  have hy_spec : y ⤳ z := by
    have h1 : ySpec ⤳ zSpec := (PrimeSpectrum.le_iff_specializes ySpec zSpec).mp hPA_le_mU
    have h3 := h1.map hU_aff.fromSpec.continuous
    have hz_from : hU_aff.fromSpec zSpec = z := hU_aff.fromSpec_primeIdealOf ⟨z, hpU⟩
    rwa [hy_from, hz_from] at h3
  have _ := (base K).isRegularLocalRing y
  have _ : IsProjective (incl y) := IsProjective.of_isClosedImmersion (incl y)
  have _ : IsProjective (incl y ≫ base K) := IsProjective.comp (incl y) (base K)
  have hcut := cuts_cartier (prime_cartier (rank_two (base K) (surface K)) y hy_ht)
  have hz_cl : z ∈ closure ({y} : Set (space K)) := specializes_iff_mem_closure.mp hy_spec
  obtain ⟨zy, hzy_eq⟩ := (locus_range y).ge hz_cl
  have hpU_zy : (incl y) zy ∈ U := hzy_eq.symm ▸ hpU
  have hQ_eq_z : (incl y).ker.stalk z =
      Ideal.span ({primeEquation y z} : Set ((space K).Os z)) := by
    have haux : ∀ (w : space K) (hw : (incl y) zy = w),
        (incl y).ker.stalk w = Ideal.span ({primeEquation y w} : Set ((space K).Os w)) := by
      rintro _ rfl
      exact hcut.stalk ((incl y) zy)
    exact haux z hzy_eq
  have hmem_ker_z : primeEquation y z ∈ (incl y).ker.stalk z := by
    rw [hQ_eq_z]
    exact Ideal.subset_span rfl
  let fz : (space K).Os z →+* (locus y).Os zy := (incl y).mapOs' zy z hzy_eq
  have hker_fz : (incl y).ker.stalk z = RingHom.ker fz := by
    have haux : ∀ (w : space K) (hw : (incl y) zy = w),
        (incl y).ker.stalk w = RingHom.ker ((incl y).mapOs' zy w hw) := by
      rintro _ rfl
      rw [Scheme.Hom.mapOs'_rfl]
      exact (incl y).stalk_ker zy
    exact haux z hzy_eq
  have hQ_prime : (Ideal.span ({primeEquation y z} : Set ((space K).Os z))).IsPrime := by
    rw [← hQ_eq_z, hker_fz]
    exact RingHom.ker_isPrime fz
  have hpy_nu : ¬ IsUnit (primeEquation y z) := by
    intro hu
    have htop : Ideal.span ({primeEquation y z} : Set ((space K).Os z)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span rfl) hu
    rw [htop] at hQ_prime
    exact hQ_prime.ne_top rfl
  let _ := ((space K).germOs U yU.1 yU.2).toAlgebra
  have hloc_y : IsLocalization.AtPrime ((space K).Os y) PA := by
    have h1 := hU_aff.isLocalization_stalk yU
    rwa [hySpec_eq] at h1
  have hker_le_P : (incl y).ker.stalk z ≤ P := by
    intro a ha
    have ha' : fz a = 0 := by
      rw [hker_fz] at ha
      exact ha
    obtain ⟨⟨b, ⟨s, hs⟩⟩, hbs⟩ := IsLocalization.surj (hU_aff.primeIdealOf ⟨z, hpU⟩).asIdeal.primeCompl a
    have hgerm_b : fz (algebraMap Γ(space K, U) ((space K).Os z) b) = 0 := by
      rw [← hbs, map_mul, ha', zero_mul]
    have hb_PA : b ∈ PA := by
      obtain ⟨yy, hyy_eq⟩ := (locus_range y).ge (subset_closure (Set.mem_singleton y))
      have hyU_yy : (incl y) yy ∈ U := hyy_eq.symm ▸ yU.2
      let fyy : (space K).Os y →+* (locus y).Os yy := (incl y).mapOs' yy y hyy_eq
      let V : (locus y).Opens := (incl y) ⁻¹ᵁ U
      have hzyV : zy ∈ V := hpU_zy
      have hyyV : yy ∈ V := hyU_yy
      let c : Γ(locus y, V) := (incl y).app U b
      have hzy_comp : fz ((space K).germOs U z hpU b) = (locus y).germOs V zy hzyV c := by
        have haux_zy : ∀ (w : space K) (hw : (incl y) zy = w) (hwU : w ∈ U),
            (incl y).mapOs' zy w hw ((space K).germOs U w hwU b) = (locus y).germOs V zy hzyV c := by
          rintro _ rfl _
          rw [Scheme.Hom.mapOs'_rfl]
          exact congrArg (fun φ : Γ(space K, U) ⟶ (locus y).presheaf.stalk zy => φ b)
            (Scheme.Hom.germ_stalkMap (incl y) U zy hzyV)
        exact haux_zy z hzy_eq hpU
      have hyy_comp : fyy ((space K).germOs U y yU.2 b) = (locus y).germOs V yy hyyV c := by
        have haux_yy : ∀ (w : space K) (hw : (incl y) yy = w) (hwU : w ∈ U),
            (incl y).mapOs' yy w hw ((space K).germOs U w hwU b) = (locus y).germOs V yy hyyV c := by
          rintro _ rfl _
          rw [Scheme.Hom.mapOs'_rfl]
          exact congrArg (fun φ : Γ(space K, U) ⟶ (locus y).presheaf.stalk yy => φ b)
            (Scheme.Hom.germ_stalkMap (incl y) U yy hyyV)
        exact haux_yy y hyy_eq yU.2
      have h0_zy : (locus y).germOs V zy hzyV c = 0 := hzy_comp.symm.trans hgerm_b
      have : Nonempty (locus y) := ⟨zy⟩
      have : Nonempty V := ⟨⟨zy, hzyV⟩⟩
      have hfn_eq : (locus y).toFn zy ((locus y).germOs V zy hzyV c) =
          (locus y).toFn yy ((locus y).germOs V yy hyyV c) :=
        ((locus y).algebraMap_germ_eq_germToFunctionField hzyV c).trans
          ((locus y).algebraMap_germ_eq_germToFunctionField hyyV c).symm
      rw [h0_zy, map_zero] at hfn_eq
      have h0_yy : (locus y).germOs V yy hyyV c = 0 :=
        (locus y).toFn_injective yy (by rw [← hfn_eq, map_zero])
      have hmap_yy0 : fyy (algebraMap Γ(space K, U) ((space K).Os y) b) = 0 := by
        change fyy ((space K).germOs U y yU.2 b) = 0
        rw [hyy_comp]
        exact h0_yy
      have hmem_m : algebraMap Γ(space K, U) ((space K).Os y) b ∈ maximalIdeal ((space K).Os y) := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        have h1_unit : IsUnit (0 : (locus y).Os yy) := hmap_yy0 ▸ hu.map fyy
        exact h1_unit.ne_zero rfl
      by_contra hb_not
      exact (mem_nonunits_iff.mp hmem_m)
        ((IsLocalization.AtPrime.isUnit_to_map_iff ((space K).Os y) PA b).mpr hb_not)
    have hmem_mul : a * algebraMap Γ(space K, U) ((space K).Os z) s ∈ P := hbs ▸ hb_PA
    have hs_not_P : algebraMap Γ(space K, U) ((space K).Os z) s ∉ P := fun hmem =>
      hs (hPA_le_mU hmem)
    exact (hP_prime.mem_or_mem hmem_mul).resolve_right hs_not_P
  have hmem_P : primeEquation y z ∈ P := hker_le_P hmem_ker_z
  rw [Ideal.mem_span_singleton] at hmem_P
  obtain ⟨q, hq_eq⟩ := hmem_P
  have hpy_mem_Q : p * q ∈ Ideal.span ({primeEquation y z} : Set ((space K).Os z)) := by
    rw [hq_eq]; exact Ideal.subset_span rfl
  rcases hQ_prime.mem_or_mem hpy_mem_Q with hp_Q | hq_Q
  · have hP_le_Q : P ≤ (incl y).ker.stalk z := by
      rw [hQ_eq_z, Ideal.span_le]
      exact Set.singleton_subset_iff.mpr hp_Q
    have hp_Q' : p ∈ Ideal.span ({primeEquation y z} : Set ((space K).Os z)) := by
      rw [← hQ_eq_z]
      exact hP_le_Q (Ideal.subset_span (Set.mem_singleton p))
    rw [Ideal.mem_span_singleton] at hp_Q'
    exact ⟨y, hy_ht, hy_spec, hp_Q', hpy_nu⟩
  · rw [Ideal.mem_span_singleton] at hq_Q
    obtain ⟨r, hr_eq⟩ := hq_Q
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq_eq
      exact prime_equation_ne (rank_two (base K) (surface K)) hy_ht z hq_eq
    have hmul0 : q * (1 - p * r) = 0 := by
      calc q * (1 - p * r) = q - (p * q) * r := by ring
        _ = q - primeEquation y z * r := by rw [← hq_eq]
        _ = q - q := by rw [hr_eq]
        _ = 0 := sub_self q
    have h1 : p * r = 1 := by
      have h0 := (mul_eq_zero.mp hmul0).resolve_left hq_ne
      exact (sub_eq_zero.mp h0).symm
    exact absurd (IsUnit.of_mul_eq_one r h1) hp_irr.not_isUnit

/-- Every nonzero nonunit `h` in `(space K).Os z` is divisible by `primeEquation y z` for some
height-1 point `y : space K` with `y ⤳ z`. -/
theorem exists_height_one_factor {u : Axes K} {z : space K} (hu : u.Centered z)
    (hcl : IsClosed {z})
    {h : (space K).Os z} (hh0 : h ≠ 0) (hnu : ¬ IsUnit h) :
    ∃ y : space K, Order.height y = 1 ∧ y ⤳ z ∧ primeEquation y z ∣ h := by
  have _ := (base K).isRegularLocalRing z
  have _ := (base K).isDomain_os z
  let _ : UniqueFactorizationMonoid ((space K).Os z) :=
    IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os z)
  obtain ⟨p, hp_irr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hh0
  obtain ⟨y, hy_ht, hy_spec, hy_dvd, _⟩ := exists_height_one_prime_of_irreducible hu hcl hp_irr
  exact ⟨y, hy_ht, hy_spec, hy_dvd.trans hpdvd⟩

private theorem mapOs_comp_maximalIdeal {X : Scheme.{0}} (f g : X ⟶ X) (z : X)
    (hf : f z = z) :
    (maximalIdeal (X.Os ((f ≫ g) z))).map ((f ≫ g).mapOs z) =
    ((maximalIdeal (X.Os (g z))).map (g.mapOs z)).map (fixedStalk f hf) := by
  have h1 : ∀ (w : X) (hw : w = z),
      (maximalIdeal (X.Os (g w))).map ((f.mapOs' z w (hw.symm ▸ hf)).comp (g.mapOs w)) =
      ((maximalIdeal (X.Os (g z))).map (g.mapOs z)).map (fixedStalk f hf) := by
    intro w hw
    subst hw
    rw [Ideal.map_map]
    rfl
  have h2 := h1 (f z) hf
  rw [Scheme.Hom.mapOs'_rfl, ← Ideal.map_map] at h2
  rw [Scheme.Hom.comp_mapOs]
  change Ideal.map ((Scheme.Hom.mapOs f z).comp (Scheme.Hom.mapOs g (f z)))
    (maximalIdeal (X.Os (g (f z)))) = _
  exact (Ideal.map_map _ _).symm.trans h2

private theorem localIdeal_succ_eq {X : Scheme.{0}} (f : X ⟶ X) (z : X) (hf : f z = z)
    (k : ℕ) (_hk : morphismIterate f k z = z) :
    localIdeal f z (k + 1) = (localIdeal f z k).map (fixedStalk f hf) := by
  have hiter : morphismIterate f (k + 1) = f ≫ morphismIterate f k := by
    rw [add_comm, ← iterate_add_hom f 1 k]; rfl
  unfold localIdeal
  have haux : ∀ (h : X ⟶ X) (hh : h = f ≫ morphismIterate f k) (u : X) (hu : h z = u),
      (maximalIdeal (X.Os u)).map (h.mapOs' z u hu) =
      ((maximalIdeal (X.Os (morphismIterate f k z))).map ((morphismIterate f k).mapOs z)).map
        (fixedStalk f hf) := by
    rintro _ rfl u hu
    subst hu
    rw [Scheme.Hom.mapOs'_rfl]
    exact mapOs_comp_maximalIdeal f (morphismIterate f k) z hf
  exact haux (morphismIterate f (k + 1)) hiter (morphismIterate f (k + 1) z) rfl

omit [IsAlgClosed K] [CharZero K] in
/-- For a fixed point `g z = z`, `localIdeal g z k = Ideal.span {φ^k x₀, φ^k x₁}`. -/
theorem localIdeal_eq_map_pow {g : space K ⟶ space K} {z : space K} (hfix : g z = z)
    {x₀ x₁ : (space K).Os z}
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (k : ℕ) :
    localIdeal g z k = Ideal.span ({(fixedStalk g hfix ^ k) x₀, (fixedStalk g hfix ^ k) x₁} :
      Set ((space K).Os z)) := by
  have hfix_k : ∀ m : ℕ, morphismIterate g m z = z := fun m =>
    (iterate_apply g m z).trans (by
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix])
  induction k with
  | zero =>
    unfold localIdeal
    have hmap0 : ∀ a : (space K).Os z, (morphismIterate g 0).mapOs z a = a := fun a =>
      congrArg (fun φ : (space K).Os z →+* (space K).Os z => φ a) (Scheme.Hom.id_mapOs z)
    have haux : ∀ (u : space K) (hu : morphismIterate g 0 z = u),
        (maximalIdeal ((space K).Os u)).map ((morphismIterate g 0).mapOs' z u hu) =
        Ideal.span ({(fixedStalk g hfix ^ 0) x₀, (fixedStalk g hfix ^ 0) x₁} : Set ((space K).Os z)) := by
      intro u hu
      subst hu
      rw [Scheme.Hom.mapOs'_rfl, pow_zero]
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change (morphismIterate g 0).mapOs z a ∈ Ideal.span ({x₀, x₁} : Set ((space K).Os z))
        rw [hmap0 a]
        exact hm ▸ ha
      · rw [Ideal.span_le]
        rintro a (ha | ha)
        · rw [ha]
          have hx := Ideal.mem_map_of_mem ((morphismIterate g 0).mapOs z)
            (hm ▸ Ideal.subset_span (Set.mem_insert x₀ {x₁}))
          have h1 : (morphismIterate g 0).mapOs z x₀ = x₀ := hmap0 x₀
          exact h1 ▸ hx
        · rw [ha]
          have hx := Ideal.mem_map_of_mem ((morphismIterate g 0).mapOs z)
            (hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x₀ (Set.mem_singleton x₁)))
          have h1 : (morphismIterate g 0).mapOs z x₁ = x₁ := hmap0 x₁
          exact h1 ▸ hx
    exact haux (morphismIterate g 0 z) rfl
  | succ k ih =>
    rw [localIdeal_succ_eq g z hfix k (hfix_k k), ih, Ideal.map_span, Set.image_pair, pow_succ']
    rfl

omit [IsAlgClosed K] [CharZero K] in
/-- `localIdeal g z 1 ≤ m_z ^ 2` implies `(m_z).map (fixedStalk g hfix) ≤ m_z ^ 2` for any
choice of local coordinates `x₀, x₁` generating `m_z`. -/
theorem map_maximalIdeal_le_sq_of_localIdeal {g : space K ⟶ space K} {z : space K}
    (hfix : g z = z) {x₀ x₁ : (space K).Os z}
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (h1 : localIdeal g z 1 ≤ maximalIdeal ((space K).Os z) ^ 2) :
    (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) ≤ maximalIdeal ((space K).Os z) ^ 2 := by
  have hmap : (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) =
      Ideal.span ({fixedStalk g hfix x₀, fixedStalk g hfix x₁} : Set ((space K).Os z)) := by
    rw [hm, Ideal.map_span, Set.image_pair]
  rw [localIdeal_eq_map_pow hfix hm 1, pow_one] at h1
  rwa [hmap]

omit [IsAlgClosed K] [CharZero K] in
private theorem morphismIterate_rawMap_eq_pow {g : space K ⟶ space K} {z : space K}
    (hfix : g z = z) (r : (space K).Raw) (k : ℕ) :
    (morphismIterate g k).rawMap r z = (fixedStalk g hfix ^ k) (r z) := by
  induction k generalizing r with
  | zero =>
    simp [morphismIterate, Scheme.Hom.id_rawMap]
  | succ k ih =>
    have hiter : morphismIterate g (k + 1) = morphismIterate g k ≫ g := by
      rw [← iterate_add_hom g k 1]; rfl
    rw [hiter, Scheme.Hom.comp_rawMap, RingHom.comp_apply, pow_succ, ih (g.rawMap r)]
    change (fixedStalk g hfix ^ k) (g.mapOs' z (g z) rfl (r (g z))) =
      (fixedStalk g hfix ^ k) (fixedStalk g hfix (r z))
    have haux : ∀ (w : space K) (hw : g z = w),
        g.mapOs' z w hw (r w) = g.mapOs z (r (g z)) := by
      intro w hw
      cases hw
      rw [Scheme.Hom.mapOs'_rfl]
    exact congrArg (fixedStalk g hfix ^ k) (haux z hfix).symm

private theorem ordRoot_val_eq_nat {u : Axes K} {z : space K} (hu : u.Centered z) (hcl : IsClosed {z})
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    {c : (space K).Os z} (hc0 : c ≠ 0) :
    ∃ n : ℕ, (mkRootVal hu hcl hx₀ hx₁ hm).1 c = ((n : ℕ) : WithTop ℝ) := by
  let v₀ := mkRootVal hu hcl hx₀ hx₁ hm
  have hnt : v₀.1 c ≠ ⊤ := fun htop => hc0 ((Submodule.mem_bot _).mp
    (v₀.2 ▸ (RealVal.mem_topIdeal_iff _ _).mpr htop))
  have hnn : 0 ≤ (v₀.1 c).untop hnt := WithTop.coe_le_coe.mp (by
    rw [WithTop.coe_untop]; exact v₀.1.toRealVal.nn c)
  let n := Nat.floor ((v₀.1 c).untop hnt)
  have hmem : c ∈ maximalIdeal ((space K).Os z) ^ n :=
    (mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm c n).mpr (by
      rw [← WithTop.coe_untop _ hnt]
      exact_mod_cast Nat.floor_le hnn)
  have hnot : c ∉ maximalIdeal ((space K).Os z) ^ (n + 1) := fun hm1 =>
    not_lt_of_ge ((mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm c (n + 1)).mp hm1) (by
      rw [← WithTop.coe_untop _ hnt]
      exact_mod_cast Nat.lt_floor_add_one _)
  exact ⟨n, ordRoot_eq_m_adic_order hu hcl hx₀ hx₁ hm hmem hnot⟩

/-- Explicit formula for the `k`-th iterate of `pushProper` on the root valuation `mkRootVal`:
`(step^[k] v₀)(a) = (attract g z k)⁻¹ * v₀((fixedStalk g hfix ^ k) a)`, and for `k > 0`,
`c(g, step^[k] v₀) = attract g z (k + 1) / attract g z k`. -/
theorem orbitRoot_eq_iterate_push
    {u : Axes K} {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    (h2 : (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) ≤ maximalIdeal ((space K).Os z) ^ 2)
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (hφx : fixedStalk g hfix x₀ ≠ 0) (hφy : fixedStalk g hfix x₁ ≠ 0)
    (k : ℕ) (a : (space K).Os z) :
    ((pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy)^[k]
        (mkRootVal hu hcl hx₀ hx₁ hm)).1 a =
      WithTop.map (((attract g z k : ℝ)⁻¹) * ·)
        ((mkRootVal hu hcl hx₀ hx₁ hm).1 ((fixedStalk g hfix ^ k) a)) ∧
    (0 < k →
      attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy
        ((pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy)^[k]
          (mkRootVal hu hcl hx₀ hx₁ hm)) =
        (attract g z (k + 1) : ℝ) / (attract g z k : ℝ)) := by
  have hflat : Flat g := g.flat_of_smooth_lqf (base K) (base K)
    (fun z => by rw [(rank_two (base K) (surface K)).rdim, (rank_two (base K) (surface K)).rdim])
  have hrank : coverDegree g ≤ d ^ 2 :=
    polarized_rank (base K) (surface K) g hg (ample K) hd hp
  let v₀ := mkRootVal hu hcl hx₀ hx₁ hm
  let step := pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy
  have hatt_pos : ∀ m : ℕ, 0 < (attract g z m : ℝ) := fun m =>
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_attract (base K) (surface K) g hcl hfix hrank m))
  have ha0 : attract g z 0 = 1 := by
    apply le_antisymm
    · have hmul := attract_mul_le (base K) (surface K) g hcl hfix hrank 0 1
      have hpos1 := one_le_attract (base K) (surface K) g hcl hfix hrank 1
      nlinarith
    · exact one_le_attract (base K) (surface K) g hcl hfix hrank 0
  have hval_int : ∀ c : (space K).Os z, c ≠ 0 → ∃ n : ℕ, v₀.1 c = ((n : ℕ) : WithTop ℝ) := by
    intro c hc0
    have hnt : v₀.1 c ≠ ⊤ := fun htop => hc0 ((Submodule.mem_bot _).mp
      (v₀.2 ▸ (RealVal.mem_topIdeal_iff _ _).mpr htop))
    have hnn : 0 ≤ (v₀.1 c).untop hnt := WithTop.coe_le_coe.mp (by
      rw [WithTop.coe_untop]; exact v₀.1.toRealVal.nn c)
    let n := Nat.floor ((v₀.1 c).untop hnt)
    have hmem : c ∈ maximalIdeal ((space K).Os z) ^ n :=
      (mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm c n).mpr (by
        rw [← WithTop.coe_untop _ hnt]
        exact_mod_cast Nat.floor_le hnn)
    have hnot : c ∉ maximalIdeal ((space K).Os z) ^ (n + 1) := fun hm1 =>
      not_lt_of_ge ((mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm c (n + 1)).mp hm1) (by
        rw [← WithTop.coe_untop _ hnt]
        exact_mod_cast Nat.lt_floor_add_one _)
    exact ⟨n, ordRoot_eq_m_adic_order hu hcl hx₀ hx₁ hm hmem hnot⟩
  have hmin_scaled : ∀ (n : ℕ) (s : ℝ), 0 < s →
      min (WithTop.map (s * ·) (v₀.1 ((fixedStalk g hfix ^ (n + 1)) x₀)))
          (WithTop.map (s * ·) (v₀.1 ((fixedStalk g hfix ^ (n + 1)) x₁))) =
        ((s * (attract g z (n + 1) : ℝ) : ℝ) : WithTop ℝ) := by
    intro n s hs_pos
    have hφ_pow : ∀ (c : (space K).Os z), fixedStalk g hfix c ≠ 0 → ∀ m : ℕ,
        (fixedStalk g hfix ^ m) c ≠ 0 := by
      intro c hc m
      induction m with
      | zero =>
        intro h0
        rw [pow_zero] at h0
        change c = 0 at h0
        exact hc (by rw [h0, map_zero])
      | succ m ih =>
        intro h0
        rw [pow_succ'] at h0
        have hmul : ∀ (f₁ f₂ : (space K).Os z →+* (space K).Os z) (x : (space K).Os z),
            (f₁ * f₂) x = f₁ (f₂ x) := fun _ _ _ => rfl
        rw [hmul] at h0
        exact ih (fixedStalk_injective hfix (h0.trans (map_zero _).symm))
    have hφn0 : (fixedStalk g hfix ^ (n + 1)) x₀ ≠ 0 := hφ_pow x₀ hφx (n + 1)
    have hφn1 : (fixedStalk g hfix ^ (n + 1)) x₁ ≠ 0 := hφ_pow x₁ hφy (n + 1)
    obtain ⟨k₀, hk₀⟩ := hval_int _ hφn0
    obtain ⟨k₁, hk₁⟩ := hval_int _ hφn1
    rw [hk₀, hk₁]
    change min (WithTop.map (s * ·) ((k₀ : ℝ) : WithTop ℝ))
        (WithTop.map (s * ·) ((k₁ : ℝ) : WithTop ℝ)) =
      ((s * (attract g z (n + 1) : ℝ) : ℝ) : WithTop ℝ)
    rw [WithTop.map_coe, WithTop.map_coe]
    have hge0 : attract g z (n + 1) ≤ k₀ := by
      have hle := localIdeal_le_attract (base K) (surface K) g hcl hfix hrank (n + 1)
      rw [localIdeal_eq_map_pow hfix hm (n + 1)] at hle
      have hmem := (mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm _ (attract g z (n + 1))).mp
        (hle (Ideal.subset_span (Set.mem_insert _ _)))
      rw [hk₀] at hmem
      exact_mod_cast hmem
    have hge1 : attract g z (n + 1) ≤ k₁ := by
      have hle := localIdeal_le_attract (base K) (surface K) g hcl hfix hrank (n + 1)
      rw [localIdeal_eq_map_pow hfix hm (n + 1)] at hle
      have hmem := (mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm _ (attract g z (n + 1))).mp
        (hle (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      rw [hk₁] at hmem
      exact_mod_cast hmem
    have hnot_gt : ¬ (s * (attract g z (n + 1) : ℝ) < min (s * (k₀ : ℝ)) (s * (k₁ : ℝ))) := by
      intro hgt
      have hgt0 : attract g z (n + 1) < k₀ := by
        have hlt : s * (attract g z (n + 1) : ℝ) < s * (k₀ : ℝ) := lt_of_lt_of_le hgt (min_le_left _ _)
        exact_mod_cast (mul_lt_mul_iff_right₀ hs_pos).mp hlt
      have hgt1 : attract g z (n + 1) < k₁ := by
        have hlt : s * (attract g z (n + 1) : ℝ) < s * (k₁ : ℝ) := lt_of_lt_of_le hgt (min_le_right _ _)
        exact_mod_cast (mul_lt_mul_iff_right₀ hs_pos).mp hlt
      have hle_pow : localIdeal g z (n + 1) ≤ maximalIdeal ((space K).Os z) ^ (attract g z (n + 1) + 1) := by
        intro b hb
        rw [localIdeal_eq_map_pow hfix hm (n + 1), Ideal.mem_span_pair] at hb
        obtain ⟨p, q, rfl⟩ := hb
        refine (mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm _ (attract g z (n + 1) + 1)).mpr ?_
        have hb_ge : min (v₀.1 ((fixedStalk g hfix ^ (n + 1)) x₀)) (v₀.1 ((fixedStalk g hfix ^ (n + 1)) x₁)) ≤
            v₀.1 (p * (fixedStalk g hfix ^ (n + 1)) x₀ + q * (fixedStalk g hfix ^ (n + 1)) x₁) := by
          refine (le_min ?_ ?_).trans (v₀.1.map_add _ _)
          · exact (min_le_left _ _).trans (by rw [v₀.1.map_mul]; exact le_add_of_nonneg_left (v₀.1.toRealVal.nn p))
          · exact (min_le_right _ _).trans (by rw [v₀.1.map_mul]; exact le_add_of_nonneg_left (v₀.1.toRealVal.nn q))
        refine hb_ge.trans' (le_min ?_ ?_)
        · rw [hk₀]; exact_mod_cast hgt0
        · rw [hk₁]; exact_mod_cast hgt1
      have hbad := le_attract (base K) (surface K) g hcl hfix hrank hle_pow
      omega
    have hmin_mul : min (s * (k₀ : ℝ)) (s * (k₁ : ℝ)) = s * (attract g z (n + 1) : ℝ) := by
      rcases le_total (k₀ : ℝ) (k₁ : ℝ) with hle | hle
      · have hnot0 : ¬ (attract g z (n + 1) : ℝ) < (k₀ : ℝ) := by
          intro hlt
          have hlt' : s * (attract g z (n + 1) : ℝ) < s * (k₀ : ℝ) :=
            mul_lt_mul_of_pos_left hlt hs_pos
          exact hnot_gt (lt_min hlt' (lt_of_lt_of_le hlt' (mul_le_mul_of_nonneg_left hle hs_pos.le)))
        have heq0 : (k₀ : ℝ) = (attract g z (n + 1) : ℝ) :=
          le_antisymm (not_lt.mp hnot0) (by exact_mod_cast hge0)
        rw [min_eq_left (mul_le_mul_of_nonneg_left hle hs_pos.le), heq0]
      · have hnot1 : ¬ (attract g z (n + 1) : ℝ) < (k₁ : ℝ) := by
          intro hlt
          have hlt' : s * (attract g z (n + 1) : ℝ) < s * (k₁ : ℝ) :=
            mul_lt_mul_of_pos_left hlt hs_pos
          exact hnot_gt (lt_min (lt_of_lt_of_le hlt' (mul_le_mul_of_nonneg_left hle hs_pos.le)) hlt')
        have heq1 : (k₁ : ℝ) = (attract g z (n + 1) : ℝ) :=
          le_antisymm (not_lt.mp hnot1) (by exact_mod_cast hge1)
        rw [min_eq_right (mul_le_mul_of_nonneg_left hle hs_pos.le), heq1]
    rw [← WithTop.coe_min, hmin_mul]
  have hval_and_att : ∀ (m : ℕ),
      (∀ b : (space K).Os z, (step^[m] v₀).1 b =
        WithTop.map (((attract g z m : ℝ)⁻¹) * ·) (v₀.1 ((fixedStalk g hfix ^ m) b))) ∧
      (0 < m → attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy (step^[m] v₀) =
        (attract g z (m + 1) : ℝ) / (attract g z m : ℝ)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun b => ?_, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
      simp only [Function.iterate_zero, id_eq, pow_zero, ha0, Nat.cast_one, inv_one, one_mul]
      cases v₀.1 b <;> simp
    | succ m ih =>
      have hval_m := ih.1
      have hval_succ : ∀ b : (space K).Os z, (step^[m + 1] v₀).1 b =
          WithTop.map (((attract g z (m + 1) : ℝ)⁻¹) * ·) (v₀.1 ((fixedStalk g hfix ^ (m + 1)) b)) := by
        intro b
        rw [Function.iterate_succ_apply']
        change (pushVal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy (step^[m] v₀)) b = _
        rw [pushVal_apply, hval_m (fixedStalk g hfix b)]
        have hpow_comp : (fixedStalk g hfix ^ m) (fixedStalk g hfix b) =
            (fixedStalk g hfix ^ (m + 1)) b := by rw [pow_succ]; rfl
        rw [hpow_comp]
        cases hv : v₀.1 ((fixedStalk g hfix ^ (m + 1)) b) with
        | top =>
          simp only [WithTop.map_top]
        | coe r =>
          rw [WithTop.map_coe, WithTop.map_coe, WithTop.map_coe]
          change (((attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy (step^[m] v₀))⁻¹ *
              ((attract g z m : ℝ)⁻¹ * r) : ℝ) : WithTop ℝ) =
            (((attract g z (m + 1) : ℝ)⁻¹ * r : ℝ) : WithTop ℝ)
          congr 1
          cases m with
          | zero =>
            simp only [Function.iterate_zero, id_eq, ha0, Nat.cast_one] at hval_m ⊢
            have hatt0 : attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy v₀ = (attract g z 1 : ℝ) := by
              have hmin0 : rawMin (fixedStalk g hfix) x₀ x₁ v₀.1 = ((attract g z 1 : ℕ) : WithTop ℝ) := by
                have h1 := hmin_scaled 0 1 zero_lt_one
                have hid : ∀ t : WithTop ℝ, WithTop.map (fun x : ℝ => (1 : ℝ) * x) t = t := by
                  intro t; cases t <;> simp
                have hcast : (((1 : ℝ) * (attract g z 1 : ℝ) : ℝ) : WithTop ℝ) =
                    ((attract g z 1 : ℕ) : WithTop ℝ) := by simp
                rw [zero_add, pow_one, hcast] at h1
                unfold rawMin
                rwa [hid, hid] at h1
              have haux0 : ∀ (x : WithTop ℝ) (hx : x ≠ ⊤),
                  x = ((attract g z 1 : ℕ) : WithTop ℝ) → x.untop hx = (attract g z 1 : ℝ) := by
                rintro _ _ rfl; exact WithTop.untop_coe _
              exact haux0 _ _ hmin0
            rw [hatt0]
            ring
          | succ m' =>
            have hatt_m' := ih.2 (Nat.succ_pos m')
            rw [hatt_m']
            field_simp [(hatt_pos (m' + 1)).ne', (hatt_pos (m' + 2)).ne']
      refine ⟨hval_succ, fun _ => ?_⟩
      have hmin_eq : rawMin (fixedStalk g hfix) x₀ x₁ (step^[m + 1] v₀).1 =
          (((attract g z (m + 2) : ℝ) / (attract g z (m + 1) : ℝ) : ℝ) : WithTop ℝ) := by
        unfold rawMin
        rw [hval_succ (fixedStalk g hfix x₀), hval_succ (fixedStalk g hfix x₁)]
        have hpow0 : (fixedStalk g hfix ^ (m + 1)) (fixedStalk g hfix x₀) = (fixedStalk g hfix ^ (m + 2)) x₀ := by
          rw [pow_succ]; rfl
        have hpow1 : (fixedStalk g hfix ^ (m + 1)) (fixedStalk g hfix x₁) = (fixedStalk g hfix ^ (m + 2)) x₁ := by
          rw [pow_succ]; rfl
        rw [hpow0, hpow1]
        have hscaled := hmin_scaled (m + 1) (attract g z (m + 1) : ℝ)⁻¹ (inv_pos.mpr (hatt_pos (m + 1)))
        have hmul_eq : (attract g z (m + 1) : ℝ)⁻¹ * (attract g z (m + 2) : ℝ) =
            (attract g z (m + 2) : ℝ) / (attract g z (m + 1) : ℝ) := by
          rw [inv_mul_eq_div]
        rwa [hmul_eq] at hscaled
      unfold attractionReal
      have haux : ∀ (x : WithTop ℝ) (hx : x ≠ ⊤),
          x = (((attract g z (m + 2) : ℝ) / (attract g z (m + 1) : ℝ) : ℝ) : WithTop ℝ) →
          x.untop hx = (attract g z (m + 2) : ℝ) / (attract g z (m + 1) : ℝ) := by
        rintro _ _ rfl; exact WithTop.untop_coe _
      exact haux _ _ hmin_eq
  exact ⟨(hval_and_att k).1 a, (hval_and_att k).2⟩

private theorem unit_val_eq_zero {R : Type*} [CommRing R] {x₀ x₁ : R}
    (v : CenteredVal R x₀ x₁) {u : R} (hu : IsUnit u) : v u = 0 := by
  obtain ⟨u, rfl⟩ := hu
  have hmul := v.map_mul (u : R) (↑u⁻¹ : R)
  rw [Units.mul_inv, v.map_one] at hmul
  have hnn1 : (0 : WithTop ℝ) ≤ v (u : R) := v.toRealVal.nn _
  have hnn2 : (0 : WithTop ℝ) ≤ v (↑u⁻¹ : R) := v.toRealVal.nn _
  cases h1 : v (u : R) with
  | top => rw [h1, top_add] at hmul; exact absurd hmul WithTop.zero_ne_top
  | coe r1 =>
    cases h2 : v (↑u⁻¹ : R) with
    | top => rw [h2, add_top] at hmul; exact absurd hmul WithTop.zero_ne_top
    | coe r2 =>
      rw [h1] at hnn1; rw [h2] at hnn2
      have hr1 : 0 ≤ r1 := WithTop.coe_le_coe.mp hnn1
      have hr2 : 0 ≤ r2 := WithTop.coe_le_coe.mp hnn2
      rw [h1, h2, ← WithTop.coe_add] at hmul
      have h0 : r1 + r2 = 0 := WithTop.coe_inj.mp hmul.symm
      have : r1 = 0 := by linarith
      rw [this]; rfl

/-- Under `∀ y, Order.height y = 1 → g y ≠ y`, every nonzero element `h ∈ (space K).Os z` has
uniformly bounded orbit `(step^[k] v₀)(h) ≤ B` for all `k : ℕ`. -/
theorem exists_orbit_upper_bound
    {u : Axes K} {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    (h2 : (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) ≤ maximalIdeal ((space K).Os z) ^ 2)
    (hno_fix : ∀ y : space K, Order.height y = 1 → g y ≠ y)
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (hφx : fixedStalk g hfix x₀ ≠ 0) (hφy : fixedStalk g hfix x₁ ≠ 0)
    {h : (space K).Os z} (hh0 : h ≠ 0) :
    ∃ B : ℕ, ∀ k : ℕ,
      ((pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy)^[k]
        (mkRootVal hu hcl hx₀ hx₁ hm)).1 h ≤ ((B : ℕ) : WithTop ℝ) := by
  have _ := (base K).isRegularLocalRing z
  have _ := (base K).isDomain_os z
  let _ : UniqueFactorizationMonoid ((space K).Os z) :=
    IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os z)
  have hflat : Flat g := g.flat_of_smooth_lqf (base K) (base K)
    (fun z => by rw [(rank_two (base K) (surface K)).rdim, (rank_two (base K) (surface K)).rdim])
  have hrank : coverDegree g ≤ d ^ 2 :=
    polarized_rank (base K) (surface K) g hg (ample K) hd hp
  let v₀ := mkRootVal hu hcl hx₀ hx₁ hm
  let step := pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy
  have hatt_pos : ∀ m : ℕ, 0 < (attract g z m : ℝ) := fun m =>
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_attract (base K) (surface K) g hcl hfix hrank m))
  have hpy_bound : ∀ (y : space K), Order.height y = 1 →
      ∃ N : ℕ, ∀ k : ℕ, (step^[k] v₀).1 (primeEquation y z) ≤ ((N : ℕ) : WithTop ℝ) := by
    intro y hy_ht
    obtain ⟨N, hN⟩ := depth_attraction (base K) (surface K) g hcl hfix hrank hy_ht (hno_fix y hy_ht)
    refine ⟨N, fun k => ?_⟩
    let m := depth g y z k
    have hpy_ne : (fixedStalk g hfix ^ k) (primeEquation y z) ≠ 0 := by
      intro h0
      have hinj : Function.Injective (fixedStalk g hfix ^ k) :=
        (fixedStalk_injective hfix).iterate k
      exact prime_equation_ne (rank_two (base K) (surface K)) hy_ht z (hinj (by rw [h0, map_zero]))
    obtain ⟨n₀, hn₀⟩ := ordRoot_val_eq_nat hu hcl hx₀ hx₁ hm hpy_ne
    have hv0_lt_m : v₀.1 ((fixedStalk g hfix ^ k) (primeEquation y z)) < (m : WithTop ℝ) := by
      by_contra hge
      push Not at hge
      have hmem_pow : (fixedStalk g hfix ^ k) (primeEquation y z) ∈ maximalIdeal ((space K).Os z) ^ m :=
        (mem_pow_maximalIdeal_iff_ordRoot hu hcl hx₀ hx₁ hm _ m).mpr hge
      have hspec : (fixedStalk g hfix ^ k) (primeEquation y z) ∉ maximalIdeal ((space K).Os z) ^ m := by
        have h1 := depth_spec g (rank_two (base K) (surface K)) hy_ht z hcl k
        rw [morphismIterate_rawMap_eq_pow hfix (primeEquation y) k] at h1
        exact h1
      exact hspec hmem_pow
    have hm_le : m ≤ attract g z k * N + 1 := hN k
    rw [hn₀] at hv0_lt_m
    have hn0_lt : n₀ < m := by
      have hlt : ((n₀ : ℕ) : ℝ) < (m : ℝ) := WithTop.coe_lt_coe.mp hv0_lt_m
      exact_mod_cast hlt
    have hn0_le : n₀ ≤ attract g z k * N := by omega
    have hstep_eq : (step^[k] v₀).1 (primeEquation y z) =
        (((attract g z k : ℝ)⁻¹ * (n₀ : ℝ) : ℝ) : WithTop ℝ) := by
      have hn0' : v₀.1 ((fixedStalk g hfix ^ k) (primeEquation y z)) = ((n₀ : ℝ) : WithTop ℝ) := by
        exact_mod_cast hn₀
      change (step^[k] v₀).1 (primeEquation y z) = _
      rw [(orbitRoot_eq_iterate_push hg hd hp hu hcl hfix h2 hx₀ hx₁ hm hφx hφy k (primeEquation y z)).1,
        hn0', WithTop.map_coe]
    have hle_N : (attract g z k : ℝ)⁻¹ * (n₀ : ℝ) ≤ (N : ℝ) := by
      rw [inv_mul_le_iff₀ (hatt_pos k)]
      exact_mod_cast hn0_le
    rw [hstep_eq]
    exact_mod_cast hle_N
  refine WfDvdMonoid.induction_on_irreducible (motive := fun h =>
    h ≠ 0 → ∃ B : ℕ, ∀ k : ℕ, (step^[k] v₀).1 h ≤ ((B : ℕ) : WithTop ℝ)) h ?_ ?_ ?_ hh0
  · intro h0; exact absurd rfl h0
  · intro u hu _
    exact ⟨0, fun k => by
      rw [unit_val_eq_zero (step^[k] v₀).1 hu]
      simp⟩
  · intro a p ha hp_irr ih _
    obtain ⟨Ba, hBa⟩ := ih ha
    obtain ⟨y, hy_ht, _, hy_dvd, hpy_nu⟩ := exists_height_one_prime_of_irreducible hu hcl hp_irr
    obtain ⟨N, hN⟩ := hpy_bound y hy_ht
    obtain ⟨t, ht_eq⟩ := hy_dvd
    have ht_unit : IsUnit t := by
      by_contra htnu
      rcases hp_irr.isUnit_or_isUnit ht_eq with h1 | h2
      · exact hpy_nu h1
      · exact htnu h2
    refine ⟨N + Ba, fun k => ?_⟩
    rw [mul_comm, ht_eq, (step^[k] v₀).1.map_mul, (step^[k] v₀).1.map_mul,
      unit_val_eq_zero (step^[k] v₀).1 ht_unit, add_zero]
    have hsum : ((Ba : ℕ) : WithTop ℝ) + ((N : ℕ) : WithTop ℝ) = ((N + Ba : ℕ) : WithTop ℝ) := by
      exact_mod_cast (add_comm Ba N : Ba + N = N + Ba)
    exact (add_le_add (hBa k) (hN k)).trans_eq hsum

/-- Under `∀ y, Order.height y = 1 → g y ≠ y`, every weak cluster point of the
`g_•`-orbit `{g_•^k(ordRoot) | k : ℕ}` lies in the proper subtree `V₁` (`IsProperVal`). -/
theorem orbit_closure_subset_proper
    {u : Axes K} {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    (h2 : (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) ≤ maximalIdeal ((space K).Os z) ^ 2)
    (hno_fix : ∀ y : space K, Order.height y = 1 → g y ≠ y)
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (hφx : fixedStalk g hfix x₀ ≠ 0) (hφy : fixedStalk g hfix x₁ ≠ 0)
    {w : CenteredVal ((space K).Os z) x₀ x₁}
    (hw : w ∈ closure (Set.range (fun k : ℕ =>
      ((pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy)^[k]
        (mkRootVal hu hcl hx₀ hx₁ hm)).1))) :
    IsProperVal w := by
  let v₀ := mkRootVal hu hcl hx₀ hx₁ hm
  let step := pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy
  rw [IsProperVal, eq_bot_iff]
  intro h hh
  rw [RealVal.mem_topIdeal_iff] at hh
  by_contra hh0
  obtain ⟨B, hB⟩ := exists_orbit_upper_bound hg hd hp hu hcl hfix h2 hno_fix hx₀ hx₁ hm hφx hφy hh0
  have hopen : IsOpen {v : CenteredVal ((space K).Os z) x₀ x₁ | (((B + 1 : ℕ) : ℝ) : WithTop ℝ) < v h} :=
    isOpen_lt continuous_const (CenteredVal.continuous_eval h)
  have hw_gt : (((B + 1 : ℕ) : ℝ) : WithTop ℝ) < w h := by
    change (((B + 1 : ℕ) : ℝ) : WithTop ℝ) < w.toRealVal h
    rw [hh]
    exact WithTop.coe_lt_top _
  obtain ⟨v, hvk_gt, ⟨k, hk⟩⟩ := mem_closure_iff.mp hw _ hopen hw_gt
  have hvk_gt' : (((B + 1 : ℕ) : ℝ) : WithTop ℝ) < (step^[k] v₀).1 h := by
    dsimp at hk
    rw [hk]
    exact hvk_gt
  have hle_B : (step^[k] v₀).1 h ≤ ((B : ℕ) : WithTop ℝ) := hB k
  have hlt : ((B : ℕ) : WithTop ℝ) < (((B + 1 : ℕ) : ℝ) : WithTop ℝ) :=
    WithTop.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self B)
  exact (not_le_of_gt (lt_trans hlt hvk_gt')) hle_B

private theorem cesaro_tendsto {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, a k) / (N : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
  let B : ℝ := ∑ k ∈ Finset.range K, |a k - L|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max K N₀ + 1, fun N hN => ?_⟩
  have hNK : K ≤ N := le_trans (le_max_left K N₀) (Nat.le_of_succ_le hN)
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right K N₀) (le_trans (Nat.le_succ (max K N₀)) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : (∑ k ∈ Finset.range N, a k) / (N : ℝ) - L =
      (∑ k ∈ Finset.range N, (a k - L)) / (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ L hN_pos.ne']
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hN_pos]
  have hsplit : ∑ k ∈ Finset.range N, (a k - L) =
      (∑ k ∈ Finset.range K, (a k - L)) + ∑ k ∈ Finset.Ico K N, (a k - L) :=
    (Finset.sum_range_add_sum_Ico (fun k => a k - L) hNK).symm
  rw [hsplit]
  have htri : |(∑ k ∈ Finset.range K, (a k - L)) + ∑ k ∈ Finset.Ico K N, (a k - L)| ≤
      B + ∑ k ∈ Finset.Ico K N, |a k - L| :=
    (abs_add_le _ _).trans (add_le_add
      (Finset.abs_sum_le_sum_abs (fun k => a k - L) (Finset.range K))
      (Finset.abs_sum_le_sum_abs (fun k => a k - L) (Finset.Ico K N)))
  have htail : ∑ k ∈ Finset.Ico K N, |a k - L| ≤ ((N - K : ℕ) : ℝ) * (ε / 2) := by
    calc ∑ k ∈ Finset.Ico K N, |a k - L|
        ≤ ∑ _k ∈ Finset.Ico K N, (ε / 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hdist := hK k (Finset.mem_Ico.mp hk).1
          rw [Real.dist_eq] at hdist
          exact hdist.le
      _ = ((N - K : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hB_lt : B / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 2 * B / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hNN₀)
    have h2 : 2 * B < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  have htail_div : (((N - K : ℕ) : ℝ) * (ε / 2)) / (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hN_pos]
    have hNK_le : ((N - K : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N K
    nlinarith [half_pos hε]
  have hdiv_le : (B + ((N - K : ℕ) : ℝ) * (ε / 2)) / (N : ℝ) < ε := by
    rw [add_div]
    linarith
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (htri.trans (add_le_add le_rfl htail)) hN_pos.le) hdiv_le

/-- **Weak convergence of the root orbit yields a fixed point with maximal attraction rate `d`**:
if `(step^[k] (mkRootVal ...)).1 → w_*` in `CenteredVal ((space K).Os z) x₀ x₁`, then
`w_*` is proper (`v_* ∈ V₁`), `pushProper φ v_* = v_*`, and `c(g, v_*) = d`. -/
theorem orbit_converges_to_fixed
    {u : Axes K} {g : space K ⟶ space K} [IsFinite g] [IsDominant g]
    (hg : g ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {z : space K} (hu : u.Centered z) (hcl : IsClosed {z}) (hfix : g z = z)
    (hmax : MaximalAttraction g z d)
    (h2 : (maximalIdeal ((space K).Os z)).map (fixedStalk g hfix) ≤ maximalIdeal ((space K).Os z) ^ 2)
    (hno_fix : ∀ y : space K, Order.height y = 1 → g y ≠ y)
    {x₀ x₁ : (space K).Os z}
    (hx₀ : (space K).toFn z x₀ = u.coords 0) (hx₁ : (space K).toFn z x₁ = u.coords 1)
    (hm : maximalIdeal ((space K).Os z) = Ideal.span ({x₀, x₁} : Set ((space K).Os z)))
    (hφx : fixedStalk g hfix x₀ ≠ 0) (hφy : fixedStalk g hfix x₁ ≠ 0)
    {w : CenteredVal ((space K).Os z) x₀ x₁}
    (hlim : Tendsto (fun k : ℕ =>
      ((pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy)^[k]
        (mkRootVal hu hcl hx₀ hx₁ hm)).1) atTop (𝓝 w)) :
    ∃ hw_prop : IsProperVal w,
      pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy ⟨w, hw_prop⟩ =
        ⟨w, hw_prop⟩ ∧
      attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy ⟨w, hw_prop⟩ = (d : ℝ) := by
  have hflat : Flat g := g.flat_of_smooth_lqf (base K) (base K)
    (fun z => by rw [(rank_two (base K) (surface K)).rdim, (rank_two (base K) (surface K)).rdim])
  have hrank : coverDegree g ≤ d ^ 2 :=
    polarized_rank (base K) (surface K) g hg (ample K) hd hp
  have hatt_pos : ∀ m : ℕ, 0 < (attract g z m : ℝ) := fun m =>
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_attract (base K) (surface K) g hcl hfix hrank m))
  let v₀ := mkRootVal hu hcl hx₀ hx₁ hm
  let step := pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy
  have hw_mem : w ∈ closure (Set.range (fun k : ℕ => (step^[k] v₀).1)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ⟨k, rfl⟩)
  have hw_prop : IsProperVal w :=
    orbit_closure_subset_proper hg hd hp hu hcl hfix h2 hno_fix hx₀ hx₁ hm hφx hφy hw_mem
  refine ⟨hw_prop, ?_, ?_⟩
  · let vStar : ProperCenteredVal ((space K).Os z) x₀ x₁ := ⟨w, hw_prop⟩
    have hcont : Continuous step :=
      continuous_pushProper (fixedStalk g hfix) (fixedStalk_injective hfix) x₀ x₁ hm h2 hφx hφy
    have hlim_sub : Tendsto (fun k : ℕ => step^[k] v₀) atTop (𝓝 vStar) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim
    have hshift_sub : Tendsto (fun k : ℕ => step^[k + 1] v₀) atTop (𝓝 (step vStar)) := by
      have h1 := (hcont.tendsto vStar).comp hlim_sub
      simpa only [Function.comp_def, Function.iterate_succ_apply'] using h1
    apply Subtype.ext
    apply CenteredVal.ext
    intro a
    have h1 : Tendsto (fun k : ℕ => (step^[k + 1] v₀).1 a) atTop (𝓝 ((step vStar).1 a)) :=
      (CenteredVal.continuous_eval a).continuousAt.tendsto.comp
        ((continuous_subtype_val.tendsto (step vStar)).comp hshift_sub)
    have h2' : Tendsto (fun k : ℕ => (step^[k + 1] v₀).1 a) atTop (𝓝 (vStar.1 a)) :=
      (CenteredVal.continuous_eval a).continuousAt.tendsto.comp
        (hlim.comp (tendsto_add_atTop_nat 1))
    exact tendsto_nhds_unique h1 h2'
  · let vStar : ProperCenteredVal ((space K).Os z) x₀ x₁ := ⟨w, hw_prop⟩
    have hcont_att : Continuous (attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy) :=
      continuous_attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy
    have hlim_sub : Tendsto (fun k : ℕ => step^[k] v₀) atTop (𝓝 vStar) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim
    have hlim_succ : Tendsto (fun k : ℕ => step^[k + 1] v₀) atTop (𝓝 vStar) :=
      hlim_sub.comp (tendsto_add_atTop_nat 1)
    let cSeq : ℕ → ℝ := fun k => attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy (step^[k + 1] v₀)
    let L : ℝ := attractionReal (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy vStar
    have hc_lim : Tendsto cSeq atTop (𝓝 L) :=
      (hcont_att.tendsto vStar).comp hlim_succ
    have hL_pos : 0 < L :=
      lt_of_lt_of_le (by norm_num) (attractionReal_ge_two (fixedStalk g hfix) x₀ x₁ hm h2 hφx hφy vStar)
    have hlog_lim : Tendsto (fun k => Real.log (cSeq k)) atTop (𝓝 (Real.log L)) :=
      (Real.continuousAt_log hL_pos.ne').tendsto.comp hc_lim
    have hcesaro : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, Real.log (cSeq k)) / (N : ℝ))
        atTop (𝓝 (Real.log L)) := cesaro_tendsto hlog_lim
    have hprod_eq : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, Real.log (cSeq k) =
          Real.log (attract g z (N + 1) : ℝ) - Real.log (attract g z 1 : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hc_eq : cSeq N = (attract g z (N + 2) : ℝ) / (attract g z (N + 1) : ℝ) := by
          have h1 := (orbitRoot_eq_iterate_push hg hd hp hu hcl hfix h2 hx₀ hx₁ hm hφx hφy (N + 1) 0).2
            (Nat.succ_pos N)
          simpa [cSeq] using h1
        rw [hc_eq, Real.log_div (hatt_pos (N + 2)).ne' (hatt_pos (N + 1)).ne']
        ring
    have hlogL_eq : Tendsto (fun N : ℕ => Real.log (attract g z (N + 1) : ℝ) / (N : ℝ))
        atTop (𝓝 (Real.log (d : ℝ))) := by
      have hshift : Tendsto (fun k : ℕ => Real.log ((attract g z (k + 1) : ℝ) ^ ((k + 1 : ℝ)⁻¹)))
          atTop (𝓝 (Real.log (d : ℝ))) := by
        have h1 : Tendsto (fun k : ℕ => (attract g z k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (d : ℝ)) := hmax
        have h2 : Tendsto (fun k : ℕ => (attract g z (k + 1) : ℝ) ^ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 (d : ℝ)) := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
            h1.comp (tendsto_add_atTop_nat 1)
        exact (Real.continuousAt_log (Nat.cast_pos.mpr (by omega : 0 < d)).ne').tendsto.comp h2
      have hratio : Tendsto (fun N : ℕ => ((N + 1 : ℝ) / (N : ℝ))) atTop (𝓝 1) := by
        have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hsum : Tendsto (fun N : ℕ => (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hinv
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hN']
      have hmul := hshift.mul hratio
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have ha_pos : (0 : ℝ) < (attract g z (N + 1) : ℝ) := hatt_pos (N + 1)
      rw [Real.log_rpow ha_pos]
      have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hNpos.ne', hN1]
    have hlog_eq : Real.log L = Real.log (d : ℝ) := by
      have h1 : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, Real.log (cSeq k)) / (N : ℝ))
          atTop (𝓝 (Real.log (d : ℝ))) := by
        have hsub : Tendsto (fun N : ℕ => Real.log (attract g z (N + 1) : ℝ) / (N : ℝ) -
            Real.log (attract g z 1 : ℝ) / (N : ℝ)) atTop (𝓝 (Real.log (d : ℝ) - 0)) := by
          refine hlogL_eq.sub ?_
          have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          simpa [div_eq_mul_inv] using hinv.const_mul (Real.log (attract g z 1 : ℝ))
        rw [sub_zero] at hsub
        refine hsub.congr fun N => ?_
        rw [hprod_eq N, sub_div]
      exact tendsto_nhds_unique hcesaro h1
    have hexp := congrArg Real.exp hlog_eq
    rwa [Real.exp_log hL_pos, Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < d))] at hexp

end ProperOrbitClosure

end DML.ValuationTree
