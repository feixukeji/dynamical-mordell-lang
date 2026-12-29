import PicardDecomposition
import PicardExcision
import ContractionOpenTransfer
import BiratPicardInjective
import BranchConjugacy

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification
open scoped nonZeroDivisors

set_option backward.isDefEq.respectTransparency false in
private theorem iso_local {K : Type} [Field K] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (ρ : Y ⟶ Sp K) [LocallyOfFiniteType ρ] [LocallyOfFiniteType (f ≫ ρ)] (z : X)
    (hz : f z ∈ isoLocus f) :
    Function.Bijective (f.mapOs z) ∧ Order.height (f z) = Order.height z := by
  have ⟨U,hU,hzU⟩ := mem_isoLocus.mp hz
  have : IsIso (f ∣_ U) := hU
  have : IsOpenImmersion (f ∣_ U) := inferInstance
  let V := f ⁻¹ᵁ U
  let z' : V.toScheme := ⟨z,hzU⟩
  have hb : Function.Bijective ((V.ι ≫ f).mapOs z') := by
    have he : V.ι ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
    rw [he, Scheme.Hom.comp_mapOs]
    exact ( (f ∣_ U).bijective_mapOs z').comp (U.ι.bijective_mapOs _)
  have hb' : Function.Bijective (f.mapOs z) := by
    rw [Scheme.Hom.comp_mapOs] at hb
    constructor
    · intro a b hab
      apply hb.injective
      change V.ι.mapOs z' (f.mapOs z a) = V.ι.mapOs z' (f.mapOs z b)
      rw [hab]
    · intro b
      obtain ⟨a,ha⟩ := hb.surjective (V.ι.mapOs z' b)
      exact ⟨a, (V.ι.bijective_mapOs z').injective ha⟩
  refine ⟨hb', ?_⟩
  have h1 := (U.ι ≫ ρ).height_eq_of_isOpenImmersion (f ∣_ U) z'
  have h2 := ρ.height_eq_of_isOpenImmersion U.ι ((f ∣_ U) z')
  have h3 := (f ≫ ρ).height_eq_of_isOpenImmersion V.ι z'
  have he : U.ι ((f ∣_ U) z') = f z := morphismRestrict_base_coe f U z'
  rw [he] at h2
  change Order.height (f z) = Order.height ((f ∣_ U) z') at h2
  change Order.height z = Order.height z' at h3
  exact h2.trans (h1.trans h3.symm)

private theorem associated_units {R : Type} [CommRing R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) : Associated a b := by
  refine ⟨ha.unit⁻¹ * hb.unit, ?_⟩
  rw [Units.val_mul, ← mul_assoc, ha.mul_val_inv, one_mul, hb.unit_spec]

private theorem local_ratio {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (z : X)
    {a b : X.Os z} (ha : a ≠ 0) (h : Associated a b) :
    LocalUnit z (X.toFn z b / X.toFn z a) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u, ?_⟩
  rw [← hu, map_mul]
  exact (mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (X.toFn_injective z)).mpr ha)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem pull_other_prime {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [Smooth π]
    [IsProjective ρ] [Smooth ρ] (dx : topologicalKrullDim X = 2)
    (dy : topologicalKrullDim Y = 2) (σ : X ⟶ Y) [IsDominant σ]
    (hπ : σ ≫ ρ = π) {x z : X} (hx : Order.height x = 1) (hz : Order.height z = 1)
    (hzU : σ z ∈ isoLocus σ)
    (hU : ∀ w : X, w ∉ closure {x} → σ w ∈ isoLocus σ)
    (hzx : z ≠ x) :
    ∃ n : ℤ, (σ.lineMap (primeLine (σ z))).Isomorphic
      (primeLine z * (primeLine x)^n) := by
  classical
  have := IsProjective.isProper ρ
  have : LocallyOfFiniteType ρ := inferInstance
  have : LocallyOfFiniteType (σ ≫ ρ) := by rw [hπ]; infer_instance
  have hz' := (iso_local σ ρ z hzU).2.trans hz
  have hzx' : z ∉ closure {x} := fun h => hzx (prime_eq_of_mem hx hz h)
  let P := primeEquation (σ z)
  let Q := primeEquation z
  have hp : (primeLine (σ z)).Reg P :=
    (cuts_cartier (prime_cartier (rank_two ρ dy) _ hz')).reg
  have hq : (primeLine z).Reg Q :=
    (cuts_cartier (prime_cartier (rank_two π dx) _ hz)).reg
  have hp0 : Y.atGen P ≠ 0 := prime_equation_ne (rank_two ρ dy) hz' _
  have hq0 : X.atGen Q ≠ 0 := prime_equation_ne (rank_two π dx) hz _
  let a := σ.mapFn (Y.atGen P) / X.atGen Q
  have ha : a ≠ 0 := div_ne_zero ((map_ne_zero σ.mapFn).mpr hp0) hq0
  have hgood (w : X) (hw : Order.height w = 1) (hwx : w ≠ x) :
      LocalUnit w (((σ.lineMap (primeLine (σ z)) / primeLine z).coeff w) * a) := by
    have hwU := hU w (fun hh => hwx (prime_eq_of_mem hx hw hh))
    obtain ⟨hsur,hwh⟩ := iso_local σ ρ w hwU
    have hw' : Order.height (σ w) = 1 := hwh.trans hw
    have hrat : (σ.lineMap (primeLine (σ z)) / primeLine z).coeff w * a =
        X.toFn w (σ.mapOs w (P (σ w))) / X.toFn w (Q w) := by
      dsimp [a]
      rw [coeff_div, map_line_coeff, div_mul_div_comm, ← map_mul,
        ← (hp (σ w)).toFn, ← (hq w).toFn, σ.mapFn_toFn]
    rw [hrat]
    have hqne (w : X) : Q w ≠ 0 := by
      intro he
      have hh := (hq w).toFn
      rw [he, map_zero] at hh
      exact hq0 ((mul_eq_zero.mp hh.symm).resolve_left ((primeLine z).coeff_ne_zero w))
    apply local_ratio w (hqne w)
    by_cases he : w = z
    · subst w
      have := dvr_prime (rank_two π dx) z hz
      have := dvr_prime (rank_two ρ dy) (σ z) hz'
      have hpM := (prime_parameter ρ dy hz').maximalIdeal_eq
      have hqM := (prime_parameter π dx hz).maximalIdeal_eq
      apply Ideal.span_singleton_eq_span_singleton.mp
      change Ideal.span {primeEquation z z} = Ideal.span {σ.mapOs z (primeEquation (σ z) (σ z))}
      rw [← hqM, ← Set.image_singleton, ← Ideal.map_span, ← hpM]
      exact (map_maximalIdeal_of_surjective _ hsur.surjective).symm
    · have hsw : σ w ≠ σ z := by
        intro hh
        apply he
        exact (DML.Extension.fibre_singleton_of_isoLocus σ z hzU).le hh
      have hpw : IsUnit (P (σ w)) := (prime_equation_unit (rank_two ρ dy) hz' _).mpr
        (fun hh => hsw (prime_eq_of_mem hz' hw' hh))
      have hqw : IsUnit (Q w) := (prime_equation_unit (rank_two π dx) hz _).mpr
        (fun hh => he (prime_eq_of_mem hz hw hh))
      exact associated_units hqw (hpw.map (σ.mapOs w))
  obtain ⟨n,hn⟩ := clear_boundary π dx hx ha hgood
  refine ⟨n, ?_⟩
  have hh := hn.mul (LineBundle.Isomorphic.refl (primeLine z))
  have hh' : ((primeLine x)^n * primeLine z).Isomorphic
      (σ.lineMap (primeLine (σ z))) := by
    apply hh.trans
    exact ⟨1, by simp⟩
  exact hh'.symm.trans (by
    rw [mul_comm]
    )

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem contraction_picard {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [Smooth π]
    [IsProjective ρ] [Smooth ρ] (dx : topologicalKrullDim X = 2)
    (dy : topologicalKrullDim Y = 2) (σ : X ⟶ Y) [IsDominant σ]
    (hπ : σ ≫ ρ = π) {x : X} (hx : Order.height x = 1)
    (hU : ∀ w : X, w ∉ closure {x} → σ w ∈ isoLocus σ) (L : X.Line) :
    ∃ M : Y.Line, ∃ n : ℤ, (σ.lineMap M * (primeLine x)^n).Isomorphic L := by
  classical
  have gen (z : X) (hz : Order.height z = 1) :
      ∃ M : Y.Line, ∃ n : ℤ, (σ.lineMap M * (primeLine x)^n).Isomorphic (primeLine z) := by
    by_cases he : z = x
    · subst z
      exact ⟨1,1, by rw [map_one,one_mul,zpow_one]⟩
    have hzU := hU z (fun hh => he (prime_eq_of_mem hx hz hh))
    obtain ⟨n,hn⟩ := pull_other_prime π ρ dx dy σ hπ hx hz hzU hU he
    refine ⟨primeLine (σ z), -n, ?_⟩
    have hh := hn.mul (LineBundle.Isomorphic.refl ((primeLine x)^(-n)))
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at hh
    exact hh
  have all (F : Finset X) (hF : ∀ z ∈ F, Order.height z = 1) (a : X → ℤ) :
      ∃ M : Y.Line, ∃ n : ℤ, (σ.lineMap M * (primeLine x)^n).Isomorphic
        (∏ z ∈ F, (primeLine z)^(a z)) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,0, by simp; exact .refl _⟩
    | @insert z F hz ih =>
      obtain ⟨M,n,hn⟩ := gen z (hF z (Finset.mem_insert_self ..))
      obtain ⟨N,m,hm⟩ := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy))
      have hpow := hn.zpow (a z)
      rw [mul_zpow, ← map_zpow, ← zpow_mul] at hpow
      refine ⟨M^(a z)*N, n*(a z)+m, ?_⟩
      rw [Finset.prod_insert hz, map_mul, zpow_add]
      have hh := hpow.mul hm
      convert hh using 1; ac_rfl
  obtain ⟨F,hF,a,ha⟩ := picard_decomposition π dx L
  obtain ⟨M,n,hn⟩ := all F hF a
  exact ⟨M,n,hn.trans ha⟩

end DML.Picard
