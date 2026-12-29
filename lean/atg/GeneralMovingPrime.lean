import PrimePullbackOrder
import WanderingPrime
import PrimeRamification

/-! Recover the multiplicity of a totally invariant reduced curve
using the Picard action and its local equation at the generic point.
Normality then extends the principal-ideal identity across the curve. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K}
    [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsAlgClosed K] [CharZero K] [IsProjective π] in
include π dim in
theorem prime_moving_frame (f : X ⟶ X) [IsDominant f] [IsFinite f]
    {x y : X} (hx : Order.height x = 1) (hy : f x = y)
    (hs : (⇑f) ⁻¹' {y} = {x}) :
    ∃ n : ℕ, 0 < n ∧ localLength f x = (n : ℕ∞) ∧
      ∀ z : X, LocalUnit z (X.toFn z (f.rawMap (primeEquation y) z) /
        X.toFn z (primeEquation x z)^n) := by

  classical
  let L := primeLine x
  let M := f.lineMap (primeLine y)
  let s := primeEquation x
  let t := f.rawMap (primeEquation y)
  have sm := rank_two π dim
  have hy' : Order.height y = 1 := hy ▸ (height_image π f x).trans hx
  have hr : L.Reg s := (cuts_cartier (prime_cartier sm x hx)).reg
  have ht : M.Reg t := ((cuts_cartier (prime_cartier sm y hy')).reg).pull f
  have hn : X.atGen s ≠ 0 := prime_equation_ne sm hx _
  have hn' : X.atGen t ≠ 0 := by
    rw [show t = f.rawMap (primeEquation y) from rfl, f.atGen_rawMap]
    exact (map_ne_zero f.mapFn).mpr (prime_equation_ne sm hy' _)
  have := dvr_prime sm x hx
  have htx : t x ≠ 0 := (reg_ne_zero_iff ht x).mp (fun h => hn' (by rw [h]; exact map_zero _))
  have hparam := prime_parameter π dim hx
  obtain ⟨n,ha⟩ := IsDiscreteValuationRing.associated_pow_irreducible htx hparam
  have htxm : t x ∈ maximalIdeal (X.Os x) := by
    have hh : primeEquation y (f x) ∈ maximalIdeal (X.Os (f x)) := by
      apply mem_nonunits_iff.mpr
      rw [hy]
      exact fun hu => (prime_equation_unit sm hy' y).mp hu (subset_closure (mem_singleton _))
    change f.rawMap (primeEquation y) x ∈ _
    rw [Scheme.Hom.rawMap_apply]
    exact map_maximalIdeal_le (f.mapOs x) (Ideal.mem_map_of_mem _ hh)
  have hnpos : 0 < n := by
    by_contra! hh
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero] at ha
    exact (mem_nonunits_iff.mp htxm) (ha.isUnit_iff.mpr isUnit_one)
  have hlen : localLength f x = (n : ℕ∞) := by
    change Module.length (X.Os x) ((X.Os x) ⧸ (maximalIdeal (X.Os (f x))).map (f.mapOs x)) = _
    have he : (maximalIdeal (X.Os (f x))).map (f.mapOs x) = Ideal.span {t x} := by
      have hymax : maximalIdeal (X.Os y) = Ideal.span {primeEquation y y} := by
        rw [← stalk_at_prime y]
        exact (cuts_cartier (prime_cartier sm y hy')).stalk y
      have aux (v : X) (hv : f x = v) (hmax : maximalIdeal (X.Os v) = Ideal.span {primeEquation y v}) :
          (maximalIdeal (X.Os v)).map (f.mapOs' x v hv) = Ideal.span {t x} := by
        subst v
        rw [Scheme.Hom.mapOs'_rfl, hmax, Ideal.map_span, Set.image_singleton]
        rfl
      exact aux _ rfl (by rw [hy]; exact hymax)
    rw [he, Ideal.span_singleton_eq_span_singleton.mpr ha,
      ← Ideal.span_singleton_pow, ← hparam.maximalIdeal_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  let a := X.atGen t / X.atGen s ^ n
  have ha0 : a ≠ 0 := div_ne_zero hn' (pow_ne_zero _ hn)
  have hratio (z : X) : ((M / L^n).coeff z) * a =
      X.toFn z (t z) / (X.toFn z (s z))^n := by
    unfold a
    rw [coeff_div, coeff_pow, div_mul_div_comm, ← mul_pow, ← (hr z).toFn, ← (ht z).toFn]
  have hv (z : X) (hz : Order.height z = 1) : LocalUnit z ((M / L^n).coeff z * a) := by
    rw [hratio]
    by_cases he : z = x
    · subst z
      obtain ⟨u,hu⟩ := ha.symm
      have he : X.toFn x (t x) / (X.toFn x (s x))^n = X.toFn x (u : X.Os x) := by
        apply (div_eq_iff (pow_ne_zero _ ((map_ne_zero_iff _ (X.toFn_injective x)).mpr
          (prime_equation_ne sm hx x)))).mpr
        rw [← map_pow, ← map_mul, mul_comm]
        exact congrArg (X.toFn x) hu.symm
      rw [he]
      exact LocalUnit.of_unit u.isUnit
    have hze : z ∉ closure {x} := fun e => he (prime_eq_of_mem hx hz e)
    have hu : IsUnit (s z) := (prime_equation_unit sm hx z).mpr hze
    have hfz : f z ∉ closure {y} := by
      intro hh
      have hfy : f z = y := prime_eq_of_mem hy' ((height_image π f z).trans hz) hh
      exact he (mem_singleton_iff.mp (hs.le hfy))
    have hu' : IsUnit (t z) := (f.isUnit_rawMap _ _).mpr ((prime_equation_unit sm hy' _).mpr hfz)
    rw [div_eq_mul_inv]
    have hpw (k : ℕ) : LocalUnit z ((X.toFn z (s z))^k) := by
      obtain ⟨v,hv⟩ := LocalUnit.of_unit hu
      exact ⟨v^k, by rw [Units.val_pow_eq_pow_val, map_pow, hv]⟩
    exact (LocalUnit.of_unit hu').mul (hpw _).inv
  refine ⟨n, hnpos, hlen, ?_⟩
  intro z
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing (X.Os z) := (inferInstance : IsNoetherianRing (X.presheaf.stalk z))
  have := normal_of_smooth π z
  have hzz : LocalUnit z ((M / L^n).coeff z * a) := by
    rw [localUnit_iff ha0]
    exact ⟨Regular.of_dvr fun y _ _ =>
      ((localUnit_iff ha0).mp (hv y (height_dvr π dim y))).1,
      Regular.of_dvr fun y _ _ =>
      ((localUnit_iff ha0).mp (hv y (height_dvr π dim y))).2⟩
  rw [hratio] at hzz
  exact hzz

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsAlgClosed K] [CharZero K] [IsProjective π] in
include π dim in
theorem prime_moving_pull (f : X ⟶ X) [IsDominant f] [IsFinite f]
    {x y : X} (hx : Order.height x = 1) (hy : f x = y)
    (hs : (⇑f) ⁻¹' {y} = {x}) :
    ∃ n : ℕ, 0 < n ∧ localLength f x = (n : ℕ∞) ∧
      (∀ z : X, ((incl y).ker.stalk (f z)).map (f.mapOs z) =
        (incl x).ker.stalk z ^ n) ∧ (1 < n → x ∈ primes f) := by
  obtain ⟨n,hn,hlen,hframe⟩ := prime_moving_frame (π := π) (dim := dim) f hx hy hs
  have sm := rank_two π dim
  have hy' : Order.height y = 1 := hy ▸ (height_image π f x).trans hx
  have hcut (a : X) (ha : Order.height a = 1) (z : X) :
      (incl a).ker.stalk z = Ideal.span {primeEquation a z} :=
    (cuts_cartier (prime_cartier sm a ha)).stalk z
  refine ⟨n,hn,hlen,?_,?_⟩
  · intro z
    obtain ⟨u,hu⟩ := hframe z
    have hass : Associated ((primeEquation x z)^n) (f.rawMap (primeEquation y) z) := by
      refine ⟨u, X.toFn_injective z ?_⟩
      rw [map_mul, map_pow, hu]
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _ (X.toFn_injective z)).mpr
        (prime_equation_ne sm hx z)))]
    rw [hcut y hy', hcut x hx, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
      Ideal.span_singleton_eq_span_singleton]
    exact hass.symm
  · intro hlarge
    refine ⟨hx, ?_⟩
    intro he
    have hh := length_etale he
    rw [hlen] at hh
    have : n = 1 := by exact_mod_cast hh
    omega

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
omit [IsAlgClosed K] [CharZero K] [IsProjective π] in
include π dim in
theorem prime_moving_degree_one (f : X ⟶ X) [IsDominant f] [IsFinite f]
    (_hf : f ≫ π = π) {x y : X} (hx : Order.height x = 1)
    (hy : f x = y) (hs : (⇑f) ⁻¹' {y} = {x}) (h1 : localLength f x = 1)
    (g : locus x ⟶ locus y) [IsDominant g] (hg : g ≫ incl y = incl x ≫ f) :
    coverDegree g = coverDegree f := by
  classical
  have : AlgebraicGeometry.IsIntegral (locus x) := inferInstance
  have : AlgebraicGeometry.IsIntegral (locus y) := inferInstance
  obtain ⟨n,_,hn,hid,_⟩ := prime_moving_pull (π := π) (dim := dim) f hx hy hs
  have hn' : n = 1 := by exact_mod_cast hn.symm.trans h1
  have hsq : IsPullback (incl x) g f (incl y) := by
    apply isPullback_of_isClosedImmersion (incl x) (incl y) g f hg.symm
    apply Scheme.IdealSheafData.ext_stalk
    intro z
    rw [Scheme.IdealSheafData.stalk_comap]
    simpa only [hn', pow_one] using hid z
  have : IsFinite (g ≫ incl y) := by rw [hg]; infer_instance
  have : IsFinite g := IsFinite.of_comp g (incl y)
  have hd := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hd.rdim, hd.rdim])
  have : Flat g := MorphismProperty.of_isPullback hsq (inferInstance : Flat f)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFiniteType (incl y ≫ π) := inferInstance
  have : IsLocallyNoetherian (locus y) := LocallyOfFiniteType.isLocallyNoetherian (incl y ≫ π)
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation g :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let z := genericPoint (locus y)
  rw [← rank_eq_degree g z, ← rank_eq_degree f ((incl y) z)]
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq z

end DML.Ramification
