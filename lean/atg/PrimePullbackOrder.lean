import InvariantPrimeReturn

/-! Recover the multiplicity of a totally invariant reduced curve
using the Picard action and its local equation at the generic point.
Normality then extends the principal-ideal identity across the curve. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsDominant f] [IsFinite f]
    (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {x : space K} (hx : Order.height x = 1) (hs : (⇑f) ⁻¹' {x} = {x})

omit [CharZero K] in
theorem prime_power_unique {n : ℤ}
    (hi : ((primeLine x)^n).Isomorphic ((primeLine x)^d))
    (h : Order.height x = 1) : n = (d:ℤ) := by
  obtain ⟨y,hy,hpos⟩ := intersecting_prime (base K) (surface K) (ample K) h
  have he : numClass ((primeLine x)^d) = n • numClass (primeLine x) := by
    rw [numClass_congr (base K) hi.symm,numClass_zpow (base K)]
  have ht := degree_eq_mul (locus_dim y hy) (numClass_restrict (incl y) he)
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl y) (base K)
  rw [map_pow,Numeric.power_degree (incl y ≫ base K) (locus_dim y hy)] at ht
  exact mul_right_cancel₀ hpos.ne' ht.symm

include hf hp hx hs

theorem prime_pullback_frame :
    ∀ z : space K, LocalUnit z
      ((space K).toFn z (f.rawMap (primeEquation x) z) /
        (space K).toFn z (primeEquation x z)^d) := by
  let X := space K
  let L := primeLine x
  let s := primeEquation x
  let M := f.lineMap L
  let t := f.rawMap s
  have sm := rank_two (base K) (surface K)
  have := dvr_prime sm x hx
  have hr : L.Reg s := (cuts_cartier (prime_cartier sm x hx)).reg
  have ht : M.Reg t := hr.pull f
  have hn : X.atGen s ≠ 0 := prime_equation_ne sm hx (genericPoint X)
  have hn' : X.atGen t ≠ 0 := by
    rw [show t = f.rawMap s from rfl,f.atGen_rawMap]
    exact (map_ne_zero f.mapFn).mpr hn
  obtain ⟨n,hunit⟩ := local_strip (prime_parameter (base K) (surface K) hx)
    (mul_ne_zero (M.coeff_ne_zero x) hn')
  let a := X.atGen t / X.atGen s ^ n
  have ha : a ≠ 0 := div_ne_zero hn' (zpow_ne_zero _ hn)
  have hratio (z : X) : (M/L^n).coeff z * a =
      X.toFn z (t z) / X.toFn z (s z)^n := by
    unfold a
    rw [coeff_div,coeff_zpow,div_mul_div_comm,← mul_zpow,← (hr z).toFn,← (ht z).toFn]
  have hv (z : X) (hz : Order.height z = 1) : LocalUnit z ((M/L^n).coeff z * a) := by
    rw [hratio]
    by_cases he : z = x
    · subst z; rw [(ht x).toFn]; exact hunit
    have hze : z ∉ closure {x} := fun e => he (prime_eq_of_mem hx hz e)
    have hu : IsUnit (s z) := (prime_equation_unit sm hx z).mpr hze
    have hu' : IsUnit (t z) := (f.isUnit_rawMap _ _).mpr
      ((prime_equation_unit sm hx _).mpr fun h => hze ((closure_singleton_fibre f hs).le h))
    rw [div_eq_mul_inv]
    exact (LocalUnit.of_unit hu').mul ((LocalUnit.of_unit hu).zpow n).inv
  have hi : (L^n).Isomorphic M := frame_iso (base K) (surface K) ha hv
  obtain ⟨e,_,he⟩ := positive_degree f hf
  have ed := unique_degree f hp (he (hyperplane K))
  subst e
  have hnd := prime_power_unique (hi.trans (he L)) hx
  have := LocallyOfFiniteType.isLocallyNoetherian (base K)
  intro z
  have : IsNoetherianRing (X.Os z) :=
    (inferInstance : IsNoetherianRing (X.presheaf.stalk z))
  have := normal_of_smooth (base K) z
  have hzz : LocalUnit z ((M/L^n).coeff z * a) := by
    rw [localUnit_iff ha]
    exact ⟨Regular.of_dvr fun y _ _ =>
      ((localUnit_iff ha).mp (hv y (height_dvr (base K) (surface K) y))).1,
      Regular.of_dvr fun y _ _ =>
      ((localUnit_iff ha).mp (hv y (height_dvr (base K) (surface K) y))).2⟩
  rw [hratio,hnd,zpow_natCast] at hzz
  exact hzz

theorem prime_pullback_ideal (z : space K) :
    ((incl x).ker.stalk (f z)).map (f.mapOs z) = (incl x).ker.stalk z ^ d := by
  have sm := rank_two (base K) (surface K)
  have cut := cuts_cartier (prime_cartier sm x hx)
  have hcut (w) : (incl x).ker.stalk w = Ideal.span {primeEquation x w} := cut.stalk w
  rw [hcut,hcut,Ideal.map_span,image_singleton,Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton]
  obtain ⟨u,hu⟩ := prime_pullback_frame f hf hp hx hs z
  have hn : (space K).toFn z (primeEquation x z) ≠ 0 :=
    (map_ne_zero_iff _ ((space K).toFn_injective z)).mpr (prime_equation_ne sm hx z)
  apply Associated.symm
  refine ⟨u,(space K).toFn_injective z ?_⟩
  rw [map_mul,map_pow,mul_comm]
  exact (eq_div_iff (pow_ne_zero d hn)).mp hu

theorem prime_fibre_power :
    DML.Extension.fibreIdeal f x = maximalIdeal ((space K).Os x)^d := by
  have h := prime_pullback_ideal f hf hp hx hs x
  have hfix : f x = x := hs.ge (mem_singleton _)
  have he : (incl x).ker.stalk (f x) = maximalIdeal ((space K).Os (f x)) := by
    rw [hfix,stalk_at_prime]
  rw [he,stalk_at_prime] at h
  exact h

end DML.ProjectivePlane
