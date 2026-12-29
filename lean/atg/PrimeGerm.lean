module

public import PlaneGeometry
public import FixedGerm
public import PrimeRamification
public import VerticalSquare
public import OAI.NumberTheory.Transcendence.Geo.Log.Pole

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Transcendence.LineBundle

def P {K : Type} [Field K] (x p : space K) (hp : p ∈ closure {x}) :
    Ideal ((space K).Os p) :=
  (maximalIdeal ((space K).Os x)).comap
    ((space K).generizationOs (specializes_iff_mem_closure.mpr hp))

instance P_isPrime {K : Type} [Field K] (x p : space K) (hp : p ∈ closure {x}) :
    (P x p hp).IsPrime := by
  unfold P
  infer_instance

theorem section_mem_P {K : Type} [Field K] {x p : space K} (hp : p ∈ closure {x})
    {L : (space K).Line} {s : (space K).Raw} (hs : L.Reg s) :
    s p ∈ P x p hp ↔ ¬ IsUnit (s x) := by
  let u := (L.exists_frame' p).choose
  have hu : L.RegAt p u.val := (L.exists_frame' p).choose_spec
  let t : (space K).Raw := (u⁻¹).val * s
  have ht : (space K).RegAt p t := hu.frame_iff'.mp (hs p)
  have he := ht.generizationOs (specializes_iff_mem_closure.mpr hp)
  change (space K).generizationOs _ (((u⁻¹).val * s) p) = ((u⁻¹).val * s) x at he
  simp only [Pi.mul_apply, map_mul] at he
  have h₁ : IsUnit ((u⁻¹).val p) := (u⁻¹).isUnit.map (Pi.evalRingHom _ p)
  have h₂ : IsUnit ((u⁻¹).val x) := (u⁻¹).isUnit.map (Pi.evalRingHom _ x)
  have h₃ := h₁.map ((space K).generizationOs (specializes_iff_mem_closure.mpr hp))
  change ((space K).generizationOs _) (s p) ∈ maximalIdeal ((space K).Os x) ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have he' : IsUnit (((space K).generizationOs (specializes_iff_mem_closure.mpr hp)) (s p)) ↔
      IsUnit (s x) := by
    have hh := congrArg IsUnit he
    simpa only [IsUnit.mul_iff, h₃, h₂, true_and] using (iff_of_eq hh)
  exact not_congr he'

set_option backward.isDefEq.respectTransparency false in
private theorem localization_at_specialization {K : Type} [Field K]
    (x p : space K) (hp : p ∈ closure {x}) :
    letI := ((space K).generizationOs (specializes_iff_mem_closure.mpr hp)).toAlgebra
    IsLocalization.AtPrime ((space K).Os x) (P x p hp) := by
  let X := space K
  let P' := P x p hp
  obtain ⟨y,hy,hY⟩ := X.exists_generizationOs_prime P'
  let gy := X.generizationOs hy
  let gx := X.generizationOs (specializes_iff_mem_closure.mpr hp)
  let _ := gy.toAlgebra
  have : IsLocalization.AtPrime (X.Os y) P' := hY
  have hu (a : P'.primeCompl) : IsUnit (gx a) := by
    by_contra hn
    exact a.property (show a.val ∈ P' from mem_nonunits_iff.mpr hn)
  let ℓ : X.Os y →+* X.Os x := IsLocalization.lift hu
  have he : ℓ.comp gy = gx := RingHom.ext fun a => IsLocalization.lift_eq hu a
  have hℓ : IsLocalHom ℓ := by
    constructor
    intro a ha
    by_contra hn
    have ham : a ∈ maximalIdeal (X.Os y) := mem_nonunits_iff.mpr hn
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P' (X.Os y)] at ham
    have hle : P'.map gy ≤ (maximalIdeal (X.Os x)).comap ℓ := by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, he]
      exact le_rfl
    exact (mem_nonunits_iff.mp (hle ham)) ha
  have := hℓ
  have he' : (X.ptOs y).map ℓ = X.ptOs x := by
    rw [← X.ptOs_map_generizationOs hy, Scheme.pt.map_map, he,
      X.ptOs_map_generizationOs]
  have hyx : y = x := by
    have hh := congrArg Scheme.pt.support he'
    rw [Scheme.pt.support_map] at hh
    simpa only [Scheme.pt.support_ptOs] using hh
  subst y
  exact hY

set_option backward.isDefEq.respectTransparency false in
private theorem gen_mapOs_comm {X Y : Scheme.{0}} (f : X ⟶ Y) (x p : X)
    (h : x ⤳ p) (q : Y) (hq : f p = q) (u : Y.Os q) :
    X.generizationOs h (f.mapOs' p q hq u) =
      f.mapOs x (Y.generizationOs (hq ▸ (h.map f.continuous)) u) := by
  subst q
  exact (Scheme.Hom.stalkSpecializes_stalkMap_apply f x p h u).symm

private theorem dvr_submax_square {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hi : I < maximalIdeal R) :
    I ≤ maximalIdeal R ^ 2 := by
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  have he : (e (maximalIdeal R)).ofDual = (1 : ℕ∞) := by
    have hh := IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe R 1
    rw [pow_one] at hh
    exact congrArg OrderDual.ofDual (e.eq_symm_apply.mp hh.symm)
  have he2 : (e (maximalIdeal R ^ 2)).ofDual = (2 : ℕ∞) := by
    exact congrArg OrderDual.ofDual
      (e.eq_symm_apply.mp (IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe R 2).symm)
  have hh : (1 : ℕ∞) < (e I).ofDual := by
    have hh := e.lt_iff_lt.mpr hi
    change (e (maximalIdeal R)).ofDual < (e I).ofDual at hh
    rwa [he] at hh
  apply e.le_iff_le.mp
  change (e (maximalIdeal R ^ 2)).ofDual ≤ (e I).ofDual
  rw [he2]
  exact (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr hh

set_option backward.isDefEq.respectTransparency false in
theorem germ_derivative_mem_P {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {x p : space K} (hp : p ∈ closure {x})
    (hfix : f p = p) (hx : x ∈ primes f)
    {D : (space K).Os p → (space K).Os p} (hD : Leibniz D) (u : (space K).Os p)
    (hu : germ f p hfix u ∈ P x p hp) :
    D (germ f p hfix u) ∈ P x p hp := by
  have := integral K
  have : IsProjective (base K) := inferInstance
  have : Smooth (base K) := inferInstance
  have := (base K).isRegularLocalRing x
  have := (base K).isDomain_os x
  have hh := (base K).rdim_eq x
  rw [PSpace.rdim_fst, hx.1, Scheme.coheight_of_regular] at hh
  have hemb : embeddingDim ((space K).Os x) = 1 := by
    have hh' : (2 : ℕ∞) = 1 + (embeddingDim ((space K).Os x) : ℕ∞) := by
      simpa using hh
    have hh'' : (1 : ℕ∞) + (embeddingDim ((space K).Os x) : ℕ∞) = 1 + 1 := hh'.symm
    have hh''' := (WithTop.add_left_inj (by decide : (1 : ℕ∞) ≠ ⊤)).mp hh''
    exact_mod_cast hh'''
  have := dvr_of_embedding_dim ((space K).Os x) hemb
  have hlt : (maximalIdeal ((space K).Os (f x))).map (f.mapOs x) <
      maximalIdeal ((space K).Os x) := lt_of_le_of_ne
    (le_maximalIdeal (map_maximalIdeal_lt_top (f.mapOs x)).ne)
    (DML.Extension.map_maximalIdeal_ne_of_not_etale (base K) (surface K) f hf x hx.2)
  have hsq := dvr_submax_square hlt
  let φ := (space K).generizationOs (specializes_iff_mem_closure.mpr hp)
  let _ := φ.toAlgebra
  have : IsLocalization.AtPrime ((space K).Os x) (P x p hp) :=
    localization_at_specialization x p hp
  let r := germ f p hfix u
  have hr : φ r ∈ maximalIdeal ((space K).Os x) := hu
  have hfx : f x ⤳ p := by
    have hh := (specializes_iff_mem_closure.mpr hp).map f.continuous
    rwa [hfix] at hh
  have hcomm : φ r = f.mapOs x ((space K).generizationOs hfx u) :=
    gen_mapOs_comm f x p (specializes_iff_mem_closure.mpr hp) p hfix u
  have hnon : (space K).generizationOs hfx u ∈ maximalIdeal ((space K).Os (f x)) := by
    apply mem_nonunits_iff.mpr
    intro hunit
    have := hunit.map (f.mapOs x)
    exact (mem_nonunits_iff.mp hr) (hcomm.symm ▸ this)
  have hr2 : φ r ∈ maximalIdeal ((space K).Os x)^2 := by
    rw [hcomm]
    exact hsq (Ideal.mem_map_of_mem _ hnon)
  have hr2' : (algebraMap ((space K).Os p) ((space K).Os x)) r ∈
      (P x p hp ^ 2).map (algebraMap ((space K).Os p) ((space K).Os x)) := by
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal]
    exact hr2
  obtain ⟨a,ha,har⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (P x p hp).primeCompl ((space K).Os x) (P x p hp ^ 2) r).mp hr2'
  have hdar : D (a * r) ∈ P x p hp := by
    have hh := hD.powers (P x p hp) 1 (show a * r ∈ P x p hp ^ (1+1) from har)
    simpa using hh
  have hdr : a * D r ∈ P x p hp := by
    rw [hD.mul] at hdar
    exact (P x p hp).add_mem_iff_left ((P x p hp).mul_mem_right _ hu) |>.mp hdar
  exact ((P_isPrime x p hp).mem_or_mem hdr).resolve_left ha

end DML.ProjectivePlane
