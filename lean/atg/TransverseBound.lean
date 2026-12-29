import ExcludeFullCentre

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

set_option backward.isDefEq.respectTransparency false in
theorem transverse_dvd_of_large {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {x y : space K} (c : CurveModel (base K) x) (b : CurveModel (base K) y)
    (u : c.C ⟶ b.C) [IsFinite u] [IsDominant u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {e : ℕ} (hlen : localLength u z = (e : ℕ∞))
    (l m : Line K) (hne : l.carrier ≠ m.carrier)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hlp : c.map z ∈ l.carrier) (hmp : c.map z ∈ m.carrier)
    (hsing : (⇑f) ⁻¹' {c.map z} = {c.map z})
    {s a : (space K).Raw} {v : (space K).Rawˣ}
    (hs : (hyperplane K).Reg s) (ha : (hyperplane K).Reg a)
    (he : ∀ p, ¬ IsUnit (s p) ↔ p ∈ l.carrier)
    (he' : ∀ p, ¬ IsUnit (a p) ↔ p ∈ m.carrier)
    (hpow : f.rawMap s = v.val * s^d)
    (hbig : d < e) :
    c.map.rawMap s z ∣ (c.map.rawMap a z)^d := by
  classical
  by_contra hn
  have hm := line_pair_germs l m hne hc hlp hmp hs ha he he'
  obtain ⟨w,hw,hwa⟩ := transverse_mod_line hf hp l m hne hl hc hlp hmp
    hsing hs ha he he'
  have ht : ∃ a' : (space K).Os (c.map z), IsUnit a' ∧
      f.rawMap a (c.map z) - a' * (a (c.map z))^d ∈
        Ideal.span {s (c.map z)} * maximalIdeal ((space K).Os (c.map z))^(d-d) := by
    rw [Nat.sub_self, pow_zero, mul_one]
    exact ⟨w,hw,hwa⟩
  have hh := c.tangent_bound b f u h z hf hz hc (by omega : 0 < e)
    (by omega : 0 < d) hlen hpow (by omega : 0 < d) le_rfl ht hn hm
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega : 0 < d) hh)) hbig

private theorem local_dvd_reflect {R S : Type} [CommRing R] [IsDomain R]
    [ValuationRing R] [CommRing S] [IsDomain S] (φ : R →+* S)
    [IsLocalHom φ] (hi : Function.Injective φ) {a b : R} (h : φ a ∣ φ b) : a ∣ b := by
  rcases ValuationRing.dvd_total a b with hab | hba
  · exact hab
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero _
  obtain ⟨r,hr⟩ := hba
  obtain ⟨t,ht⟩ := h
  have ht' : 1 = φ r * t := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr hb)
    simpa only [mul_one, hr, map_mul, mul_assoc] using ht
  have hu : IsUnit r := IsUnit.of_map φ r
    (isUnit_of_dvd_one (show φ r ∣ 1 from ⟨t,ht'⟩))
  rw [hr, mul_comm]
  exact hu.mul_left_dvd.mpr dvd_rfl

set_option backward.isDefEq.respectTransparency false in
theorem transverse_dvd_target {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {x y : space K}
    (c : CurveModel (base K) x) (b : CurveModel (base K) y)
    (u : c.C ⟶ b.C) [IsFinite u] [IsDominant u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) {d : ℕ} {s a : (space K).Raw}
    {v : (space K).Rawˣ} (hpow : f.rawMap s = v.val * s^d)
    (w : (space K).Os (c.map z)) (_hw : IsUnit w)
    (hwa : f.rawMap a (c.map z) - w * (a (c.map z))^d ∈ Ideal.span {s (c.map z)})
    (hdiv : c.map.rawMap s z ∣ (c.map.rawMap a z)^d) :
    b.map.rawMap s (u z) ∣ (b.map.rawMap a (u z))^d := by
  have := c.smooth.smooth
  have := (c.map ≫ base K).isDomain_os z
  have := branch_dvr b.smooth (u z) (by
    have := IsProjective.isProper (c.map ≫ base K)
    simpa using u.isClosedMap _ hz)
  have := branch_dvr c.smooth z hz
  have : IsDomain (b.C.Os (u z)) := inferInstance
  have hi : Function.Injective (u.mapOs z) := by
    intro a b' he
    apply ((b.C).toFn_injective (u z))
    apply u.mapFn.injective
    rw [u.mapFn_toFn, u.mapFn_toFn, he]
  have heq (t : (space K).Raw) :
      u.mapOs z (b.map.rawMap t (u z)) = c.map.mapOs z (f.rawMap t (c.map z)) := by
    have hh := congrArg (fun g => Scheme.Hom.rawMap g t) h
    rw [Scheme.Hom.comp_rawMap u b.map, Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply, RingHom.comp_apply] at hh
    exact congrFun hh z
  apply local_dvd_reflect (u.mapOs z) hi
  rw [map_pow, heq, heq, hpow]
  change c.map.mapOs z (v.val (c.map z) * s (c.map z)^d) ∣
    (c.map.mapOs z (f.rawMap a (c.map z)))^d
  rw [map_mul, map_pow]
  have hh : c.map.rawMap s z ∣ c.map.rawMap (f.rawMap a) z := by
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hwa
    have he : f.rawMap a (c.map z) = w * (a (c.map z))^d + s (c.map z)*q := by
      linear_combination hq
    change c.map.mapOs z (s (c.map z)) ∣ c.map.mapOs z (f.rawMap a (c.map z))
    rw [he, map_add, map_mul, map_pow, map_mul]
    simp only [Scheme.Hom.rawMap_apply] at hdiv
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right ..)
  have hh' := pow_dvd_pow_of_dvd hh d
  have hv : IsUnit (c.map.mapOs z (v.val (c.map z))) := (v.isUnit.apply _).map _
  change c.map.mapOs z (v.val (c.map z)) * (c.map.rawMap s z)^d ∣
    (c.map.rawMap (f.rawMap a) z)^d
  exact (hv.mul_left_dvd).mpr hh'

end DML.ProjectivePlane
