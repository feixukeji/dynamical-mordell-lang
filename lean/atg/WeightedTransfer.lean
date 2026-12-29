import ResidueCycle
import TransverseBound

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

private theorem sup_power_bound {R : Type} [CommRing R] (I J : Ideal R) (n : ℕ) :
    (I ⊔ J)^(n+1) ≤ I ⊔ J^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ (I ⊔ J^(n+1)) * (I ⊔ J) := mul_le_mul' ih le_rfl
      _ ≤ _ := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · exact Ideal.mul_le_left.trans le_sup_left
        · exact Ideal.mul_le_left.trans le_sup_left
        · exact Ideal.mul_le_right.trans le_sup_left
        · rw [← pow_succ]
          exact le_sup_right

private theorem pair_power_bound {R : Type} [CommRing R] (s t : R) {q : ℕ}
    (hq : 0 < q) (h : s ∣ t^q) : (Ideal.span {s} ⊔ Ideal.span {t})^q ≤ Ideal.span {s} := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact (sup_power_bound _ _ _).trans (sup_le le_rfl (by
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_le.mpr (by simpa using (Ideal.mem_span_singleton.mpr h))))

theorem weighted_power_mem {R : Type} [CommRing R] (I J : Ideal R)
    {s t w b : R} {q d : ℕ} (hqd : q ≤ d)
    (hs : s ∈ I) (ht : t ∈ J) (hb : b ∈ J^(d-q)) (hj : J^q ≤ I) :
    (w*t^d + s*b)^q ∈ I^d := by
  have ht' : t^d ∈ I * J^(d-q) := by
    have he : t^d = t^q * t^(d-q) := by rw [← pow_add, Nat.add_sub_of_le hqd]
    rw [he]
    exact Ideal.mul_mem_mul (hj (Ideal.pow_mem_pow ht q)) (Ideal.pow_mem_pow ht _)
  have hh : w*t^d + s*b ∈ I * J^(d-q) :=
    (I * J^(d-q)).add_mem ((I * J^(d-q)).mul_mem_left _ ht') (Ideal.mul_mem_mul hs hb)
  have hh' := Ideal.pow_mem_pow hh q
  apply (show (I * J^(d-q))^q ≤ I^d from ?_) hh'
  rw [mul_pow, ← pow_mul]
  calc
    I^q * J^((d-q)*q) = I^q * (J^q)^(d-q) := by rw [← pow_mul, Nat.mul_comm q]
    _ ≤ I^q * I^(d-q) := mul_le_mul' le_rfl (pow_le_pow_left' hj _)
    _ = I^d := by rw [← pow_add, Nat.add_sub_of_le hqd]

private theorem weighted_dvd_reflect {R S : Type} [CommRing R] [IsDomain R]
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
theorem weighted_dvd_target {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {x y : space K}
    (c : CurveModel (base K) x) (b : CurveModel (base K) y)
    (u : c.C ⟶ b.C) [IsFinite u] [IsDominant u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) {q d : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {s a : (space K).Raw} {v : (space K).Rawˣ} (hpow : f.rawMap s = v.val * s^d)
    (w : (space K).Os (c.map z))
    (hwa : f.rawMap a (c.map z) - w * (a (c.map z))^d ∈
      Ideal.span {s (c.map z)} * maximalIdeal ((space K).Os (c.map z))^(d-q))
    (hm : maximalIdeal ((space K).Os (c.map z)) =
      Ideal.span {s (c.map z)} ⊔ Ideal.span {a (c.map z)})
    (hdiv : c.map.rawMap s z ∣ (c.map.rawMap a z)^q) :
    b.map.rawMap s (u z) ∣ (b.map.rawMap a (u z))^q := by
  classical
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
  let F := c.map.mapOs z
  let M := maximalIdeal ((space K).Os (c.map z))
  let J := M.map F
  let I := Ideal.span {F (s (c.map z))}
  have hs : F (s (c.map z)) ∈ J := by
    apply Ideal.mem_map_of_mem
    change _ ∈ maximalIdeal _
    rw [hm]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have ha : F (a (c.map z)) ∈ J := by
    apply Ideal.mem_map_of_mem
    change _ ∈ maximalIdeal _
    rw [hm]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hj : J^q ≤ I := by
    have hd' : F (s (c.map z)) ∣ (F (a (c.map z)))^q := by
      simpa only [Scheme.Hom.rawMap_apply] using hdiv
    apply le_trans _ (pair_power_bound _ _ hq hd')
    change (M.map F)^q ≤ _
    rw [show M = _ from hm, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton]
  obtain ⟨r,hr,he⟩ := Ideal.mem_span_singleton_mul.mp hwa
  have he' : f.rawMap a (c.map z) = w * (a (c.map z))^d + s (c.map z)*r := by
    linear_combination -he
  have hr' : F r ∈ J^(d-q) := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem F hr
  have hsi : F (s (c.map z)) ∈ I := Ideal.subset_span rfl
  have hh := weighted_power_mem I J hqd hsi ha hr' hj (w := F w)
  have hh' : (F (s (c.map z)))^d ∣ (F (f.rawMap a (c.map z)))^q := by
    apply Ideal.mem_span_singleton.mp
    rw [← Ideal.span_singleton_pow]
    simpa only [he', map_add, map_mul, map_pow] using hh
  apply weighted_dvd_reflect (u.mapOs z) hi
  rw [map_pow, heq, heq, hpow]
  change F (v.val (c.map z) * (s (c.map z))^d) ∣ (F (f.rawMap a (c.map z)))^q
  rw [map_mul, map_pow]
  have hv : IsUnit (F (v.val (c.map z))) := (v.isUnit.apply _).map _
  exact hv.mul_left_dvd.mpr hh'

end DML.ProjectivePlane
