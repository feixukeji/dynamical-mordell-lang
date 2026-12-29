import MovingBranch
import WeightedTransfer

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

private theorem moving_dvd_reflect {R S : Type} [CommRing R] [IsDomain R]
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


variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {x y : X}
    (c : CurveModel π x) (b : CurveModel π y) (f : X ⟶ X)
    (u : c.C ⟶ b.C) (h : u ≫ b.map = c.map ≫ f) (z : c.C)

include h in
theorem CurveModel.large_moving_weighted [IsProjective π] (hf : f ≫ π = π) (hz : IsClosed {z})
    [IsFinite u] (hc : IsClosed {c.map z})
    {e d q : ℕ} (he : 0 < e) (hq : 0 < q) (hqd : q ≤ d)
    (hlen : localLength u z = (e:ℕ∞))
    {s s' t t' : X.Raw} (hs : Associated (f.rawMap s' (c.map z)) (s (c.map z)^d))
    (ht : ∃ a : X.Os (c.map z), IsUnit a ∧ f.rawMap t' (c.map z) - a * t (c.map z)^d ∈
      Ideal.span {s (c.map z)} * IsLocalRing.maximalIdeal (X.Os (c.map z))^(d-q))
    (_hn : c.map.rawMap s z ≠ 0) (hbig : d < e)
    (hm : IsLocalRing.maximalIdeal (X.Os (c.map z)) =
      Ideal.span {s (c.map z)} ⊔ Ideal.span {t (c.map z)}) :
    c.map.rawMap s z ∣ (c.map.rawMap t z)^q ∧
      c.map.rawMap s z ∣ u.mapOs z (b.map.rawMap t' (u z)) := by
  have := c.smooth.smooth
  have := b.smooth.smooth
  have := IsProjective.isProper (c.map ≫ π)
  have := IsProjective.isProper (b.map ≫ π)
  have hzu : IsClosed {u z} := by simpa using u.isClosedMap _ hz
  have := (c.map ≫ π).isDomain_os z
  have := (b.map ≫ π).isDomain_os (u z)
  have := branch_dvr c.smooth z hz
  have := branch_dvr b.smooth (u z) hzu
  let _ := ((c.map ≫ π).spOs z).toAlgebra
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible (b.C.Os (u z))
  have hbase : u ≫ b.map ≫ π = c.map ≫ π := by
    rw [← Category.assoc,h,Category.assoc,hf]
  have hF (k : K) : c.map.mapOs z (π.spOs (c.map z) k) = (c.map ≫ π).spOs z k := by
    rw [Scheme.Hom.spOs_apply,Scheme.Hom.spOs_apply,Scheme.Hom.comp_spCoord]
    rfl
  have hG (k : K) : u.mapOs z ((b.map ≫ π).spOs (u z) k) = (c.map ≫ π).spOs z k := by
    rw [← hbase,Scheme.Hom.spOs_apply,Scheme.Hom.spOs_apply,Scheme.Hom.comp_spCoord u]
    rfl
  obtain ⟨a,ha,hdiv'⟩ := ht
  obtain ⟨v',hv',he'⟩ := Ideal.mem_span_singleton_mul.mp hdiv'
  have eq : u.mapOs z (b.map.rawMap t' (u z)) =
      c.map.mapOs z (a*t (c.map z)^d + s (c.map z)*v') := by
    have heq := congrArg (fun g => Scheme.Hom.rawMap g t') h
    rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply,RingHom.comp_apply] at heq
    rw [he',add_sub_cancel]
    exact congrFun heq z
  have hrel : PowerRelation (c.map.mapOs z) (u.mapOs z) d (s (c.map z)) := by
    obtain ⟨w,hw⟩ := hs
    have eq' := congrArg (fun g => Scheme.Hom.rawMap g s') h
    rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply,RingHom.comp_apply] at eq'
    refine ⟨b.map.rawMap s' (u z),w.val,w.isUnit,?_⟩
    have ev : u.mapOs z (b.map.rawMap s' (u z)) =
        c.map.mapOs z (f.rawMap s' (c.map z)) := congrFun eq' z
    rw [ev,← map_mul,hw,map_pow]
  have hdiv : c.map.rawMap s z ∣ (c.map.rawMap t z)^q := by
    by_contra hpole
    have hy : c.map.rawMap t z ≠ 0 := fun e => hpole (by rw [e,zero_pow hq.ne']; exact dvd_zero _)
    obtain ⟨r,hr⟩ := (ValuationRing.dvd_total (c.map.rawMap s z)
        ((c.map.rawMap t z)^q)).resolve_left hpole
    have hmr : r ∈ IsLocalRing.maximalIdeal (c.C.Os z) := by
      apply mem_nonunits_iff.mpr
      intro hur
      exact hpole (by rw [hr]; exact ⟨↑hur.unit⁻¹,by rw [mul_assoc,hur.mul_val_inv,mul_one]⟩)
    have hi := tangent_index (π.spOs (c.map z)) ((b.map ≫ π).spOs (u z))
      (c.map.mapOs z) (u.mapOs z) hF hG (residue_lifts π _ hc)
      (residue_lifts (b.map ≫ π) _ hzu) (residue_lifts (c.map ≫ π) _ hz)
      (c.fractions z) hm hp he (lt_of_lt_of_le hq hqd) (branch_index _ hp hlen)
      hrel hq hqd ha hv' eq hmr (hr.trans (mul_comm ..)) hy
    exact hbig.not_ge (Nat.le_of_dvd (lt_of_lt_of_le hq hqd) hi)
  refine ⟨hdiv, ?_⟩
  rw [eq,map_add,map_mul,map_pow,map_mul]
  have hdiv' : c.map.mapOs z (s (c.map z)) ∣ (c.map.mapOs z (t (c.map z)))^q := by
    simpa only [Scheme.Hom.rawMap_apply] using hdiv
  have hle : c.map.mapOs z (s (c.map z)) ∣ (c.map.mapOs z (t (c.map z)))^d := by
    rw [← Nat.add_sub_of_le hqd, pow_add]
    exact dvd_mul_of_dvd_left hdiv' _
  have hdiv'' : c.map.mapOs z (s (c.map z)) ∣
      c.map.mapOs z (t (c.map z)^d) := by
    simpa only [map_pow] using hle
  simp only [Scheme.Hom.rawMap_apply] at hdiv ⊢
  exact dvd_add (dvd_mul_of_dvd_right (by simpa only [map_pow] using hdiv'') _) (dvd_mul_right ..)

omit [IsAlgClosed K] [CharZero K] in
include h in
set_option backward.isDefEq.respectTransparency false in
theorem CurveModel.weighted_moving_target [IsProjective π] (_hf : f ≫ π = π) (hz : IsClosed {z})
    [IsFinite u] [IsDominant u] {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {s s' t t' : X.Raw} (hs : Associated (f.rawMap s' (c.map z)) (s (c.map z)^d))
    (ht : ∃ a : X.Os (c.map z), IsUnit a ∧ f.rawMap t' (c.map z) - a * t (c.map z)^d ∈
      Ideal.span {s (c.map z)} * IsLocalRing.maximalIdeal (X.Os (c.map z))^(d-q))
    (hm : IsLocalRing.maximalIdeal (X.Os (c.map z)) = Ideal.span {s (c.map z)} ⊔ Ideal.span {t (c.map z)})
    (hdiv : c.map.rawMap s z ∣ (c.map.rawMap t z)^q) :
    b.map.rawMap s' (u z) ∣ (b.map.rawMap t' (u z))^q := by
  classical
  have := c.smooth.smooth
  have := b.smooth.smooth
  have := IsProjective.isProper (c.map ≫ π)
  have hzu : IsClosed {u z} := by simpa using u.isClosedMap _ hz
  have := (c.map ≫ π).isDomain_os z
  have := (b.map ≫ π).isDomain_os (u z)
  have := branch_dvr c.smooth z hz
  have := branch_dvr b.smooth (u z) hzu
  have hi : Function.Injective (u.mapOs z) := by
    intro a b' he
    apply (b.C.toFn_injective (u z))
    apply u.mapFn.injective
    rw [u.mapFn_toFn, u.mapFn_toFn, he]
  have heq (t : X.Raw) : u.mapOs z (b.map.rawMap t (u z)) =
      c.map.mapOs z (f.rawMap t (c.map z)) := by
    have hh := congrArg (fun g => Scheme.Hom.rawMap g t) h
    rw [Scheme.Hom.comp_rawMap u b.map, Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply, RingHom.comp_apply] at hh
    exact congrFun hh z
  let F := c.map.mapOs z
  let M := IsLocalRing.maximalIdeal (X.Os (c.map z))
  let J := M.map F
  let I := Ideal.span {F (s (c.map z))}
  have hsI : F (s (c.map z)) ∈ I := Ideal.subset_span rfl
  have htJ : F (t (c.map z)) ∈ J := by
    apply Ideal.mem_map_of_mem
    change _ ∈ maximalIdeal _
    rw [hm]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hj : J^q ≤ I := by
    have hd' : F (s (c.map z)) ∣ (F (t (c.map z)))^q := by
      simpa only [Scheme.Hom.rawMap_apply] using hdiv
    change (M.map F)^q ≤ _
    rw [show M = _ from hm, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton]
    rcases ValuationRing.dvd_total (F (s (c.map z))) (F (t (c.map z))) with hab | hba
    · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr hab)]
      exact Ideal.pow_le_self hq.ne'
    · rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr hba),
        Ideal.span_singleton_pow]
      exact Ideal.span_singleton_le_span_singleton.mpr hd'
  obtain ⟨a,_,ha⟩ := ht
  obtain ⟨v,hv,hv'⟩ := Ideal.mem_span_singleton_mul.mp ha
  have he : f.rawMap t' (c.map z) = a * t (c.map z)^d + s (c.map z)*v := by
    linear_combination -hv'
  have hvJ : F v ∈ J^(d-q) := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem F hv
  have hh := DML.ProjectivePlane.weighted_power_mem I J hqd hsI htJ hvJ hj (w := F a)
  have hh' : (F (s (c.map z)))^d ∣ (F (f.rawMap t' (c.map z)))^q := by
    apply Ideal.mem_span_singleton.mp
    rw [← Ideal.span_singleton_pow]
    simpa only [he, map_add, map_mul, map_pow] using hh
  have hs' := hs.map F
  rw [map_pow] at hs'
  apply moving_dvd_reflect (u.mapOs z) hi
  rw [map_pow, heq, heq]
  exact hs'.dvd_iff_dvd_left.mpr hh'

end DML.Ramification
