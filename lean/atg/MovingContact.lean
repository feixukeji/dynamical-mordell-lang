import ContactMinimum

/-! The contact estimates use only the two local identities
at the source point. The boundary equation may change at the target. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing IsDiscreteValuationRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
    {x y : X} (c : CurveModel π x) (b : CurveModel π y) (f : X ⟶ X)
    (u : c.C ⟶ b.C) [IsFinite u] [IsDominant u] (h : u ≫ b.map = c.map ≫ f)

include h in
theorem CurveModel.moving_contact [IsProjective π] (hf : f ≫ π = π) (z : c.C)
    (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {e d : ℕ} (hd : 0 < d) (hlen : localLength u z = (e:ℕ∞))
    {s s' t : X.Raw} (hs : Associated (f.rawMap s' (c.map z)) (s (c.map z)^d))
    (ht : ∃ a : X.Os (c.map z), IsUnit a ∧ f.rawMap t (c.map z) - a * t (c.map z)^d ∈
      Ideal.span {s (c.map z)})
    (hn : c.map.rawMap s z ≠ 0)
    (hnt : c.map.rawMap t z ≠ 0) (hnt' : b.map.rawMap t (u z) ≠ 0)
    (hbig : d < e)
    (hm : maximalIdeal (X.Os (c.map z)) =
      Ideal.span {s (c.map z)} ⊔ Ideal.span {t (c.map z)}) :
    contactOrder c.map z s ≤ d * contactOrder c.map z t ∧
    contactOrder c.map z s ≤ e * contactOrder b.map (u z) t ∧
    (contactOrder c.map z s < d * contactOrder c.map z t ∨
      contactOrder c.map z s < e * contactOrder b.map (u z) t) := by
  have := c.smooth.smooth
  have := (c.map ≫ π).isDomain_os z
  have := branch_dvr c.smooth z hz
  have := flat_curve_target b.smooth u
  obtain ⟨hx,hy,hn'⟩ := c.large_moving b f u h z hf hz hc (by omega) hd hlen hs ht hn hbig hm
  have hu : Function.Injective (u.mapOs z) := by
    intro a b' he
    apply ((b.C).toFn_injective (u z))
    apply u.mapFn.injective
    rw [u.mapFn_toFn, u.mapFn_toFn, he]
  have hr : u.mapOs z (b.map.rawMap t (u z)) = c.map.rawMap (f.rawMap t) z := by
    have e := congrArg (fun g => Scheme.Hom.rawMap g t) h
    rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f] at e
    exact congrFun e z
  have hnt'' : c.map.rawMap (f.rawMap t) z ≠ 0 := hr ▸ ((map_ne_zero_iff _ hu).mpr hnt')
  have h₁ : addVal _ (c.map.rawMap s z) = (contactOrder c.map z s : ℕ∞) :=
    order_value _ _ _ hn
  have h₂ : addVal _ ((c.map.rawMap t z)^d) = ((d*contactOrder c.map z t:ℕ):ℕ∞) := by
    rw [addVal_pow,nsmul_eq_mul,show addVal _ (c.map.rawMap t z) = (contactOrder c.map z t : ℕ∞)
      from order_value _ _ _ hnt,Nat.cast_mul]
  have h₃ : addVal _ (u.mapOs z (b.map.rawMap t (u z))) =
      ((e*contactOrder b.map (u z) t:ℕ):ℕ∞) := by
    rw [hr,show addVal _ (c.map.rawMap (f.rawMap t) z) =
      (contactOrder c.map z (f.rawMap t):ℕ∞) from order_value _ _ _ hnt'',
      contact_pull c.map z b.map f u h,hlen,ENat.toNat_natCast]
  have ha := addVal_le_iff_dvd.mpr hx
  have hb := addVal_le_iff_dvd.mpr hy
  rw [h₁,h₂] at ha
  rw [h₁,h₃] at hb
  refine ⟨by exact_mod_cast ha,by exact_mod_cast hb,?_⟩
  by_contra! hh
  apply hn'
  · rw [← addVal_eq_iff_associated,h₁,h₂]
    exact le_antisymm ha (by exact_mod_cast hh.1)
  rw [← addVal_eq_iff_associated,h₃,h₁]
  exact le_antisymm (by exact_mod_cast hh.2) hb

end DML.Ramification
