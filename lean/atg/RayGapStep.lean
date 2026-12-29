import RayExcess
import FlatCurveTarget

/-! Bound the transverse contact on a target branch by the largest
contact excess over the boundary on the source branch. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

variable {x y : space K} (c : CurveModel (base K) x) (b : CurveModel (base K) y)
    (u : c.C ⟶ b.C) [IsFinite u] [IsDominant u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {e : ℕ} (hlen : localLength u z = (e:ℕ∞))
    {s : (space K).Raw} {v : (space K).Rawˣ}
    (hs : RayAt (c.map z) s) (hpow : f.rawMap s = v.val * s^d)
    (hn : ∀ t, RayAt (c.map z) t → c.map.rawMap t z ≠ 0)

include hf hd hp h hz hc hlen hs hpow hn in
theorem ray_gap_step (hpen : Pencil f (c.map z) d)
    {B : ℕ} (hB : ∀ r, RayAt (c.map z) r →
      contactOrder c.map z r ≤ contactOrder c.map z s + B)
    {t : (space K).Raw} (ht : RayAt (c.map z) t) :
    e * (contactOrder b.map (u z) t - contactOrder b.map (u z) s) ≤ d * B ∧
      (d < e → e * (contactOrder b.map (u z) t - contactOrder b.map (u z) s) ≤
        (d-1)*B) := by
  classical
  have := c.smooth.smooth
  have := (c.map ≫ base K).isDomain_os z
  have := branch_dvr c.smooth z hz
  have := flat_curve_target b.smooth u
  obtain ⟨n,r,hnd,hr,ha⟩ := ray_factor_list hf hd hp hc hpen ht
  have hn' : c.map.rawMap (f.rawMap t) z ≠ 0 := by
    have hh := ha.map (c.map.mapOs z)
    rw [map_prod] at hh
    exact hh.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hn _ (hr i)))
  have heq := order_prod c.map z r hn' (fun i => hn _ (hr i)) ha
  rw [contact_pull c.map z b.map f u h,hlen,ENat.toNat_natCast] at heq
  have ht' := contact_pull c.map z b.map f u h s
  rw [hlen,ENat.toNat_natCast] at ht'
  have hbase : e * contactOrder b.map (u z) s = d * contactOrder c.map z s := by
    rw [← ht',contactOrder,hpow,map_mul,map_pow,unit_vanishing _ _ _ ((v.isUnit.map _).apply z),
      power_vanishing _ _ (hn _ hs),ENat.toNat_mul,ENat.toNat_natCast,contactOrder]
  rw [Nat.mul_sub,heq,hbase]
  constructor
  · have hle := ray_sum_weak hnd (fun i => contactOrder c.map z (r i)) (fun i => hB _ (hr i))
    omega
  intro hbig
  have hle := ray_sum (by omega : 0 < d) hnd (fun i => contactOrder c.map z (r i))
    (fun i => hB _ (hr i)) (low_ray_factor hf hd c b u h z hz hc hlen hs hpow hn hbig r hr t ha)
  omega

end DML.ProjectivePlane
