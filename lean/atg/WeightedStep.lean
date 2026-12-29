import ResidueCycle
import WeightedTransfer

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

set_option backward.isDefEq.respectTransparency false in
theorem weighted_dvd_of_large {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (hf : f ≫ base K = base K)
    {x y : space K} (c : CurveModel (base K) x) (b : CurveModel (base K) y)
    (u : c.C ⟶ b.C) [IsFinite u] [IsDominant u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {e : ℕ} (hlen : localLength u z = (e : ℕ∞)) (hbig : d < e)
    {s a : (space K).Raw} {v : (space K).Rawˣ}
    (hpow : f.rawMap s = v.val * s^d)
    (ht : ∃ w : (space K).Os (c.map z), IsUnit w ∧
      f.rawMap a (c.map z) - w * (a (c.map z))^d ∈
        Ideal.span {s (c.map z)} * maximalIdeal ((space K).Os (c.map z))^(d-q))
    (hm : maximalIdeal ((space K).Os (c.map z)) =
      Ideal.span {s (c.map z)} ⊔ Ideal.span {a (c.map z)}) :
    c.map.rawMap s z ∣ (c.map.rawMap a z)^q := by
  classical
  by_contra hn
  have hh := c.tangent_bound b f u h z hf hz hc (by omega : 0 < e)
    (by omega : 0 < d) hlen hpow hq hqd ht hn hm
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega : 0 < d) hh)) hbig

set_option backward.isDefEq.respectTransparency false in
theorem weighted_step {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (hf : f ≫ base K = base K)
    {x y : space K} (c : CurveModel (base K) x) (b : CurveModel (base K) y)
    (u : c.C ⟶ b.C) [IsFinite u] [IsDominant u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {e : ℕ} (hlen : localLength u z = (e : ℕ∞)) (hbig : d < e)
    {s a : (space K).Raw} {v : (space K).Rawˣ}
    (hpow : f.rawMap s = v.val * s^d)
    (w : (space K).Os (c.map z)) (hw : IsUnit w)
    (hwa : f.rawMap a (c.map z) - w * (a (c.map z))^d ∈
      Ideal.span {s (c.map z)} * maximalIdeal ((space K).Os (c.map z))^(d-q))
    (hm : maximalIdeal ((space K).Os (c.map z)) =
      Ideal.span {s (c.map z)} ⊔ Ideal.span {a (c.map z)}) :
    b.map.rawMap s (u z) ∣ (b.map.rawMap a (u z))^q := by
  exact weighted_dvd_target c b u h z hz hq hqd hpow w hwa hm
    (weighted_dvd_of_large hq hqd hf c b u h z hz hc hlen hbig hpow ⟨w,hw,hwa⟩ hm)

end DML.ProjectivePlane
