import BranchContacts
import RayPairOrder
import PullRayList
import RaySum

/-! At a step of degree larger than d, the pulled-back equation
cannot have d factors all tangent to the given branch. -/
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
    (u : c.C ⟶ b.C) [IsFinite u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {e : ℕ} (hlen : localLength u z = (e:ℕ∞))
    {s : (space K).Raw} {v : (space K).Rawˣ}
    (hs : RayAt (c.map z) s) (hpow : f.rawMap s = v.val * s^d)
    (hn : ∀ t, RayAt (c.map z) t → c.map.rawMap t z ≠ 0)
open IsDiscreteValuationRing

include hf hd h hz hc hlen hs hpow hn in
omit [IsFinite f] [IsDominant f] in
theorem low_ray_factor (hbig : d < e) {n : ℕ} (r : Fin n → (space K).Raw)
    (hr : ∀ i, RayAt (c.map z) (r i)) (a : (space K).Raw)
    (ha : Associated (f.rawMap a (c.map z)) (∏ i, r i (c.map z))) (he : n = d) :
    ∃ i, contactOrder c.map z (r i) ≤ contactOrder c.map z s := by
  classical
  have := c.smooth.smooth
  have := (c.map ≫ base K).isDomain_os z
  have := branch_dvr c.smooth z hz
  by_contra! hgt
  let j := (⟨0,by omega⟩ : Fin n)
  have hne : ¬ Associated (s (c.map z)) (r j (c.map z)) := by
    intro he'
    have heq := (addVal_eq_iff_associated _ _).mpr (he'.map (c.map.mapOs z))
    rw [order_value c.map z _ (hn _ hs),order_value c.map z _ (hn _ (hr j))] at heq
    exact (hgt j).ne (Nat.cast_injective (R := ℕ∞) heq)
  have hall (i : Fin n) : Associated (r i (c.map z)) (r j (c.map z)) := by
    by_contra hi
    have hm := ray_pair_order hc (hr i) (hr j) hi
    have hmem : s (c.map z) ∈ maximalIdeal ((space K).Os (c.map z)) :=
      mem_nonunits_iff.mpr (ray_prime hc hs).not_isUnit
    exact (lt_min (hgt i) (hgt j)).not_ge
      (order_min c.map z (hn _ hs) (hn _ (hr i)) (hn _ (hr j)) (hm.le hmem))
  have hp' : Associated (f.rawMap a (c.map z)) (r j (c.map z)^d) := by
    have eq := ha.trans (Associated.prod Finset.univ _ (fun _ => r j (c.map z)) (fun i _ => hall i))
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,he] at eq
    exact eq
  have hdvd := c.monomial_bound b f u h z hf hz hc (by omega : 0 < e) (by omega : 0 < d)
    hlen hpow hp' (ray_pair_order hc hs (hr j) hne)
  exact hbig.not_ge (Nat.le_of_dvd (by omega) hdvd)

end DML.ProjectivePlane
