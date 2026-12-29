import FullPlaceBound
import MovingResidueCycle

/-! A zero residue is precisely the strict alternative in the
comparison between contact and multiplicity. -/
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
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate
open IsDiscreteValuationRing

variable (w : OriginalMarked f l d) (B : MovingFrames w hl)

include hf hd hp hl in
theorem MovingFrames.strict_value (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i)
    (hdeg : 1 < w.c.deg (hyperplane K) i)
    (hzero : BranchValue (w.c.ν i) w.s (B.t (w.label hf hd hp hl i z hz)) d z 0) :
    contactOrder (w.c.ν i) z w.s < d * (localLength (w.c.ν i) z).toNat := by
  let p := w.label hf hd hp hl i z hz
  let c := w.c.curves i
  let t := B.t p
  have hcl := w.c.place_isClosed w.off l.closed i z hz
  have := c.smooth.smooth
  have := (c.map ≫ base K).isDomain_os z
  have := branch_dvr c.smooth z hcl
  have hs : c.map.rawMap w.s z ≠ 0 :=
    (ray_degree (w.c.prime i) c hdeg z ⟨w.regular,l,hz,w.equation⟩).1
  have ht : c.map.rawMap t z ≠ 0 :=
    (ray_degree (w.c.prime i) c hdeg z ⟨B.regular p,B.m p,B.incidence p,B.equation p⟩).1
  obtain ⟨r,σ,_,_,he,hr⟩ := hzero
  have hr' : r ∈ IsLocalRing.maximalIdeal (c.C.Os z) := by
    exact mem_nonunits_iff.mpr (fun h => (h.map σ).ne_zero hr)
  have hpos := (val_pow_mem r 1).mp (by rw [pow_one]; exact hr')
  have hv : addVal _ (c.map.rawMap w.s z) + 1 ≤ addVal _ ((c.map.rawMap t z)^d) := by
    rw [he,addVal_mul]
    exact add_le_add le_rfl (by simpa using hpos)
  rw [addVal_pow,nsmul_eq_mul] at hv
  change addVal _ (c.map.mapOs z (w.s (c.map z))) + 1 ≤
    (d:ℕ∞) * addVal _ (c.map.mapOs z (t (c.map z))) at hv
  rw [order_value _ _ _ hs,order_value _ _ _ ht] at hv
  have hstrict : contactOrder c.map z w.s < d * contactOrder c.map z t :=
    Nat.lt_of_succ_le (by exact_mod_cast hv)
  have hcontact := w.c.contact_pos w.regular w.equation w.off i hz
  have hpos' : 0 < contactOrder c.map z w.s := by
    change (0:ℤ) < (contactOrder c.map z w.s : ℤ) at hcontact
    exact_mod_cast hcontact
  have hmin := c.contact_minimum z hcl hs ht (B.local_germs p)
  change contactOrder c.map z w.s < d * (localLength c.map z).toNat
  rw [hmin]
  rcases le_total (contactOrder c.map z w.s) (contactOrder c.map z t) with h|h
  · rw [min_eq_left h]
    simpa using Nat.mul_lt_mul_of_pos_right hd hpos'
  rw [min_eq_right h]
  exact hstrict

end DML.ProjectivePlane
