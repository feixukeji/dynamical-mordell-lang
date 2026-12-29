import MovingWeightedChain
import MovingResidueBound

/-! A full point on a curve having only one place at infinity
cannot carry a step of degree larger than the polarizing degree. -/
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
variable (w : OriginalMarked f l d)

include hf hd hp hl in
theorem MovingFrames.full_single_place (i : ℕ) (z : w.c.E (i+1))
    (hz : z ∈ w.c.places l.carrier (i+1))
    (honly : w.c.places l.carrier (i+1) = {z})
    (hdeg : 1 < w.c.deg (hyperplane K) (i+1))
    (hlen : localLength (w.c.step i) z = (coverDegree (w.c.step i) : ℕ∞))
    (hfull : localIdeal f (w.c.ν (i+1) z) 1 ≤ maximalIdeal ((space K).Os (w.c.ν (i+1) z))^d) :
    coverDegree (w.c.step i) ≤ d := by
  let B := movingFrames hf hd hp l hl w
  by_contra! hbig
  let p := w.label hf hd hp hl (i+1) z hz
  have hpc := p.property.2.1
  have hzc := w.c.place_isClosed w.off l.closed _ z hz
  let c := w.c
  have := (c.curves (i+1)).smooth.smooth
  have := (c.base (i+1)).isDomain_os z
  have := branch_dvr (c.curves (i+1)).smooth z hzc
  have hr : RayAt (c.ν (i+1) z) w.s := ⟨w.regular,l,hz,w.equation⟩
  have ht : RayAt (c.ν (i+1) z) (B.t p) := ⟨B.regular p,B.m p,B.incidence p,B.equation p⟩
  have hn (t : (space K).Raw) (h : RayAt (c.ν (i+1) z) t) : (c.ν (i+1)).rawMap t z ≠ 0 := (ray_degree (c.prime (i+1)) (c.curves (i+1)) hdeg z (t := t) h).1
  have hom := B.local_formula p d (by omega) le_rfl hfull
  have hform : ∃ a : (space K).Os (c.ν (i+1) z), IsUnit a ∧
      f.rawMap (B.t (labelStep hl p)) (c.ν (i+1) z) - a*(B.t p (c.ν (i+1) z))^d ∈
        Ideal.span {w.s (c.ν (i+1) z)} * maximalIdeal ((space K).Os (c.ν (i+1) z))^(d-1) :=
    hom
  have hbig' : d < coverDegree (c.step i) := hbig
  have h := (c.curves (i+1)).large_moving_weighted (c.curves i) f (c.step i) (c.comm i) z hf
    hzc hpc (by omega : 0 < coverDegree (c.step i)) (by decide : 0 < 1) (by omega : 1 ≤ d)
    hlen (B.boundary_power _) hform (hn _ hr) hbig (B.local_germs p)
  have hdiv : (c.ν (i+1)).rawMap w.s z ∣ (c.ν (i+1)).rawMap (B.t p) z := by
    simpa only [pow_one] using h.1
  have hna : ¬ Associated (w.s (c.ν (i+1) z)) (B.t p (c.ν (i+1) z)) := by
    intro h
    exact (B.local_gcd p).2 h.dvd
  obtain ⟨t,r,htr,he,hmem⟩ := ray_cancellation (c.curves (i+1)) z hzc hpc hr ht hna hdiv
  have hpos := (val_pow_mem r 1).mp (by simpa using hmem)
  have hv : addVal _ ((c.ν (i+1)).rawMap w.s z) + 1 ≤
      addVal _ ((c.ν (i+1)).rawMap t z) := by
    rw [he,addVal_mul]
    exact add_le_add le_rfl (by simpa using hpos)
  change addVal _ ((c.ν (i+1)).mapOs z (w.s (c.ν (i+1) z))) + 1 ≤
    addVal _ ((c.ν (i+1)).mapOs z (t (c.ν (i+1) z))) at hv
  rw [order_value _ _ _ (hn _ hr),order_value _ _ _ (hn _ htr)] at hv
  have hv' : contactOrder (c.ν (i+1)) z w.s <
      contactOrder (c.ν (i+1)) z t := Nat.lt_of_succ_le (by exact_mod_cast hv)
  have heq := (c.curves (i+1)).contact_single z w.regular (hn _ hr) w.equation honly
  have hle := (ray_degree (c.prime (i+1)) (c.curves (i+1)) hdeg z htr).2
  exact hv'.not_ge (hle.trans_eq heq.symm)

end DML.ProjectivePlane
