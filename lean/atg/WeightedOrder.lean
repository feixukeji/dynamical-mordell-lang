import WeightedContact
import FrameOrder

/-! Express the transverse estimate using the order of the actual
point ideal. It applies to all layers of the same marked chain. -/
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
open OAI.NumberTheory.Transcendence.MixedTate

include hf hd hp hl

theorem MarkedWitness.order_bound (w : MarkedWitness f l d) {p : space K}
    (hz : p ∈ w.c.centres l.carrier 0)
    {r : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    (hord : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^r)
    (i : ℕ) (z : w.c.E i) (hz' : w.c.ν i z = p) :
    contactOrder (w.c.ν i) z w.s ≤ (d+1-r) * (localLength (w.c.ν i) z).toNat := by
  obtain ⟨hc,hfix,_,hsing,_⟩ := w.maximal p hz
  have hpl : p ∈ l.carrier := by obtain ⟨x,h,rfl⟩ := hz; exact h
  obtain ⟨m,hpm,hne⟩ := other_direction hc l hpl
  obtain ⟨t,ht,he⟩ := m.equation
  obtain ⟨a,ha,h⟩ := transverse_mod_line hf hp l m hne hl hc hpl hpm hsing
    w.regular ht w.equation he
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp h
  obtain ⟨σ,hσ,hσ'⟩ := exists_stalk_coefficient_retraction (base K) p hc
  let B : BoundaryFrame f l p d :=
    ⟨m,hne,hpl,hpm,w.s,t,w.regular,ht,w.equation,he,w.u.val p,a,b,w.u.isUnit.apply p,
      ha,congrFun w.power p,by rw [← hb,add_sub_cancel],σ,hσ'⟩
  have hmem : b ∈ maximalIdeal ((space K).Os p)^(r-1) :=
    (B.order_iff hd hc hfix hr hrd).mpr hord
  refine w.weighted_contact_bound hf hd (by omega : 0 < d+1-r) (by omega) hp l hl hz
    m hne hpm ht he ⟨a,ha,?_⟩ i z hz'
  rw [hb,show d-(d+1-r) = r-1 by omega]
  exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hmem

theorem MarkedWitness.degree_order_bound (w : MarkedWitness f l d)
    {r : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    (hord : ∀ p ∈ w.c.centres l.carrier 0,
      localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^r) (i : ℕ) :
    (w.c.deg (hyperplane K) i).toNat ≤
      (d+1-r) * ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat := by
  classical
  have hdg : w.c.deg (hyperplane K) i = (zeros ((w.c.ν i).rawMap w.s) : ℤ) :=
    degree_eq_zeros (w.c.base i) (dim_curve (w.c.curves i).smooth)
      (w.regular.pull (w.c.ν i)) (w.c.section_nonzero w.equation w.off i)
  rw [hdg,Int.toNat_natCast,Finset.mul_sum]
  change (∑ᶠ z, contactOrder (w.c.ν i) z w.s) ≤ _
  rw [finsum_eq_sum_of_support_subset (s := (w.low i).1.toFinset)]
  · apply Finset.sum_le_sum
    intro z hz
    have h : w.c.ν i z ∈ w.c.centres l.carrier 0 := by
      rw [← w.constant i]
      exact mem_image_of_mem _ ((w.low i).1.mem_toFinset.mp hz)
    exact w.order_bound hf hd hp l hl h hr hrd (hord _ h) i z rfl
  intro z hz
  apply (w.low i).1.mem_toFinset.mpr
  by_contra hn
  have hu := ((w.c.ν i).isUnit_rawMap w.s z).mpr
    (not_not.mp (mt (w.equation _).mp hn))
  change contactOrder (w.c.ν i) z w.s ≠ 0 at hz
  exact hz (by rw [contactOrder,(vanishing_eq_zero z).mpr hu]; rfl)

end DML.ProjectivePlane
