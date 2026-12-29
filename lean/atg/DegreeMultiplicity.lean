import AllTransverse

/-! The sum of multiplicities at the one or two boundary places
is at least the plane degree divided by the polarizing degree.
This estimate holds without discarding a finite prefix. -/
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
open OAI.NumberTheory.Transcendence.MixedTate DML.Extension

private theorem power_span {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {a b : R} (d : ℕ) (hd : 0 < d) (h : a ∣ b^d) :
    (Ideal.span {a} ⊔ Ideal.span {b})^d ≤ Ideal.span {a} := by
  rcases ValuationRing.dvd_total a b with hab|hba
  · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr hab)]
    exact Ideal.pow_le_self hd.ne'
  rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr hba),
    Ideal.span_singleton_pow]
  exact Ideal.span_singleton_le_span_singleton.mpr h

include hf hd hp hl

theorem MarkedWitness.contact_bound (w : MarkedWitness f l d) (i : ℕ) (z : w.c.E i)
    (hz : z ∈ w.c.places l.carrier i) :
    contactOrder (w.c.ν i) z w.s ≤ d * (localLength (w.c.ν i) z).toNat := by
  have hcent : w.c.ν i z ∈ w.c.centres l.carrier 0 := by
    rw [← w.constant i]
    exact mem_image_of_mem _ hz
  have hc := (w.maximal _ hcent).1
  have := (w.c.curves i).smooth.smooth
  have := (w.c.base i).isDomain_os z
  have := branch_dvr (w.c.curves i).smooth z (w.c.place_isClosed w.off l.closed _ z hz)
  obtain ⟨m,hmp,hne⟩ := other_direction hc l hz
  obtain ⟨t,ht,he⟩ := m.equation
  have hm := line_pair_germs l m hne hc hz hmp w.regular ht w.equation he
  let a := (w.c.ν i).rawMap w.s z
  let I := fibreIdeal (w.c.ν i) z
  have hI : I^d ≤ Ideal.span {a} := by
    unfold I fibreIdeal
    rw [hm,Ideal.map_sup,Ideal.map_span,Ideal.map_span,image_singleton,image_singleton]
    exact power_span d (by omega) (w.transverse hf hd hp l hl m hne ht he i z hz hmp)
  have hn := (reg_ne_zero_iff (w.regular.pull (w.c.ν i)) z).mp
    (w.c.section_nonzero w.equation w.off i)
  have ha : a ∈ I := Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr ((w.equation _).mpr hz))
  have h := dvr_cost_min I (Ideal.span {a}) hn ha (d := d) (hI.trans le_sup_right)
  rw [min_self] at h
  have hfin := w.c.local_finite_at_place w.regular w.equation w.off i z hz
  have h' : vanishing ((w.c.ν i).rawMap w.s) z ≤ (d:ℕ∞) * localLength (w.c.ν i) z := h
  have h'' := ENat.toNat_le_toNat h' (by rw [← ENat.natCast_toNat hfin,← Nat.cast_mul]; exact ENat.natCast_ne_top _)
  rw [ENat.toNat_mul,ENat.toNat_natCast] at h''
  exact h''

theorem MarkedWitness.degree_bound (w : MarkedWitness f l d) (i : ℕ) :
    (w.c.deg (hyperplane K) i).toNat ≤
      d * ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat := by
  classical
  have hdg : w.c.deg (hyperplane K) i = (zeros ((w.c.ν i).rawMap w.s) : ℤ) :=
    degree_eq_zeros (w.c.base i) (dim_curve (w.c.curves i).smooth)
      (w.regular.pull (w.c.ν i)) (w.c.section_nonzero w.equation w.off i)
  rw [hdg,Int.toNat_natCast,Finset.mul_sum]
  change (∑ᶠ z, contactOrder (w.c.ν i) z w.s) ≤ _
  rw [finsum_eq_sum_of_support_subset (s := (w.low i).1.toFinset)]
  · exact Finset.sum_le_sum fun z hz => w.contact_bound hf hd hp l hl i z
      ((w.low i).1.mem_toFinset.mp hz)
  intro z hz
  apply (w.low i).1.mem_toFinset.mpr
  by_contra hn
  have hu := ((w.c.ν i).isUnit_rawMap w.s z).mpr
    (not_not.mp (mt (w.equation _).mp hn))
  change contactOrder (w.c.ν i) z w.s ≠ 0 at hz
  exact hz (by rw [contactOrder,(vanishing_eq_zero z).mpr hu]; rfl)

end DML.ProjectivePlane
