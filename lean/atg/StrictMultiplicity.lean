import SharpContact
import PlaneStrictAlternatives

/-! Every persistent centre has arbitrarily late branches where
the quantitative multiplicity estimate is strict. -/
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

theorem MarkedWitness.strict_multiplicity (w : MarkedWitness f l d)
    {p : space K} (hz : p ∈ w.c.centres l.carrier 0) :
    ∃ᶠ i in atTop, ∃ z : w.c.E i, w.c.ν i z = p ∧
      contactOrder (w.c.ν i) z w.s < d * (localLength (w.c.ν i) z).toNat := by
  have hc := (w.maximal _ hz).1
  have hfix := (w.maximal _ hz).2.1
  have hpl : p ∈ l.carrier := by obtain ⟨x,hx,rfl⟩ := hz; exact hx
  obtain ⟨m,hpm,hne⟩ := other_direction hc l hpl
  obtain ⟨t,ht,he⟩ := m.equation
  obtain ⟨N,hN⟩ := w.c.place_lengths l.closed hl w.low w.off
  have hlarge := w.c.step_large hf (ample K) (by omega : 0 < d) hp w.grows
  intro hno
  obtain ⟨i,hbig,hi,h₁,h₂⟩ := (hlarge.and_eventually ((eventually_ge_atTop N).and
    (hno.and ((tendsto_add_atTop_nat 1).eventually hno)))).exists
  have hp' : p ∈ w.c.centres l.carrier (i+1) := by rwa [w.constant _]
  obtain ⟨z,hz',hzp⟩ := hp'
  have hlen : localLength (w.c.step i) z = (coverDegree (w.c.step i):ℕ∞) := by
    simpa only [NormalizedChain.down,Nat.add_zero,Category.comp_id] using hN i hi 1 z hz'
  have hup : w.c.ν i (w.c.step i z) = p := by
    rw [← Scheme.Hom.comp_apply,w.c.comm,Scheme.Hom.comp_apply,hzp,hfix]
  have hsrc := w.sharp hf hd hp l hl m hne ht he (i+1) z hz' (hzp.symm ▸ hpm)
    (le_of_not_gt fun h => h₂ ⟨z,hzp,h⟩)
  have htgt := w.sharp hf hd hp l hl m hne ht he i (w.c.step i z)
    (show w.c.ν i (w.c.step i z) ∈ l.carrier from hup.symm ▸ hpl) (hup.symm ▸ hpm)
    (le_of_not_gt fun h => h₁ ⟨_,hup,h⟩)
  have hdvd := w.adjacent hf hd hp l hl m hne ht he i z hz' (hzp.symm ▸ hpm) hlen hsrc htgt
  exact hbig.not_ge (Nat.le_of_dvd (by omega) hdvd)

theorem MarkedWitness.degree_strict (w : MarkedWitness f l d) :
    ∃ᶠ i in atTop,
    (w.c.deg (hyperplane K) i).toNat <
      d * ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat := by
  classical
  obtain ⟨p,hp'⟩ := w.nonempty
  have hpl : p ∈ l.carrier := by obtain ⟨x,hx,rfl⟩ := hp'; exact hx
  apply (w.strict_multiplicity hf hd hp l hl hp').mono
  rintro i ⟨b,hb,hb'⟩
  have hdg : w.c.deg (hyperplane K) i = (zeros ((w.c.ν i).rawMap w.s) : ℤ) :=
    degree_eq_zeros (w.c.base i) (dim_curve (w.c.curves i).smooth)
      (w.regular.pull (w.c.ν i)) (w.c.section_nonzero w.equation w.off i)
  rw [hdg,Int.toNat_natCast,Finset.mul_sum]
  change (∑ᶠ z, contactOrder (w.c.ν i) z w.s) < _
  rw [finsum_eq_sum_of_support_subset (s := (w.low i).1.toFinset)]
  · apply Finset.sum_lt_sum
    · exact fun z hz => w.contact_bound hf hd hp l hl i z ((w.low i).1.mem_toFinset.mp hz)
    exact ⟨b,(w.low i).1.mem_toFinset.mpr
      (show w.c.ν i b ∈ l.carrier from hb.symm ▸ hpl),hb'⟩
  intro z hz
  apply (w.low i).1.mem_toFinset.mpr
  by_contra hn
  have hu := ((w.c.ν i).isUnit_rawMap w.s z).mpr
    (not_not.mp (mt (w.equation _).mp hn))
  change contactOrder (w.c.ν i) z w.s ≠ 0 at hz
  exact hz (by rw [contactOrder,(vanishing_eq_zero z).mpr hu]; rfl)

end DML.ProjectivePlane
