import AdjacentContacts

/-! At equality in the point multiplicity bound, every transverse
line has exactly the point multiplicity as its contact order. -/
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
open OAI.NumberTheory.Transcendence.MixedTate DML.Extension IsDiscreteValuationRing

include hf hd hp hl in
theorem MarkedWitness.sharp (w : MarkedWitness f l d) (m : Line K)
    (hne : l.carrier ≠ m.carrier) {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ p, ¬ IsUnit (t p) ↔ p ∈ m.carrier)
    (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i)
    (hmp : w.c.ν i z ∈ m.carrier)
    (h : d * (localLength (w.c.ν i) z).toNat ≤ contactOrder (w.c.ν i) z w.s) :
    Associated ((w.c.ν i).rawMap w.s z) (((w.c.ν i).rawMap t z)^d) := by
  have hcent : w.c.ν i z ∈ w.c.centres l.carrier 0 := by
    rw [← w.constant i]
    exact mem_image_of_mem _ hz
  have hc := (w.maximal _ hcent).1
  have := (w.c.curves i).smooth.smooth
  have := (w.c.base i).isDomain_os z
  have := branch_dvr (w.c.curves i).smooth z (w.c.place_isClosed w.off l.closed _ z hz)
  have hm := line_pair_germs l m hne hc hz hmp w.regular ht w.equation he
  let a := (w.c.ν i).rawMap w.s z
  let b := (w.c.ν i).rawMap t z
  have hI : fibreIdeal (w.c.ν i) z = Ideal.span {a} ⊔ Ideal.span {b} := by
    unfold fibreIdeal
    rw [hm,Ideal.map_sup,Ideal.map_span,Ideal.map_span,image_singleton,image_singleton]
    rfl
  have hn := (reg_ne_zero_iff (w.regular.pull (w.c.ν i)) z).mp
    (w.c.section_nonzero w.equation w.off i)
  have hdiv : a ∣ b^d := w.transverse hf hd hp l hl m hne ht he i z hz hmp
  have hpos : 0 < contactOrder (w.c.ν i) z w.s := by
    have hh := w.c.contact_pos w.regular w.equation w.off i hz
    change (0:ℤ) < (contactOrder (w.c.ν i) z w.s : ℤ) at hh
    exact_mod_cast hh
  have heq (r : (space K).Raw)
      (hr : fibreIdeal (w.c.ν i) z = Ideal.span {(w.c.ν i).rawMap r z}) :
      (localLength (w.c.ν i) z).toNat = contactOrder (w.c.ν i) z r := by
    exact congrArg (fun J : Ideal ((w.c.E i).Os z) =>
      (Module.length ((w.c.E i).Os z) (((w.c.E i).Os z) ⧸ J)).toNat) hr
  rcases ValuationRing.dvd_total a b with hab|hba
  · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr hab)] at hI
    rw [heq w.s hI] at h
    exact ((show 1 * contactOrder (w.c.ν i) z w.s < d * contactOrder (w.c.ν i) z w.s from
      Nat.mul_lt_mul_of_pos_right hd hpos).not_ge (by simpa using h)).elim
  rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr hba)] at hI
  rw [heq t hI] at h
  have hnb : b ≠ 0 := fun e => hn (by
    obtain ⟨c,hc'⟩ := hba
    change a = 0
    rw [hc',e,zero_mul])
  apply associated_of_dvd_dvd hdiv
  rw [← addVal_le_iff_dvd,addVal_pow,nsmul_eq_mul]
  unfold a b
  simp only [Scheme.Hom.rawMap_apply]
  rw [order_value _ _ t hnb,order_value _ _ w.s hn]
  exact_mod_cast h

end DML.ProjectivePlane
