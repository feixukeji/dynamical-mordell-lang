import WeightedStep
import AllTransverse
import DegreeMultiplicity

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

theorem MarkedWitness.weighted_transverse {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d q : ℕ} (hd : 1 < d) (hq : 0 < q) (hqd : q ≤ d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : MarkedWitness f l d) {p : space K} (hp0 : p ∈ w.c.centres l.carrier 0)
    (m : Line K) (hne : l.carrier ≠ m.carrier) (hmp : p ∈ m.carrier)
    {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier)
    (herr : ∃ a : (space K).Os p, IsUnit a ∧ f.rawMap t p - a * (t p)^d ∈
      Ideal.span {w.s p} * maximalIdeal ((space K).Os p)^(d-q)) :
    ∀ i : ℕ, ∀ z : w.c.E i, w.c.ν i z = p →
      (w.c.ν i).rawMap w.s z ∣ ((w.c.ν i).rawMap t z)^q := by
  classical
  intro i
  let c := w.c
  let P (j : ℕ) := ∀ z : c.E j, c.ν j z = p →
    (c.ν j).rawMap w.s z ∣ ((c.ν j).rawMap t z)^q
  have hsing := (w.maximal p hp0).2.2.2.1
  have hc := (w.maximal p hp0).1
  have hpl : p ∈ l.carrier := by
    obtain ⟨v,hv,heq⟩ := hp0
    rw [← heq]
    exact hv
  obtain ⟨a,ha,ha'⟩ := herr
  have step (j : ℕ) (h : P (j+1)) : P j := by
    intro z hz
    have hpz : z ∈ c.places l.carrier j := by
      change c.ν j z ∈ l.carrier
      rw [hz]
      exact hpl
    obtain ⟨b,hb,heb⟩ := (c.places_image hl j).ge hpz
    have hbp : c.ν (j+1) b = p := by
      apply hsing.le
      change f (c.ν (j+1) b) = p
      rw [← Scheme.Hom.comp_apply, ← c.comm, Scheme.Hom.comp_apply, heb, hz]
    have hm : maximalIdeal ((space K).Os (c.ν (j+1) b)) =
        Ideal.span {w.s (c.ν (j+1) b)} ⊔ Ideal.span {t (c.ν (j+1) b)} := by
      rw [hbp]
      exact line_pair_germs l m hne hc hpl hmp w.regular ht w.equation he
    have herr' : ∃ a : (space K).Os (c.ν (j+1) b), IsUnit a ∧
        f.rawMap t (c.ν (j+1) b) - a * (t (c.ν (j+1) b))^d ∈
          Ideal.span {w.s (c.ν (j+1) b)} * maximalIdeal ((space K).Os (c.ν (j+1) b))^(d-q) := by
      rw [hbp]
      exact ⟨a,ha,ha'⟩
    obtain ⟨aa,_,haa'⟩ := herr'
    have hh := weighted_dvd_target (s := w.s) (a := t) (c.curves _) (c.curves _) (c.step j) (c.comm j) b
      (c.place_isClosed w.off l.closed _ b hb) hq hqd w.power aa haa' hm (h b hbp)
    rw [← heb]
    exact hh
  obtain ⟨N,hN⟩ := c.place_lengths l.closed hl w.low w.off
  obtain ⟨j,hbig,hj,hi⟩ := ((c.step_large hf (ample K) (by omega : 0 < d) hp w.grows).and_eventually
    ((eventually_ge_atTop N).and (eventually_ge_atTop i))).exists
  have htop : P (j+1) := by
    intro z hz
    have hzp : z ∈ c.places l.carrier (j+1) := by
      change c.ν (j+1) z ∈ l.carrier
      rw [hz]
      exact hpl
    have hlen : localLength (c.step j) z = (coverDegree (c.step j):ℕ∞) := by
      simpa only [NormalizedChain.down, Nat.add_zero, Category.comp_id] using hN j hj 1 z hzp
    have hm : maximalIdeal ((space K).Os (c.ν (j+1) z)) =
        Ideal.span {w.s (c.ν (j+1) z)} ⊔ Ideal.span {t (c.ν (j+1) z)} := by
      rw [hz]
      exact line_pair_germs l m hne hc hpl hmp w.regular ht w.equation he
    apply weighted_dvd_of_large hq hqd hf (c.curves _) (c.curves _) (c.step j) (c.comm j)
      z (c.place_isClosed w.off l.closed _ z hzp) (by change IsClosed {c.ν (j+1) z}; rwa [hz])
      hlen hbig w.power
    · change ∃ a : (space K).Os (c.ν (j+1) z), IsUnit a ∧ _
      rw [hz]
      exact ⟨a,ha,ha'⟩
    · exact hm
  have hbase : P i := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i ≤ j+1 by omega)
    rw [hk] at htop
    exact (show ∀ k, P (i+k) → P i from by
      intro r
      induction r with
      | zero => exact id
      | succ r ih => exact fun hh => ih (step _ hh)) k htop
  exact hbase

private theorem weighted_contact_span {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {a b : R} (q : ℕ) (hq : 0 < q) (h : a ∣ b^q) :
    (Ideal.span {a} ⊔ Ideal.span {b})^q ≤ Ideal.span {a} := by
  rcases ValuationRing.dvd_total a b with hab|hba
  · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr hab)]
    exact Ideal.pow_le_self hq.ne'
  rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr hba),
    Ideal.span_singleton_pow]
  exact Ideal.span_singleton_le_span_singleton.mpr h

theorem MarkedWitness.weighted_contact_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d q : ℕ} (hd : 1 < d) (hq : 0 < q) (hqd : q ≤ d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : MarkedWitness f l d) {p : space K} (hp0 : p ∈ w.c.centres l.carrier 0)
    (m : Line K) (hne : l.carrier ≠ m.carrier) (hmp : p ∈ m.carrier)
    {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier)
    (herr : ∃ a : (space K).Os p, IsUnit a ∧ f.rawMap t p - a * (t p)^d ∈
      Ideal.span {w.s p} * maximalIdeal ((space K).Os p)^(d-q))
    (i : ℕ) (z : w.c.E i) (hz : w.c.ν i z = p) :
    contactOrder (w.c.ν i) z w.s ≤ q * (localLength (w.c.ν i) z).toNat := by
  classical
  have hcent : w.c.ν i z ∈ w.c.centres l.carrier 0 := hz.symm ▸ hp0
  have hc := (w.maximal _ hcent).1
  have hpl : p ∈ l.carrier := by
    obtain ⟨v,hv,heq⟩ := hp0
    exact heq ▸ hv
  have hzp : z ∈ w.c.places l.carrier i := by
    change w.c.ν i z ∈ l.carrier
    rwa [hz]
  have htm : w.c.ν i z ∈ m.carrier := hz.symm ▸ hmp
  have := (w.c.curves i).smooth.smooth
  have := (w.c.base i).isDomain_os z
  have := branch_dvr (w.c.curves i).smooth z (w.c.place_isClosed w.off l.closed _ z hzp)
  have hdiv := w.weighted_transverse hf hd hq hqd hp l hl hp0 m hne hmp ht he herr i z hz
  have hm := line_pair_germs l m hne hc (hz.symm ▸ hpl) htm w.regular ht w.equation he
  let a := (w.c.ν i).rawMap w.s z
  let I := fibreIdeal (w.c.ν i) z
  have hI : I^q ≤ Ideal.span {a} := by
    unfold I fibreIdeal
    rw [hm, Ideal.map_sup, Ideal.map_span, Ideal.map_span, image_singleton, image_singleton]
    exact weighted_contact_span q hq hdiv
  have hn := (reg_ne_zero_iff (w.regular.pull (w.c.ν i)) z).mp
    (w.c.section_nonzero w.equation w.off i)
  have ha : a ∈ I := Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr ((w.equation _).mpr hzp))
  have hh := dvr_cost_min I (Ideal.span {a}) hn ha (d := q) (hI.trans le_sup_right)
  rw [min_self] at hh
  have hfin := w.c.local_finite_at_place w.regular w.equation w.off i z hzp
  have hh' : vanishing ((w.c.ν i).rawMap w.s) z ≤ (q:ℕ∞) * localLength (w.c.ν i) z := hh
  have hh'' := ENat.toNat_le_toNat hh' (by
    rw [← ENat.natCast_toNat hfin, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _)
  simpa only [ENat.toNat_mul, ENat.toNat_natCast, contactOrder] using hh''

end DML.ProjectivePlane
