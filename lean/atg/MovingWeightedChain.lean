import MovingWeighted
import MovingFrames
import WeightedOrder

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem MovingFrames.weighted_transverse {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d r : ℕ} (hd : 1 < d) (hr : 0 < r) (hrd : r ≤ d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : OriginalMarked f l d) (B : MovingFrames w hl)
    (hord : ∀ p : BoundaryLabel f l,
      localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^r) :
    ∀ i : ℕ, ∀ (p : BoundaryLabel f l) (z : w.c.E i), w.c.ν i z = p.val →
      (w.c.ν i).rawMap w.s z ∣ ((w.c.ν i).rawMap (B.t p) z)^(d+1-r) := by
  classical
  let q := d+1-r
  have hq : 0 < q := by dsimp [q]; omega
  have hqd : q ≤ d := by dsimp [q]; omega
  let c := w.c
  have hs (p : BoundaryLabel f l) :
      Associated (f.rawMap w.s p.val) ((w.s p.val)^d) := by
    rw [w.power]
    change Associated (w.u.val p.val * (w.s p.val)^d) _
    rw [mul_comm]
    exact associated_mul_unit_left _ _ (w.u.isUnit.apply _)
  have ht (p : BoundaryLabel f l) :
      ∃ a : (space K).Os p.val, IsUnit a ∧
        f.rawMap (B.t (labelStep hl p)) p.val - a * (B.t p p.val)^d ∈
          Ideal.span {w.s p.val} * maximalIdeal ((space K).Os p.val)^(d-q) := by
    refine ⟨B.a p, B.unitA p, ?_⟩
    rw [B.pullT, add_sub_cancel_left, show d-q = r-1 by dsimp [q]; omega]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (B.order p r hr hrd (hord p))
  let P (j : ℕ) := ∀ (p : BoundaryLabel f l) (z : c.E j), c.ν j z = p.val →
    (c.ν j).rawMap w.s z ∣ ((c.ν j).rawMap (B.t p) z)^q
  have step (j : ℕ) (hj : P (j+1)) : P j := by
    intro p z hz
    have hzp : z ∈ c.places l.carrier j := by
      change c.ν j z ∈ l.carrier
      rw [hz]
      exact p.property.1
    obtain ⟨z',hz',heq⟩ := (c.places_image hl j).ge hzp
    let p' : BoundaryLabel f l :=
      ⟨c.ν (j+1) z', hz', (w.exceptional hf hd hp l hl _ _ hz').1⟩
    have hstep : labelStep hl p' = p := by
      apply Subtype.ext
      change f (c.ν (j+1) z') = p.val
      rw [← Scheme.Hom.comp_apply, ← c.comm, Scheme.Hom.comp_apply, heq, hz]
    have hpt : c.ν (j+1) z' = p'.val := rfl
    have h := CurveModel.weighted_moving_target (c.curves _) (c.curves _) f (c.step j)
      (c.comm j) z' hf (c.place_isClosed w.off l.closed _ z' hz') hq hqd
      (hs p') (ht p') (line_pair_germs l (B.m p') (B.different p')
        p'.property.2.1 p'.property.1 (B.incidence p') w.regular (B.regular p') w.equation (B.equation p'))
      (hj p' z' hpt)
    rw [hstep, heq] at h
    exact h
  obtain ⟨N,hN⟩ := c.place_lengths l.closed hl w.low w.off
  intro i
  obtain ⟨j,hbig,hj,hji⟩ := ((c.step_large hf (ample K) (by omega : 0 < d) hp w.grows).and_eventually
    ((eventually_ge_atTop N).and (eventually_ge_atTop i))).exists
  have htop : P (j+1) := by
    intro p z hz
    have hzp : z ∈ c.places l.carrier (j+1) := by
      change c.ν (j+1) z ∈ l.carrier
      rw [hz]
      exact p.property.1
    have hlen : localLength (c.step j) z = (coverDegree (c.step j) : ℕ∞) := by
      simpa only [NormalizedChain.down, Nat.add_zero, Category.comp_id] using hN j hj 1 z hzp
    have hnc : (c.curves (j+1)).map.rawMap w.s z ≠ 0 :=
      (reg_ne_zero_iff (w.regular.pull (c.ν (j+1))) z).mp
        (c.section_nonzero w.equation w.off _)
    have hm : maximalIdeal ((space K).Os (c.ν (j+1) z)) =
        Ideal.span {w.s (c.ν (j+1) z)} ⊔ Ideal.span {B.t p (c.ν (j+1) z)} := by
      rw [hz]
      exact line_pair_germs l (B.m p) (B.different p) p.property.2.1 p.property.1
        (B.incidence p) w.regular (B.regular p) w.equation (B.equation p)
    have hsa : Associated (f.rawMap w.s (c.ν (j+1) z)) ((w.s (c.ν (j+1) z))^d) := by
      rw [hz]
      exact hs p
    have hta : ∃ a : (space K).Os (c.ν (j+1) z), IsUnit a ∧
        f.rawMap (B.t (labelStep hl p)) (c.ν (j+1) z) - a * (B.t p (c.ν (j+1) z))^d ∈
          Ideal.span {w.s (c.ν (j+1) z)} * maximalIdeal ((space K).Os (c.ν (j+1) z))^(d-q) := by
      rw [hz]
      exact ht p
    have hh := CurveModel.large_moving_weighted (s := w.s) (s' := w.s)
      (t := B.t p) (t' := B.t (labelStep hl p)) (c.curves _) (c.curves _) f (c.step j)
      (c.comm j) z hf (c.place_isClosed w.off l.closed _ z hzp)
      (by change IsClosed {c.ν (j+1) z}; rw [hz]; exact p.property.2.1)
      (by have := hbig; omega : 0 < coverDegree (c.step j)) hq hqd hlen
      hsa hta hnc hbig hm
    exact hh.1
  have hbase : P i := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i ≤ j+1 by omega)
    rw [hk] at htop
    exact (show ∀ k, P (i+k) → P i from by
      intro n
      induction n with
      | zero => exact id
      | succ n ih => exact fun hh => ih (step _ hh)) k htop
  exact hbase

private theorem frame_contact_span {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {a b : R} (q : ℕ) (hq : 0 < q) (h : a ∣ b^q) :
    (Ideal.span {a} ⊔ Ideal.span {b})^q ≤ Ideal.span {a} := by
  rcases ValuationRing.dvd_total a b with hab|hba
  · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr hab)]
    exact Ideal.pow_le_self hq.ne'
  rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr hba),
    Ideal.span_singleton_pow]
  exact Ideal.span_singleton_le_span_singleton.mpr h

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem MovingFrames.weighted_contact {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d r : ℕ} (hd : 1 < d) (hr : 0 < r) (hrd : r ≤ d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : OriginalMarked f l d) (B : MovingFrames w hl)
    (hord : ∀ p : BoundaryLabel f l,
      localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^r)
    (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i) :
    contactOrder (w.c.ν i) z w.s ≤ (d+1-r) * (localLength (w.c.ν i) z).toNat := by
  classical
  let p := w.label hf hd hp hl i z hz
  have hzp : w.c.ν i z = p.val := rfl
  have hdiv := B.weighted_transverse hf hd hr hrd hp l hl w hord i p z hzp
  have hc := p.property.2.1
  have := (w.c.curves i).smooth.smooth
  have := (w.c.base i).isDomain_os z
  have := branch_dvr (w.c.curves i).smooth z (w.closed_branch l i z hz)
  have hm : maximalIdeal ((space K).Os (w.c.ν i z)) =
      Ideal.span {w.s (w.c.ν i z)} ⊔ Ideal.span {B.t p (w.c.ν i z)} := by
    rw [hzp]
    exact line_pair_germs l (B.m p) (B.different p) hc p.property.1
      (B.incidence p) w.regular (B.regular p) w.equation (B.equation p)
  let a := (w.c.ν i).rawMap w.s z
  let I := fibreIdeal (w.c.ν i) z
  have hI : I^(d+1-r) ≤ Ideal.span {a} := by
    unfold I fibreIdeal
    rw [hm, Ideal.map_sup, Ideal.map_span, Ideal.map_span, image_singleton, image_singleton]
    exact frame_contact_span _ (by omega) hdiv
  have hn := (reg_ne_zero_iff (w.regular.pull (w.c.ν i)) z).mp
    (w.c.section_nonzero w.equation w.off i)
  have ha : a ∈ I := Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr ((w.equation _).mpr hz))
  have hh := dvr_cost_min I (Ideal.span {a}) hn ha (d := d+1-r) (hI.trans le_sup_right)
  rw [min_self] at hh
  have hfin := w.c.local_finite_at_place w.regular w.equation w.off i z hz
  have hh' : vanishing ((w.c.ν i).rawMap w.s) z ≤
      ((d+1-r : ℕ) : ℕ∞) * localLength (w.c.ν i) z := hh
  have hh'' := ENat.toNat_le_toNat hh' (by
    rw [← ENat.natCast_toNat hfin, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _)
  simpa only [ENat.toNat_mul, ENat.toNat_natCast, contactOrder] using hh''

set_option backward.isDefEq.respectTransparency false in
theorem MovingFrames.degree_weighted_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d r : ℕ} (hd : 1 < d) (hr : 0 < r) (hrd : r ≤ d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : OriginalMarked f l d) (B : MovingFrames w hl)
    (hord : ∀ p : BoundaryLabel f l,
      localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^r) (i : ℕ) :
    (w.c.deg (hyperplane K) i).toNat ≤
      (d+1-r) * ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat := by
  classical
  have hdg : w.c.deg (hyperplane K) i = (zeros ((w.c.ν i).rawMap w.s) : ℤ) :=
    degree_eq_zeros (w.c.base i) (dim_curve (w.c.curves i).smooth)
      (w.regular.pull (w.c.ν i)) (w.c.section_nonzero w.equation w.off i)
  rw [hdg, Int.toNat_natCast, Finset.mul_sum]
  change (∑ᶠ z, contactOrder (w.c.ν i) z w.s) ≤ _
  rw [finsum_eq_sum_of_support_subset (s := (w.low i).1.toFinset)]
  · exact Finset.sum_le_sum fun z hz => B.weighted_contact hf hd hr hrd hp l hl w hord i z
      ((w.low i).1.mem_toFinset.mp hz)
  intro z hz
  apply (w.low i).1.mem_toFinset.mpr
  by_contra hn
  have hu := ((w.c.ν i).isUnit_rawMap w.s z).mpr
    (not_not.mp (mt (w.equation _).mp hn))
  change contactOrder (w.c.ν i) z w.s ≠ 0 at hz
  exact hz (by rw [contactOrder,(vanishing_eq_zero z).mpr hu]; rfl)

end DML.ProjectivePlane
