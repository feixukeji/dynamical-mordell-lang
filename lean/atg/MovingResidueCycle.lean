import MovingResidues

/-! Large covering degree forces a visit to a zero residue at
one of the two adjacent branches. -/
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
    {l : Line K} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate
variable {w : OriginalMarked f l d} (B : MovingFrames w hl)

private theorem assoc_remove_power {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {a b : R} {n : ℕ} (hn : 0 < n) (h : Associated (a^n) (b^n)) : Associated a b := by
  have aux {x y : R} (hd : x ∣ y) (hh : Associated (x^n) (y^n)) : Associated x y := by
    obtain ⟨c,rfl⟩ := hd
    by_cases hx : x = 0
    · rw [hx,zero_mul]
    obtain ⟨v,hv⟩ := hh
    rw [mul_pow] at hv
    have hunit : IsUnit (c^n) := (mul_left_cancel₀ (pow_ne_zero n hx) hv) ▸ v.isUnit
    exact ⟨((isUnit_pow_iff hn.ne').mp hunit).unit,rfl⟩
  exact (ValuationRing.dvd_total a b).elim (fun hh => aux hh h) (fun hh => (aux hh h.symm).symm)


include hf hd hp in
theorem MovingFrames.nonzero_impossible (i : ℕ) (z : w.c.E (i+1))
    (hz : z ∈ w.c.places l.carrier (i+1))
    (hlen : localLength (w.c.step i) z = (coverDegree (w.c.step i):ℕ∞))
    (hbig : d < coverDegree (w.c.step i)) {x y : K}
    (hx : BranchValue (w.c.ν (i+1)) w.s (B.t (w.label hf hd hp hl (i+1) z hz)) d z x)
    (hy : BranchValue (w.c.ν i) w.s (B.t (w.label hf hd hp hl i (w.c.step i z)
      ((w.c.step_places hl i).ge hz))) d (w.c.step i z) y) :
    x = 0 ∨ y = 0 := by
  by_contra! h
  let p := w.label hf hd hp hl (i+1) z hz
  let q := w.label hf hd hp hl i (w.c.step i z) ((w.c.step_places hl i).ge hz)
  have he : q = labelStep hl p := w.label_step hf hd hp hl i z hz
  have hz' := w.c.place_isClosed w.off l.closed _ z hz
  have := (w.c.curves (i+1)).smooth.smooth
  have := (w.c.base (i+1)).isDomain_os z
  have := branch_dvr (w.c.curves (i+1)).smooth z hz'
  have hn := (reg_ne_zero_iff (w.regular.pull (w.c.ν (i+1))) z).mp
    (w.c.section_nonzero w.equation w.off _)
  have hform : ∃ a : (space K).Os (w.c.ν (i+1) z), IsUnit a ∧
      f.rawMap (B.t q) (w.c.ν (i+1) z) - a * (B.t p (w.c.ν (i+1) z))^d ∈
        Ideal.span {w.s (w.c.ν (i+1) z)} := by
    refine ⟨B.a p,B.unitA p,?_⟩
    rw [he]
    change f.rawMap (B.t (labelStep hl p)) p.val - B.a p * (B.t p p.val)^d ∈ Ideal.span {w.s p.val}
    rw [B.pullT p,add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hrel := congrArg (fun g => Scheme.Hom.rawMap g w.s) (w.c.comm i)
  rw [Scheme.Hom.comp_rawMap (w.c.step i) (w.c.ν i),Scheme.Hom.comp_rawMap (w.c.ν (i+1)) f,
    RingHom.comp_apply,RingHom.comp_apply,w.power,map_mul,map_pow] at hrel
  have hh := (hy.assoc h.2).map ((w.c.step i).mapOs z)
  rw [map_pow] at hh
  have hpow : Associated ((w.c.step i).mapOs z ((w.c.ν i).rawMap w.s (w.c.step i z)))
      (((w.c.ν (i+1)).rawMap w.s z)^d) := by
    apply Associated.symm
    refine ⟨(((w.u.isUnit.map (w.c.ν (i+1)).rawMap).apply z)).unit,?_⟩
    rw [mul_comm]
    exact (congrFun hrel z).symm
  have hac := assoc_remove_power (by omega : 0 < d) (hh.symm.trans hpow)
  exact (((w.c.curves (i+1)).large_moving_branch (w.c.curves i) f (w.c.step i)
    (w.c.comm i) z hf hz' p.property.2.1 (by omega : 0 < coverDegree (w.c.step i))
    (by omega : 0 < d) hlen (B.boundary_power (w.c.ν (i+1) z)) hform hn hbig
    (B.local_germs p)).2.2 (hx.assoc h.1)) hac

include hf hd hp in
theorem MovingFrames.frequent_zero :
    ∃ᶠ i in atTop, ∀ x ∈ B.states hf hd hp (i+1),
      x ∈ residueZero f l ∨ movingState B x ∈ residueZero f l := by
  obtain ⟨N,hN⟩ := w.c.place_lengths l.closed hl w.low w.off
  apply ((w.c.step_large hf (ample K) (by omega : 0 < d) hp w.grows).and_eventually
    (eventually_ge_atTop N)).mono
  rintro i ⟨hbig,hi⟩ x ⟨z,hz,hlabel,hvalue⟩
  have hlen : localLength (w.c.step i) z = (coverDegree (w.c.step i):ℕ∞) := by
    simpa only [NormalizedChain.down,Nat.add_zero,Category.comp_id] using hN i hi 1 z hz
  obtain ⟨y,hy⟩ := B.has_value hf hd hp i (w.c.step i z) ((w.c.step_places hl i).ge hz)
  have he := B.value_step hf hd hp i z hz (hlabel ▸ hvalue) hy
  have hh := B.nonzero_impossible hf hd hp i z hz hlen hbig (hlabel ▸ hvalue) hy
  change x.1 = 0 ∨ movingResidue B x.2 x.1 = 0
  rw [hlabel,← he]
  exact hh

include hf hd hp in
theorem MovingFrames.periodic_states :
    ∃ r : ℕ, 0 < r ∧
      (∀ i, B.states hf hd hp (i+r) = B.states hf hd hp i ∧
        ∀ x ∈ B.states hf hd hp i, (movingState B)^[r] x = x) ∧
      (∀ i, ∀ x ∈ B.states hf hd hp i, ∃ p : BoundaryLabel f l,
        (movingState B)^[r] (0,p) = (0,p) ∧ ∃ k : ℕ, (movingState B)^[k] (0,p) = x) ∧
      ∃ p : BoundaryLabel f l, (movingState B)^[r] (0,p) = (0,p) := by
  obtain ⟨r,hr,hper,horb,z,hz,h⟩ := boundary_period_word (movingState B) (B.states hf hd hp)
    (residueZero f l) (MovingFrames.zero_finite (l := l) hf hd hp) (B.zero_preimage_finite hf hd hp)
    (B.states_nonempty hf hd hp) (B.states_image hf hd hp) (B.frequent_zero hf hd hp)
  have eq (a : K × BoundaryLabel f l) (ha : a ∈ residueZero f l) : a = (0,a.2) :=
    Prod.ext ha rfl
  refine ⟨r,hr,hper,fun i x hx => ?_,z.2,?_⟩
  · obtain ⟨y,hy,hy',k,hk⟩ := horb i x hx
    rw [eq y hy] at hy' hk
    exact ⟨y.2,hy',k,hk⟩
  rwa [eq z hz] at h

end DML.ProjectivePlane
