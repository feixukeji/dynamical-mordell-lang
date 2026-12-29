import ResidueCycle

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Filter Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification
open OAI.NumberTheory.Transcendence.MixedTate
attribute [local instance] integral
open scoped ENat

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem centre_strict {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (c : NormalizedChain (base K) f) (ho : ∀ i, c.x i ∉ l.carrier)
    (hm : c.MarkedLow l.carrier) (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)
    {p : space K} (hpc : p ∈ c.centres l.carrier 0) :
    p ∈ exceptionalPoints f ∧ StrictReturns f p d := by
  obtain ⟨r,hr,hrep⟩ := periodic_centres hf hd hp l hl c ho hm hg
  let b := c.every r hr
  have hbe (i) : b.centres l.carrier i = c.centres l.carrier 0 :=
    c.every_centres hr (fun j => (hrep j).1) i
  have hbo (i) : b.x i ∉ l.carrier := ho _
  have hbm : b.MarkedLow l.carrier := fun i => hm _
  have hbg := c.every_growth hg r hr
  have hfr (p) (hpc : p ∈ c.centres l.carrier 0) :
      morphismIterate f r p = p := (iterate_apply f r p).trans ((hrep 0).2 p hpc)
  have hpl : p ∈ l.carrier := by obtain ⟨a,h,rfl⟩ := hpc; exact h
  have aux : p ∈ exceptionalPoints f ∧ StrictReturns f p d := by
    have hpt (i) : p ∈ b.centres l.carrier i := (hbe i).symm ▸ hpc
    have hpc' := hpt 0
    obtain ⟨z,hz,hzp⟩ := hpc'
    have hcl := b.place_isClosed hbo l.closed _ z hz
    have : IsFinite (b.ν 0) := by
      change IsFinite ((b.curves 0).j ≫ incl (b.x 0))
      infer_instance
    have hcl' : IsClosed {p} := by
      rw [← hzp]
      simpa using (b.ν 0).isClosedMap _ hcl
    have hdim := rank_two (base K) (surface K)
    have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
    have := (finite_flat_iterate f r).1
    have := iterate_dominant f r
    have hs := (centre_full_degree (iterate_over f _ hf r) (one_lt_pow₀ hd hr.ne')
      (polarized_iterate f hp r) l (line_invariant_iterate l f hl r)
      b hbo hbm hcl' (hfr p hpc) hpt).2
    refine ⟨⟨hcl',r,hr,(hrep 0).2 p hpc,fun y hy => hs.le ((iterate_apply f r y).trans hy)⟩,
      strict_of_power f p d (a := r) ?_⟩
    intro n hn _
    exact strict_marked_return (iterate_over f _ hf r) (one_lt_pow₀ hd hr.ne')
      (polarized_iterate f hp r) l (line_invariant_iterate l f hl r)
      b hbo hbm hbg hcl' hpl hpt hs n hn
  exact aux

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem stable_centres {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (c : NormalizedChain (base K) f) (ho : ∀ i, c.x i ∉ l.carrier)
    (hm : c.MarkedLow l.carrier) (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)
    (fix : ∀ p ∈ c.centres l.carrier 0, f p = p) :
    (∀ i, c.centres l.carrier i = c.centres l.carrier 0) ∧
      (∀ p ∈ c.centres l.carrier 0, f p = p ∧ (d:ℕ∞) < localLength f p) ∧
      ∃ w : MarkedWitness f l d, w.c = c := by
  classical
  have hline {i : ℕ} {p : space K} (hp' : p ∈ c.centres l.carrier i) : p ∈ l.carrier := by
    obtain ⟨z,hz,rfl⟩ := hp'
    exact hz
  have hex (p) (hpc : p ∈ c.centres l.carrier 0) : p ∈ exceptionalPoints f :=
    (centre_strict hf hd hp l hl c ho hm hg hpc).1
  have hfix0 (p) (hpc : p ∈ c.centres l.carrier 0) : f p = p := fix p hpc
  have hsingle (p) (hpc : p ∈ c.centres l.carrier 0) : (⇑f) ⁻¹' {p} = {p} := by
    obtain ⟨_,n,hn,hpn,hu⟩ := hex p hpc
    ext y
    constructor
    · intro hy
      apply hu y
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [iterate_succ_apply]
      rw [show f y = p from hy]
      exact iterate_fixed (hfix0 p hpc) _
    · intro hy
      change f y = p
      rw [show y = p from hy, hfix0 p hpc]
  have heq (i : ℕ) : c.centres l.carrier i = c.centres l.carrier 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      apply Set.Subset.antisymm
      · intro y hy
        have hh : f y ∈ c.centres l.carrier 0 := ih ▸
          ((c.centres_image hl i).le (mem_image_of_mem _ hy))
        have : y ∈ ({f y} : Set (space K)) := (hsingle (f y) hh).le
          (show y ∈ (⇑f) ⁻¹' {f y} from rfl)
        exact (show y = f y from this).symm ▸ hh
      · intro y hy
        have hh : y ∈ f '' c.centres l.carrier (i+1) :=
          (c.centres_image hl i).ge (ih.symm ▸ hy)
        obtain ⟨z,hz,hzy⟩ := hh
        have : z = y := (hsingle y hy).le (show z ∈ (⇑f) ⁻¹' {y} from hzy)
        exact this ▸ hz
  have hmax (p) (hpc : p ∈ c.centres l.carrier 0) :
      IsClosed {p} ∧ f p = p ∧ localLength f p = (d:ℕ∞)^2 ∧
      (⇑f) ⁻¹' {p} = {p} ∧ MaximalAttraction f p d ∧
        ∀ k : ℕ, localIdeal f p (k+1) ≤ maximalIdeal ((space K).Os p)^(d^k) := by
    obtain ⟨z,hz,hzp⟩ := hpc
    have : IsFinite (c.ν 0) := by
      change IsFinite ((c.curves 0).j ≫ incl (c.x 0))
      infer_instance
    have hcl : IsClosed {p} := by
      rw [← hzp]
      simpa using (c.ν 0).isClosedMap _ (c.place_isClosed ho l.closed 0 z hz)
    have hp0 : p ∈ c.centres l.carrier 0 := ⟨z,hz,hzp⟩
    have hpt (i) : p ∈ c.centres l.carrier i := (heq i).symm ▸ hp0
    have hlen := centre_full_degree hf hd hp l hl c ho hm hcl (hfix0 p hp0) hpt
    exact ⟨hcl,hfix0 p hp0,hlen.1,hlen.2,
      full_on_line hf hd hp l hl hcl (hline hp0) (hfix0 p hp0) hlen.2,
      line_full_order hf hd hp l hl hcl (hline hp0) (hfix0 p hp0) hlen.2⟩
  have hne := centre_nonempty l c 0
  obtain ⟨s,u,hs,he,hu⟩ := line_pull_power hf hd hp l hl
  let hw : MarkedWitness f l d :=
    ⟨c,ho,hm,hg,hne,heq,hmax,s,u,hs,he,hu,
      c.contact_growth hf (ample K) (by omega) hp l.closed hl hm ho hs he hu hg,
      c.point_order_growth hf (ample K) (by omega) hp l.closed hl hm ho hs he hu
        (fun x hx hcl => line_ideal_bound hf hp l hl hs he x hcl hx)⟩
  refine ⟨heq,?_,hw,rfl⟩
  intro p hp0
  exact ⟨hfix0 p hp0, (hmax p hp0).2.2.1 ▸ (by
    exact_mod_cast (show d < d^2 by nlinarith))⟩

end DML.ProjectivePlane
