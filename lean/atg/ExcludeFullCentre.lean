import MaxRayGap

/-! At a persistent boundary centre no positive iterate can have
full order. Otherwise on a late high-degree step the contact gap
would be both zero and strictly positive. -/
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
variable (c : NormalizedChain (base K) f) (ho : ∀ i, c.x i ∉ l.carrier)
    (hm : c.MarkedLow l.carrier) (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)
    {p : space K} (hc : IsClosed {p}) (hlp : p ∈ l.carrier)
    (hpt : ∀ i, p ∈ c.centres l.carrier i)
    (hsing : (⇑f) ⁻¹' {p} = {p})
    (ho1 : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d)
    {s : (space K).Raw} {v : (space K).Rawˣ}
    (hs : (hyperplane K).Reg s) (he : ∀ a, ¬ IsUnit (s a) ↔ a ∈ l.carrier)
    (hpow : f.rawMap s = v.val * s^d)

include hf hd hp hl hc hlp hpt hsing ho hm hg

theorem exclude_full_centre : ¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d := by
  intro hfull
  obtain ⟨s,v,hs,he,hpow⟩ := line_pull_power hf hd hp l hl
  have hz := gap_eventually_zero hf hd hp l hl c ho hm hg hc hlp hpt hsing hfull hs he hpow
  have hlarge := c.step_large hf (ample K) (by omega : 0 < d) hp hg
  obtain ⟨N,hN⟩ := c.place_lengths l.closed hl hm ho
  have hdg := hg.eventually (eventually_gt_atTop (1:ℤ))
  obtain ⟨i,hbig,hi,hzero,hdeg⟩ := (hlarge.and_eventually ((eventually_ge_atTop N).and
    ((tendsto_add_atTop_nat 1).eventually (hz.and hdg)))).exists
  obtain ⟨z,hz',hzp⟩ := hpt (i+1)
  have hlen : localLength (c.step i) z = (coverDegree (c.step i):ℕ∞) := by
    simpa only [NormalizedChain.down,Nat.add_zero,Category.comp_id] using hN i hi 1 z hz'
  have hzc := c.place_isClosed ho l.closed _ z hz'
  subst p
  obtain ⟨t,ht,hgt⟩ := high_ray_of_large hf hd hp (c.curves (i+1)) (c.curves i)
    (c.step i) (c.comm i) z hzc hc hlen ⟨hs,l,hlp,he⟩ hpow
    (fun _ h => (ray_degree (c.prime _) (c.curves _) hdeg z h).1)
    l hl hlp he hsing hfull hbig
  have hh := le_maxGap (s := s) c hdeg z rfl ht
  rw [hzero,add_zero] at hh
  exact hgt.not_ge hh

theorem strict_marked_return (n : ℕ) (hn : 0 < n) :
    ¬ localIdeal f p n ≤ maximalIdeal ((space K).Os p)^(d^n) := by
  have hfix : f p = p := hsing.ge (mem_singleton _)
  have hsn : (⇑(morphismIterate f n)) ⁻¹' {p} = {p} := by
    ext z
    rw [mem_preimage,mem_singleton_iff,mem_singleton_iff,iterate_apply]
    simpa only [one_mul] using singleton_return f (a := 1) (x := p) hfix
      (fun _ h => hsing.le h) n z
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  have := iterate_dominant f n
  have h := exclude_full_centre (iterate_over f _ hf n) (one_lt_pow₀ hd hn.ne')
    (polarized_iterate f hp n) l (line_invariant_iterate l f hl n) (c.every n hn)
    (fun _ => ho _) (fun _ => hm _) (c.every_growth hg n hn) hc hlp (fun _ => hpt _) hsn
  change ¬ DML.Extension.fibreIdeal (morphismIterate (morphismIterate f n) 1) p ≤
    maximalIdeal ((space K).Os p)^(d^n) at h
  rw [iterate_mul_hom,mul_one] at h
  exact h

end DML.ProjectivePlane
