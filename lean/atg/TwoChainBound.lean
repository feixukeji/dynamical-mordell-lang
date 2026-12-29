import TwoMultiplicity
import StableCentres
import StrictMultiplicity

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem two_chain_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (l m : Line K) (hne : l.carrier ≠ m.carrier)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (hmi : (⇑f) ⁻¹' m.carrier = m.carrier)
    (c : NormalizedChain (base K) f)
    (ho : ∀ i, c.x i ∉ l.carrier ∪ m.carrier)
    (hm : c.MarkedLow (l.carrier ∪ m.carrier))
    (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)
    (fixl : ∀ p ∈ c.centres l.carrier 0, f p = p)
    (fixm : ∀ p ∈ c.centres m.carrier 0, f p = p) : False := by
  classical
  obtain ⟨hlo,hmo,hplaces⟩ := two_boundaries hf (by decide : 1 < 2) hp
    l m hne hl hmi c ho hm hg
  have hol (i) : c.x i ∉ l.carrier := fun h => ho i (Or.inl h)
  have hom (i) : c.x i ∉ m.carrier := fun h => ho i (Or.inr h)
  obtain ⟨cl,_,wl,hwl⟩ := stable_centres hf (by decide : 1 < 2) hp l hl c hol hlo hg fixl
  obtain ⟨cm,_,wm,hwm⟩ := stable_centres hf (by decide : 1 < 2) hp m hmi c hom hmo hg fixm
  have hcen : Disjoint (c.centres l.carrier 0) (c.centres m.carrier 0) := by
    apply disjoint_left.mpr
    intro p hpl hpm
    have hpwl : p ∈ wl.c.centres l.carrier 0 := by rw [hwl]; exact hpl
    obtain ⟨hc,hfix,_,hsing,_,_⟩ := wl.maximal p hpwl
    have hpl' : p ∈ l.carrier := by obtain ⟨z,hz,rfl⟩ := hpl; exact hz
    have hpm' : p ∈ m.carrier := by obtain ⟨z,hz,rfl⟩ := hpm; exact hz
    have hpt (i) : p ∈ c.centres l.carrier i := (cl i).symm ▸ hpl
    exact strict_marked_return hf (by decide : 1 < 2) hp l hl c hol hlo hg hc hpl' hpt hsing
      1 (by decide) (by
        simpa using two_line_order hf (by decide : 1 < 2) hp l m hne hl hmi hc hpl' hpm' hfix)
  have transfer (a : Line K) (ha : (⇑f) ⁻¹' a.carrier = a.carrier)
      (w : MarkedWitness f a 2) (c' : NormalizedChain (base K) f)
      (he : w.c = c') (hh : c'.MarkedLow a.carrier) :
      (∀ i, (c'.deg (hyperplane K) i).toNat ≤
        2 * ∑ z ∈ (hh i).1.toFinset, (localLength (c'.ν i) z).toNat) ∧
      (∃ᶠ i in atTop, (c'.deg (hyperplane K) i).toNat <
        2 * ∑ z ∈ (hh i).1.toFinset, (localLength (c'.ν i) z).toNat) := by
    subst c'
    exact ⟨w.degree_bound hf (by decide : 1 < 2) hp a ha,
      w.degree_strict hf (by decide : 1 < 2) hp a ha⟩
  obtain ⟨hbl,hstrict⟩ := transfer l hl wl c hwl hlo
  obtain ⟨hbm,_⟩ := transfer m hmi wm c hwm hmo
  obtain ⟨i,hi,hdi⟩ := (hstrict.and_eventually (hg.eventually (eventually_gt_atTop (1 : ℤ)))).exists
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩,_⟩ := hplaces i
  have hzl : z ∈ c.places l.carrier i := hz.symm ▸ mem_singleton z
  have hwm' : w ∈ c.places m.carrier i := hw.symm ▸ mem_singleton w
  have hzi : c.ν i z ∈ c.centres l.carrier 0 := by
    rw [← cl i]
    exact ⟨z,hzl,rfl⟩
  have hwi : c.ν i w ∈ c.centres m.carrier 0 := by
    rw [← cm i]
    exact ⟨w,hwm',rfl⟩
  have hdiff : c.ν i z ≠ c.ν i w := fun e => disjoint_left.mp hcen hzi (e.symm ▸ hwi)
  have hzc : IsClosed {c.ν i z} := by
    have hz' : IsFinite (c.ν i) := by
      change IsFinite ((c.curves i).j ≫ incl (c.x i))
      infer_instance
    simpa using (c.ν i).isClosedMap _ (c.place_isClosed hol l.closed i z hzl)
  have hwc : IsClosed {c.ν i w} := by
    have hw' : IsFinite (c.ν i) := by
      change IsFinite ((c.curves i).j ≫ incl (c.x i))
      infer_instance
    simpa using (c.ν i).isClosedMap _ (c.place_isClosed hom m.closed i w hwm')
  have htwo := two_multiplicity (c.prime i) (c.curves i) hdi z w hzc hwc hdiff
  have hi' : (c.deg (hyperplane K) i).toNat <
      2 * (localLength (c.ν i) z).toNat := by
    simpa [hz] using hi
  have hm' : (c.deg (hyperplane K) i).toNat ≤
      2 * (localLength (c.ν i) w).toNat := by
    simpa [hw] using hbm i
  change (localLength (c.ν i) z).toNat + (localLength (c.ν i) w).toNat ≤
    (c.deg (hyperplane K) i).toNat at htwo
  omega

end DML.ProjectivePlane
