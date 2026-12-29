import SwapStep
import SwapPlaces
import TwoMultiplicity

/-! A single degree-increasing step with two exchanged boundary
places costs too much multiplicity on at least one adjacent layer. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (l m : Line K) (hl : (⇑f) ⁻¹' l.carrier = m.carrier) (hm : (⇑f) ⁻¹' m.carrier = l.carrier)
open OAI.NumberTheory.Transcendence.MixedTate
variable (hne : l.carrier ≠ m.carrier)

include hf hp hl hm hne

theorem quadratic_swap_chain :
    ¬ GrowingMarked f (l.carrier ∪ m.carrier) := by
  intro h
  have hcl := l.closed.union m.closed
  obtain ⟨c,ho,hlo,hg⟩ := h.normalize hcl
  obtain ⟨_,_,hplaces,hpt⟩ := swap_places hf (by decide : 1 < 2) hp l m hne hl hm c ho hlo hg
  have hi : (⇑f) ⁻¹' (l.carrier ∪ m.carrier) = l.carrier ∪ m.carrier := by
    rw [preimage_union,hl,hm,union_comm]
  obtain ⟨N,hN⟩ := c.place_lengths hcl hi hlo ho
  have hlarge := c.step_large hf (ample K) (by decide : 0 < 2) hp hg
  have hdg := hg.eventually (eventually_gt_atTop (1 : ℤ))
  obtain ⟨i,hbig,hi',hdi,hdj⟩ := (hlarge.and_eventually ((eventually_ge_atTop N).and
    (hdg.and ((tendsto_add_atTop_nat 1).eventually hdg)))).exists
  have hlen (z : c.E (i+1)) (hz : z ∈ c.places (l.carrier ∪ m.carrier) (i+1)) :
      localLength (c.step i) z = (coverDegree (c.step i):ℕ∞) := by
    simpa only [NormalizedChain.down,Nat.add_zero,Category.comp_id] using hN i hi' 1 z hz
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩,hdis⟩ := hplaces (i+1)
  have hzl : z ∈ c.places l.carrier (i+1) := hz.ge (mem_singleton _)
  have hwm : w ∈ c.places m.carrier (i+1) := hw.ge (mem_singleton _)
  have hzu : z ∈ c.places (l.carrier ∪ m.carrier) (i+1) := Or.inl hzl
  have hwu : w ∈ c.places (l.carrier ∪ m.carrier) (i+1) := Or.inr hwm
  have hzm : c.ν (i+1) z ∉ m.carrier := fun hh => hdis z hzl z hh rfl
  have hwl : c.ν (i+1) w ∉ l.carrier := fun hh => hdis w hh w hwm rfl
  have hzc := hpt _ z hzu
  have hwc := hpt _ w hwu
  obtain ⟨hz',hzs,hzt,hstrict⟩ := swap_step hf (by decide : 1 < 2) hp l m hl hm c i z
    (c.place_isClosed ho hcl _ z hzu) hzc.1 hbig (hlen z hzu) hdi hdj hz hzm (hplaces i).2.1
  obtain ⟨hw',hws,hwt,_⟩ := swap_step hf (by decide : 1 < 2) hp m l hm hl c i w
    (c.place_isClosed ho hcl _ w hwu) hwc.1 hbig (hlen w hwu) hdi hdj hw hwl (hplaces i).1
  have hzs' : c.step i z ∈ c.places m.carrier i := hz'.ge (mem_singleton _)
  have hws' : c.step i w ∈ c.places l.carrier i := hw'.ge (mem_singleton _)
  have hsrc := two_multiplicity (c.prime _) (c.curves _) hdj z w hzc.2 hwc.2
    (hdis z hzl w hwm)
  have htgt := two_multiplicity (c.prime _) (c.curves _) hdi (c.step i w) (c.step i z)
    (hpt i _ (Or.inl hws')).2 (hpt i _ (Or.inr hzs')).2
    ((hplaces i).2.2 _ hws' _ hzs')
  change (localLength (c.ν (i+1)) z).toNat + (localLength (c.ν (i+1)) w).toNat ≤
    (c.deg (hyperplane K) (i+1)).toNat at hsrc
  change (localLength (c.ν i) (c.step i w)).toNat + (localLength (c.ν i) (c.step i z)).toNat ≤
    (c.deg (hyperplane K) i).toNat at htgt
  omega

end DML.ProjectivePlane
