import RepeatedResidue
import BranchValueStep

/-! At every persistent centre the values of the transverse quotient
on all branches are on the same periodic orbit of zero. -/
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
variable (w : MarkedWitness f l d) {p : space K} (hz : p ∈ w.c.centres l.carrier 0)
    (m : Line K) (hne : l.carrier ≠ m.carrier) (hmp : p ∈ m.carrier)
    {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier)

include hf hd hp hl hz hne hmp ht he

theorem MarkedWitness.periodic_value (P : K → K) (hfin : (P ⁻¹' {0}).Finite)
    (hstep : ∀ i, ∀ z : w.c.E (i+1), w.c.ν (i+1) z = p →
      ∀ x y : K, BranchValue (w.c.ν (i+1)) w.s t d z x →
        BranchValue (w.c.ν i) w.s t d (w.c.step i z) y → y = P x) :
    ∃ n : ℕ, 0 < n ∧ P^[n] 0 = 0 ∧ ∀ i, ∀ z : w.c.E i, w.c.ν i z = p →
      ∃ k : ℕ, BranchValue (w.c.ν i) w.s t d z (P^[k] 0) := by
  classical
  let c := w.c
  let T (i : ℕ) := (⇑(c.ν i)) ⁻¹' {p}
  have hpl : p ∈ l.carrier := by obtain ⟨a,h,rfl⟩ := hz; exact h
  have hsing := (w.maximal p hz).2.2.2.1
  have hmem (i : ℕ) (z : c.E i) (h : z ∈ T i) : z ∈ c.places l.carrier i := by
    change c.ν i z = p at h
    exact show c.ν i z ∈ l.carrier from h.symm ▸ hpl
  have hvals (i : ℕ) (z : c.E i) : ∃ x : K, z ∈ T i → BranchValue (c.ν i) w.s t d z x := by
    by_cases h : z ∈ T i
    · have hv := hmem i z h
      change c.ν i z = p at h
      obtain ⟨r,hr⟩ := w.transverse hf hd hp l hl m hne ht he i z hv (h.symm ▸ hmp)
      obtain ⟨σ,hs,hσ⟩ := exists_stalk_coefficient_retraction (c.base i) z
        (c.place_isClosed w.off l.closed i z hv)
      exact ⟨σ r,fun _ => ⟨r,σ,hs,hσ,hr,rfl⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose R hR using hvals
  have img (i : ℕ) : (c.step i) '' T (i+1) = T i := by
    have eq : T (i+1) = (⇑(c.step i)) ⁻¹' T i := by
      ext z
      change c.ν (i+1) z = p ↔ c.ν i (c.step i z) = p
      rw [← Scheme.Hom.comp_apply,c.comm,Scheme.Hom.comp_apply]
      exact (Set.ext_iff.mp hsing _).symm
    rw [eq,image_preimage_eq _ (c.step i).surjective]
  have next (i : ℕ) (z : c.E (i+1)) (h : z ∈ T (i+1)) : c.step i z ∈ T i :=
    (img i).le (mem_image_of_mem _ h)
  have hhit : ∃ᶠ i in atTop, ∀ z ∈ T (i+1), R (i+1) z = 0 ∨ R i (c.step i z) = 0 := by
    obtain ⟨N,hN⟩ := c.place_lengths l.closed hl w.low w.off
    apply ((c.step_large hf (ample K) (by omega : 0 < d) hp w.grows).and_eventually
      (eventually_ge_atTop N)).mono
    rintro i ⟨hbig,hi⟩ z h
    by_contra! hne'
    have hv := hmem _ z h
    have hlen : localLength (c.step i) z = (coverDegree (c.step i):ℕ∞) := by
      simpa only [NormalizedChain.down,Nat.add_zero,Category.comp_id] using hN i hi 1 z hv
    have h' := next i z h
    change c.ν (i+1) z = p at h
    have hdvd := w.adjacent hf hd hp l hl m hne ht he i z hv (h.symm ▸ hmp)
      hlen ((hR _ z h).assoc hne'.1) ((hR _ _ h').assoc hne'.2)
    exact hbig.not_ge (Nat.le_of_dvd (by omega) hdvd)
  have hnon (i : ℕ) : (T i).Nonempty := by
    have heq : p ∈ c.centres l.carrier i := by rwa [w.constant]
    obtain ⟨z,_,h⟩ := heq
    exact ⟨z,h⟩
  obtain ⟨n,hn,hper,horb⟩ := repeated_residue P hfin (fun i => c.E i) T hnon R
    (fun i => c.step i) img (fun i z h => hstep i z h _ _ (hR _ z h) (hR _ _ (next i z h))) hhit
  refine ⟨n,hn,hper,fun i z h => ?_⟩
  obtain ⟨k,hk⟩ := horb i z h
  exact ⟨k,hk.symm ▸ hR _ z h⟩

end DML.ProjectivePlane
