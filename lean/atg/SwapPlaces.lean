import TwoBoundaries
import StableCentres

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

private def swapTail {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} (c : NormalizedChain π f) (i : ℕ) : NormalizedChain π f where
  x j := c.x (i+j)
  prime j := c.prime _
  distinct := c.distinct.comp (fun _ _ h => by omega)
  curves j := c.curves _
  step j := c.step (i+j)
  finite j := c.finite _
  dominant j := c.dominant _
  comm j := c.comm _

private theorem swapTail_growth {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} (c : NormalizedChain π f) {H : X.Line}
    (hg : Tendsto (c.deg H) atTop atTop) (i : ℕ) :
    Tendsto ((swapTail c i).deg H) atTop atTop := by
  have h : Tendsto (fun j : ℕ => i+j) atTop atTop := by
    simpa only [Nat.add_comm i] using tendsto_add_atTop_nat i
  exact hg.comp h

private theorem swapTail_low {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} (c : NormalizedChain π f) {D : Set X}
    (h : c.MarkedLow D) (i : ℕ) : (swapTail c i).MarkedLow D := by
  intro j
  exact h (i+j)

private theorem every_low {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} (c : NormalizedChain π f) {D : Set X}
    (h : c.MarkedLow D) : (c.every 2 (by decide)).MarkedLow D := by
  intro j
  exact h (NormalizedChain.stride 2 j)

private theorem swap_exceptional {X : Scheme.{0}} (f : X ⟶ X) {p : X}
    (h : p ∈ exceptionalPoints (morphismIterate f 2)) : p ∈ exceptionalPoints f := by
  obtain ⟨hc,n,hn,hfix,hu⟩ := h
  have he (k : ℕ) (w : X) : (⇑(morphismIterate f 2))^[k] w = (⇑f)^[2*k] w := by
    rw [← iterate_apply, iterate_mul_hom, iterate_apply]
  refine ⟨hc,2*n,by omega,by rw [he] at hfix; exact hfix,?_⟩
  intro w hw
  apply hu
  rwa [he]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem swap_places {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m : Line K) (hne : l.carrier ≠ m.carrier)
    (hl : (⇑f) ⁻¹' l.carrier = m.carrier) (hm : (⇑f) ⁻¹' m.carrier = l.carrier)
    (c : NormalizedChain (base K) f)
    (ho : ∀ i, c.x i ∉ l.carrier ∪ m.carrier)
    (hlo : c.MarkedLow (l.carrier ∪ m.carrier))
    (hg : Tendsto (c.deg (hyperplane K)) atTop atTop) :
    c.MarkedLow l.carrier ∧ c.MarkedLow m.carrier ∧
      (∀ i, (∃ z, c.places l.carrier i = {z}) ∧ (∃ z, c.places m.carrier i = {z}) ∧
        ∀ z ∈ c.places l.carrier i, ∀ w ∈ c.places m.carrier i, c.ν i z ≠ c.ν i w) ∧
      ∀ i, ∀ z ∈ c.places (l.carrier ∪ m.carrier) i,
        c.ν i z ∈ exceptionalPoints f ∧ IsClosed {c.ν i z} := by
  classical
  have low {A B : Set (space K)} (h : A ⊆ B) (hb : c.MarkedLow B) :
      c.MarkedLow A := by
    intro i
    have hi : c.places A i ⊆ c.places B i := fun _ hz => h hz
    have hn := ncard_le_ncard hi (hb i).1
    exact ⟨(hb i).1.subset hi,hn.trans (hb i).2.1,by
      have hh := (hb i).2.2
      have hn' : ((c.places A i).ncard : ℤ) ≤ (c.places B i).ncard := by exact_mod_cast hn
      omega⟩
  have hll := low (show l.carrier ⊆ l.carrier ∪ m.carrier from subset_union_left) hlo
  have hmm := low (show m.carrier ⊆ l.carrier ∪ m.carrier from subset_union_right) hlo
  let g := morphismIterate f 2
  have : IsFinite g := by
    have : g = f ≫ f := by simp [g, morphismIterate]
    rw [this]
    infer_instance
  have : IsDominant g := iterate_dominant f 2
  have hgbase : g ≫ base K = base K := iterate_over f _ hf 2
  have hgpol : (g.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ (d^2)) :=
    polarized_iterate f hp 2
  have gl : (⇑g) ⁻¹' l.carrier = l.carrier := by
    ext p
    change g p ∈ l.carrier ↔ p ∈ l.carrier
    rw [show g p = f (f p) by simp [g, morphismIterate]]
    exact (Set.ext_iff.mp hl (f p)).trans (Set.ext_iff.mp hm p)
  have gm : (⇑g) ⁻¹' m.carrier = m.carrier := by
    ext p
    change g p ∈ m.carrier ↔ p ∈ m.carrier
    rw [show g p = f (f p) by simp [g, morphismIterate]]
    exact (Set.ext_iff.mp hm (f p)).trans (Set.ext_iff.mp hl p)
  have hol (i) : c.x i ∉ l.carrier := fun h => ho i (Or.inl h)
  have hom (i) : c.x i ∉ m.carrier := fun h => ho i (Or.inr h)
  have bdata (i : ℕ) :
      ∃ b : NormalizedChain (base K) g,
        b.MarkedLow l.carrier ∧ b.MarkedLow m.carrier ∧
        (∀ j, b.x j ∉ l.carrier ∪ m.carrier) ∧
        Tendsto (b.deg (hyperplane K)) atTop atTop ∧
        (∀ D, b.centres D 0 = c.centres D i) := by
    let a := swapTail c i
    let b := a.every 2 (by decide)
    have hbl : b.MarkedLow l.carrier := every_low a (swapTail_low c hll i)
    have hbm : b.MarkedLow m.carrier := every_low a (swapTail_low c hmm i)
    have hbo (j : ℕ) : b.x j ∉ l.carrier ∪ m.carrier := ho _
    exact ⟨b,hbl,hbm,hbo,a.every_growth (swapTail_growth c hg i) 2 (by decide),
      fun D => rfl⟩
  have facts (i : ℕ) {p : space K} (hpl : p ∈ c.centres l.carrier i) :
      p ∈ exceptionalPoints f ∧ IsClosed {p} := by
    obtain ⟨b,hbl,_,hbo,hbg,he⟩ := bdata i
    have hh := (centre_strict hgbase (one_lt_pow₀ hd (by decide)) hgpol l gl
      b (fun j h => hbo j (Or.inl h)) hbl hbg ((he _).symm ▸ hpl)).1
    exact ⟨swap_exceptional f hh,hh.1⟩
  have factm (i : ℕ) {p : space K} (hpm : p ∈ c.centres m.carrier i) :
      p ∈ exceptionalPoints f ∧ IsClosed {p} := by
    obtain ⟨b,_,hbm,hbo,hbg,he⟩ := bdata i
    have hh := (centre_strict hgbase (one_lt_pow₀ hd (by decide)) hgpol m gm
      b (fun j h => hbo j (Or.inr h)) hbm hbg ((he _).symm ▸ hpm)).1
    exact ⟨swap_exceptional f hh,hh.1⟩
  have distinct (i : ℕ) {p : space K} (hpl : p ∈ c.centres l.carrier i)
      (hpm : p ∈ c.centres m.carrier i) : False := by
    obtain ⟨b,hbl,_,hbo,hbg,he⟩ := bdata i
    have hpbl : p ∈ b.centres l.carrier 0 := (he _).symm ▸ hpl
    have hpbm : p ∈ b.centres m.carrier 0 := (he _).symm ▸ hpm
    obtain ⟨hex,hstrict⟩ := centre_strict hgbase (one_lt_pow₀ hd (by decide)) hgpol l gl
      b (fun j h => hbo j (Or.inl h)) hbl hbg hpbl
    have hc : IsClosed {p} := hex.1
    have hpl' : p ∈ l.carrier := by obtain ⟨z,hz,rfl⟩ := hpl; exact hz
    have hpm' : p ∈ m.carrier := by obtain ⟨z,hz,rfl⟩ := hpm; exact hz
    have hfix : g p = p := by
      by_contra hn
      exact hne (Line.pair_unique l m hc (Ne.symm hn) hpl'
        ((Set.ext_iff.mp gl p).mpr hpl') hpm' ((Set.ext_iff.mp gm p).mpr hpm'))
    exact hstrict 1 (by decide) (by simpa using hfix) (by
      simpa using two_line_order hgbase (one_lt_pow₀ hd (by decide)) hgpol
        l m hne gl gm hc hpl' hpm' hfix)
  have imgdiff (i : ℕ) (z : c.E i) (hz : z ∈ c.places l.carrier i)
      (w : c.E i) (hw : w ∈ c.places m.carrier i) : c.ν i z ≠ c.ν i w := by
    intro e
    exact distinct i (show c.ν i z ∈ c.centres l.carrier i from ⟨z,hz,rfl⟩)
      (e.symm ▸ (show c.ν i w ∈ c.centres m.carrier i from ⟨w,hw,rfl⟩))
  refine ⟨hll,hmm,?_,?_⟩
  · intro i
    have hdis : Disjoint (c.places l.carrier i) (c.places m.carrier i) :=
      disjoint_left.mpr (fun z hz hw => imgdiff i z hz z hw rfl)
    have hll' := line_places_nonempty (c.prime i) (c.curves i) l
    have hmm' := line_places_nonempty (c.prime i) (c.curves i) m
    change (c.places l.carrier i).Nonempty at hll'
    change (c.places m.carrier i).Nonempty at hmm'
    have hc' : (c.places l.carrier i).ncard + (c.places m.carrier i).ncard ≤ 2 := by
      rw [← ncard_union_eq hdis (hll i).1 (hmm i).1]
      exact (hlo i).2.1
    have h1 := (Set.ncard_pos (hll i).1).mpr hll'
    have h2 := (Set.ncard_pos (hmm i).1).mpr hmm'
    obtain ⟨z,hz⟩ := ncard_eq_one.mp (show (c.places l.carrier i).ncard = 1 by omega)
    obtain ⟨w,hw⟩ := ncard_eq_one.mp (show (c.places m.carrier i).ncard = 1 by omega)
    exact ⟨⟨z,hz⟩,⟨w,hw⟩,imgdiff i⟩
  · intro i z hz
    rcases hz with hz | hz
    · exact facts i ⟨z,hz,rfl⟩
    · exact factm i ⟨z,hz,rfl⟩

end DML.ProjectivePlane
