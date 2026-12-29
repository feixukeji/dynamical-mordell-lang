import ResidueCycle
import TwoLineOrder

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Filter Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

private theorem marked_subset {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} (c : NormalizedChain π f) {A B : Set X} (h : A ⊆ B)
    (hb : c.MarkedLow B) : c.MarkedLow A := by
  intro i
  have hi : c.places A i ⊆ c.places B i := fun _ hz => h hz
  have hf := (hb i).1.subset hi
  have hn := ncard_le_ncard hi (hb i).1
  exact ⟨hf,hn.trans (hb i).2.1,by
    have hh := (hb i).2.2
    exact (add_le_add_right (show ((c.places A i).ncard : ℤ) ≤ (c.places B i).ncard by
      exact_mod_cast hn) _).trans hh⟩

private theorem centres_back {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} (c : NormalizedChain π f) {D : Set X}
    (he : (⇑f) ⁻¹' D = D) (i n : ℕ) :
    (⇑f)^[n] '' c.centres D (i+n) = c.centres D i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + n.succ = (i+n)+1 by omega, iterate_succ, image_comp,
      c.centres_image he, ih]

set_option backward.isDefEq.respectTransparency false in
theorem two_boundaries {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m : Line K) (hne : l.carrier ≠ m.carrier)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (hmi : (⇑f) ⁻¹' m.carrier = m.carrier)
    (c : NormalizedChain (base K) f)
    (ho : ∀ i, c.x i ∉ l.carrier ∪ m.carrier)
    (hm : c.MarkedLow (l.carrier ∪ m.carrier))
    (hg : Tendsto (c.deg (hyperplane K)) atTop atTop) :
    c.MarkedLow l.carrier ∧ c.MarkedLow m.carrier ∧ ∀ i,
      (∃ z, c.places l.carrier i = {z}) ∧ (∃ z, c.places m.carrier i = {z}) ∧
      Disjoint (c.places l.carrier i) (c.places m.carrier i) := by
  classical
  have hol (i) : c.x i ∉ l.carrier := fun h => ho i (Or.inl h)
  have hom (i) : c.x i ∉ m.carrier := fun h => ho i (Or.inr h)
  have hlow := marked_subset c (show l.carrier ⊆ l.carrier ∪ m.carrier from subset_union_left) hm
  have hmlow := marked_subset c (show m.carrier ⊆ l.carrier ∪ m.carrier from subset_union_right) hm
  have unique {p q : space K} (hc : IsClosed {p}) (hpl : p ∈ l.carrier)
      (hpm : p ∈ m.carrier) (hql : q ∈ l.carrier) (hqm : q ∈ m.carrier) : q = p := by
    by_contra hn
    exact hne (Line.pair_unique l m hc (Ne.symm hn) hpl hql hpm hqm)
  have nohit (i : ℕ) (z : c.E i) (hz : z ∈ c.places l.carrier i)
      (hz' : z ∈ c.places m.carrier i) : False := by
    let p := c.ν i z
    have hzcl : IsClosed {z} := c.place_isClosed hol l.closed i z hz
    have : IsFinite (c.ν i) := by
      change IsFinite ((c.curves i).j ≫ incl (c.x i))
      infer_instance
    have hpcl : IsClosed {p} := by
      change IsClosed {c.ν i z}
      simpa using (c.ν i).isClosedMap _ hzcl
    let q := (⇑f)^[i] p
    have ql : q ∈ c.centres l.carrier 0 := by
      rw [← centres_back c hl 0 i]
      exact ⟨p,by simpa only [zero_add] using (show p ∈ c.centres l.carrier i from ⟨z,hz,rfl⟩),rfl⟩
    have qm : q ∈ c.centres m.carrier 0 := by
      rw [← centres_back c hmi 0 i]
      exact ⟨p,by simpa only [zero_add] using (show p ∈ c.centres m.carrier i from ⟨z,hz',rfl⟩),rfl⟩
    have iterclosed (n : ℕ) (v : space K) (hv : IsClosed {v}) :
        IsClosed {(⇑f)^[n] v} := by
      induction n with
      | zero => exact hv
      | succ n ih =>
        rw [iterate_succ_apply']
        exact image_closed f ih
    have hqc : IsClosed {q} := iterclosed i p hpcl
    have hql : q ∈ l.carrier := by
      obtain ⟨w,hw,hew⟩ := ql
      exact hew ▸ hw
    have hqm : q ∈ m.carrier := by
      obtain ⟨w,hw,hew⟩ := qm
      exact hew ▸ hw
    have hfix : f q = q := unique hqc hql hqm
      (hl.ge hql) (hmi.ge hqm)
    have huniq (w : space K) (hw : f w = q) : w = q :=
      unique hqc hql hqm (by
        apply hl.le
        change f w ∈ l.carrier
        rw [hw]; exact hql) (by
        apply hmi.le
        change f w ∈ m.carrier
        rw [hw]; exact hqm)
    have hsing : (⇑f) ⁻¹' {q} = {q} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨huniq w,fun e => e ▸ hfix⟩
    have iteruniq (n : ℕ) (w : space K) (hw : (⇑f)^[n] w = q) : w = q := by
      induction n generalizing w with
      | zero => exact hw
      | succ n ih =>
        rw [iterate_succ_apply'] at hw
        exact ih _ (huniq _ hw)
    have hpt (j : ℕ) : q ∈ c.centres l.carrier j := by
      have h := ql
      rw [← centres_back c hl 0 j] at h
      obtain ⟨w,hw,he⟩ := h
      have : w = q := iteruniq j w he
      simpa only [zero_add, this] using hw
    have hfull := two_line_order hf hd hp l m hne hl hmi hqc hql hqm hfix
    exact strict_marked_return hf hd hp l hl c hol hlow hg hqc hql hpt hsing 1
      (by decide) (by simpa using hfull)
  refine ⟨hlow,hmlow,?_⟩
  intro i
  have hdis : Disjoint (c.places l.carrier i) (c.places m.carrier i) :=
    disjoint_left.mpr (fun z hz hz' => nohit i z hz hz')
  have hll := line_places_nonempty (c.prime i) (c.curves i) l
  have hmm := line_places_nonempty (c.prime i) (c.curves i) m
  change (c.places l.carrier i).Nonempty at hll
  change (c.places m.carrier i).Nonempty at hmm
  have hcard : (c.places l.carrier i).ncard + (c.places m.carrier i).ncard ≤ 2 := by
    rw [← ncard_union_eq hdis (hlow i).1 (hmlow i).1]
    exact (hm i).2.1
  have h1 := (Set.ncard_pos (hlow i).1).mpr hll
  have h2 := (Set.ncard_pos (hmlow i).1).mpr hmm
  exact ⟨ncard_eq_one.mp (by omega),ncard_eq_one.mp (by omega),hdis⟩

end DML.ProjectivePlane
