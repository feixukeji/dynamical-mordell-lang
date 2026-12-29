module

public import DML.Dense
public import Mathlib.Topology.KrullDimension

/-! Irreducible supports, and a minimal closed target visited infinitely often. -/
@[expose] public section
namespace DML
open Function TopologicalSpace Set Filter
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
  {f : X → X} {x : X} {Y : Set X}

/-- A finite closed irreducible cover suffices. Choosing any successor for
each member gives a finite dynamical system above the orbit. -/
theorem TotallyDense.irreducible (hd : TotallyDense f x) (hf : Continuous f) :
    IsIrreducible (hull f x) := by
  classical
  obtain ⟨S,hs,hc,hi,he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (s := hull f x) isClosed_closure
  have sub (A : S) : A.val ⊆ hull f x := he.symm ▸ subset_sUnion_of_mem A.property
  have ht : ∀ A : S, ∃ B : S, MapsTo f A.val B.val := by
    intro A
    have im : f '' A.val ⊆ ⋃₀ (hs.toFinset : Set (Set X)) := by
      rw [hs.coe_toFinset, ← he]
      exact (image_mono (sub A)).trans (hull_maps hf x).image_subset
    obtain ⟨B,hB,hAB⟩ := isIrreducible_iff_sUnion_isClosed.mp
      ((hi A A.property).image f hf.continuousOn) hs.toFinset
      (fun Z hZ => hc Z (hs.mem_toFinset.mp hZ)) im
    exact ⟨⟨B,hs.mem_toFinset.mp hB⟩,mapsTo_iff_image_subset.mpr hAB⟩
  choose g hg using ht
  have hx : x ∈ ⋃₀ S := he ▸ in_hull f x 0
  obtain ⟨A,hA,hxA⟩ := hx
  let a : S := ⟨A,hA⟩
  have path (n : ℕ) : f^[n] x ∈ (g^[n] a).val := by
    induction n with
    | zero => exact hxA
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact hg _ ih
  let _ := hs.to_subtype
  obtain ⟨i,p,hp,hrep⟩ := repeat_pair (not_injective_infinite_finite (fun n : ℕ => g^[n] a))
  change g^[p+i] a = g^[i] a at hrep
  have rep (n : ℕ) : g^[p*n+i] a = g^[i] a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_assoc,iterate_add_apply,hrep,← iterate_add_apply,ih]
  have hsub : hull f x ⊆ (g^[i] a).val := by
    rw [← hd p i hp]
    apply hull_subset (hc _ (g^[i] a).property)
    intro n
    rw [ap_apply, ← rep n]
    exact path _
  rw [Subset.antisymm hsub (sub _)]
  exact hi _ (g^[i] a).property

def Often (f : X → X) (x : X) (Y : Set X) : Prop := ∃ᶠ n in atTop, f^[n] x ∈ Y

structure MinimalTarget (f : X → X) (x : X) (Y : Set X) : Prop where
  closed : IsClosed Y
  hits : Often f x Y
  small : ∀ Z : Set X, IsClosed Z → Z ⊆ Y → Often f x Z → Y ⊆ Z

theorem minimal_target (hy : IsClosed Y) (h : Often f x Y) :
    ∃ C ⊆ Y, MinimalTarget f x C := by
  let S : Set (Closeds X) := {Z | (Z : Set X) ⊆ Y ∧ Often f x Z}
  obtain ⟨C,⟨hc,hh⟩,hm⟩ := wellFounded_lt.has_min S ⟨⟨Y,hy⟩,Subset.rfl,h⟩
  refine ⟨C,hc,C.isClosed,hh,fun Z hz hsub ho => ?_⟩
  by_contra hn
  exact hm ⟨Z,hz⟩ ⟨hsub.trans hc,ho⟩ (lt_of_le_not_ge hsub hn)

omit [NoetherianSpace X] in
theorem MinimalTarget.irreducible (h : MinimalTarget f x Y) : IsIrreducible Y := by
  obtain ⟨n,hn⟩ := h.hits.exists
  refine ⟨⟨_,hn⟩,isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro A B ha hb hs
  by_cases ho : Often f x (Y ∩ A)
  · exact .inl ((h.small _ (h.closed.inter ha) inter_subset_left ho).trans inter_subset_right)
  · have hB : Often f x (Y ∩ B) := by
      have hev : ∀ᶠ n in atTop, f^[n] x ∉ Y ∩ A := not_frequently.mp ho
      exact (h.hits.and_eventually hev).mono fun n ⟨hy,hna⟩ =>
        ⟨hy,(hs hy).resolve_left (fun a => hna ⟨hy,a⟩)⟩
    exact .inr ((h.small _ (h.closed.inter hb) inter_subset_left hB).trans inter_subset_right)

omit [NoetherianSpace X] in
theorem MinimalTarget.separated (h : MinimalTarget f x Y) (hd : TotallyDense f x)
    (hf : Continuous f) (hne : ¬hull f x ⊆ Y) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n in atTop, f^[n] x ∈ Y → f^[n+k] x ∉ Y := by
  by_contra hc
  have ho : Often f x (Y ∩ (f^[k] ⁻¹' Y)) := by
    apply Frequently.mono (show ∃ᶠ n in atTop, ¬(f^[n] x ∈ Y → f^[n+k] x ∉ Y)
      from fun h => hc (h.mono fun n hn => not_not.mp hn))
    intro n hn
    push Not at hn
    exact ⟨hn.1, by rw [mem_preimage,← iterate_add_apply,Nat.add_comm]; exact hn.2⟩
  have hm : MapsTo (f^[k]) Y Y := fun _ hy =>
    (h.small _ (h.closed.inter (h.closed.preimage (hf.iterate k))) inter_subset_left ho hy).2
  obtain ⟨n,hn⟩ := h.hits.exists
  apply hne
  rw [← hd k n hk]
  exact hull_subset h.closed fun j => hm.iterate j hn

end DML
