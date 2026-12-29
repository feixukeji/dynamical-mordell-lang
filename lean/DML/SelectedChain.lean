module

public import DML.Backward
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Cofinite

/-! Simultaneous choice of all predecessor curves respecting any prescribed
ultrafilter of late visits. Includes escape from each fixed proper closed set. -/
@[expose] public section
namespace DML
open Filter Function TopologicalSpace Order Set
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
  {f : X → X} {x : X} {U : Ultrafilter ℕ}

def Follows (U : Ultrafilter ℕ) (f : X → X) (x : X) (i : ℕ) (C : Set X) :=
  ∀ᶠ n in (U : Filter ℕ), f^[n-i] x ∈ C

omit [TopologicalSpace X] [NoetherianSpace X] in
theorem Follows.often (hl : (U : Filter ℕ) ≤ atTop) {i : ℕ} {C : Set X}
    (h : Follows U f x i C) : Often f x C := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hc⟩ := (((eventually_ge_atTop (N+i)).filter_mono hl).and h).exists
  exact ⟨n-i,by omega,hc⟩

theorem least_support (U : Ultrafilter ℕ) (f : X → X) (x : X) (i : ℕ) :
    ∃ C : IrreducibleCloseds X, Follows U f x i C ∧
      ∀ B, IsClosed B → Follows U f x i B → (C : Set X) ⊆ B := by
  let S : Set (Closeds X) := {Z | Follows U f x i Z}
  have ht : S.Nonempty := ⟨⟨univ,isClosed_univ⟩,Eventually.of_forall fun _ => mem_univ _⟩
  obtain ⟨C,hc,hm⟩ := wellFounded_lt.has_min S ht
  have hh : Follows U f x i C := hc
  have hsub (B : Set X) (hb : IsClosed B) (he : Follows U f x i B) : (C : Set X) ⊆ B := by
    let D : Closeds X := ⟨(C : Set X) ∩ B,C.isClosed.inter hb⟩
    have hd : D ∈ S := hh.and he
    have heq : D = C := (show D ≤ C from inter_subset_left).eq_or_lt.resolve_right (hm D hd)
    exact (show (C : Set X) ⊆ D from heq.ge).trans inter_subset_right
  obtain ⟨n,hn⟩ := hh.exists
  refine ⟨⟨C,⟨⟨_,hn⟩,isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩,C.isClosed⟩,hh,hsub⟩
  intro A B ha hb h
  rcases Ultrafilter.eventually_or.mp (hh.mono fun _ h0 => h h0) with hA|hB
  · exact Or.inl (hsub A ha hA)
  · exact Or.inr (hsub B hb hB)

variable [T0Space X]

theorem minimal_curve {C : IrreducibleCloseds X} (hc : height C = 1)
    (hi : Injective (fun n : ℕ => f^[n] x)) (h : Often f x C) :
    MinimalTarget f x C := by
  refine ⟨C.isClosed,h,fun B hb hsub ho => ?_⟩
  obtain ⟨T,hT,hm⟩ := minimal_target hb ho
  let A : IrreducibleCloseds X := ⟨T,hm.irreducible,hm.closed⟩
  have he : A = C := by
    apply (show A ≤ C from hT.trans hsub).eq_or_lt.resolve_right
    intro hlt
    have h2 : 2 ≤ height C := (add_le_add_left (height_positive A hm.hits hi) 1).trans
      (height_add_one_le hlt)
    rw [hc] at h2
    exact (by decide : ¬(2 : ℕ∞) ≤ 1) h2
  exact (show (C : Set X) ⊆ A from he.ge).trans hT

theorem selected_chain (hdim : topologicalKrullDim X ≤ 2) (hf : Continuous f)
    (hd : TotallyDense f x) (hi : Injective (fun n : ℕ => f^[n] x))
    (hl : (U : Filter ℕ) ≤ atTop) {Y : Set X} (hy : IsClosed Y) (hs : Y ⊂ hull f x)
    (hu : ∀ᶠ n in (U : Filter ℕ), f^[n] x ∈ Y) :
    ∃ D : Chain f x, ∀ i, Follows U f x i (D.layer i).carrier := by
  choose C hit least using least_support U f x
  let Z : IrreducibleCloseds X := ⟨hull f x,hd.irreducible hf,isClosed_closure⟩
  have link (i : ℕ) : closure (f '' (C (i+1) : Set X)) = (C i : Set X) := by
    have he : ∀ᶠ n in (U : Filter ℕ), f (f^[n-(i+1)] x) = f^[n-i] x := by
      filter_upwards [(eventually_ge_atTop (i+1)).filter_mono hl] with n hn
      rw [← iterate_succ_apply' f _ x,show (n-(i+1)).succ = n-i by omega]
    apply Subset.antisymm
    · apply closure_minimal _ (C i).isClosed
      apply image_subset_iff.mpr
      apply least _ _ ((C i).isClosed.preimage hf)
      exact (he.and (hit i)).mono fun _ h => by rw [mem_preimage,h.1]; exact h.2
    · apply least _ _ isClosed_closure
      exact ((hit (i+1)).and he).mono fun n h => subset_closure ⟨_,h.1,h.2⟩
  have ltZ (i : ℕ) : C i < Z := by
    have hle : C i ≤ Z := least i _ isClosed_closure (Eventually.of_forall fun _ => in_hull _ _ _)
    refine hle.lt_of_ne ?_
    clear hle
    induction i with
    | zero =>
      intro he
      have hsub := least 0 Y hy (by simpa [Follows] using hu)
      rw [he] at hsub
      exact hs.2 hsub
    | succ i ih =>
      intro he
      have h := link i
      rw [he] at h
      apply ih
      exact (show C i ≤ Z from least i _ isClosed_closure (Eventually.of_forall fun _ => in_hull _ _ _)).antisymm (by
        change hull f x ⊆ (C i : Set X)
        rw [← hd 1 1 Nat.zero_lt_one,← h]
        apply hull_subset isClosed_closure
        intro n
        rw [ap_apply,Nat.one_mul,iterate_succ_apply']
        exact subset_closure (mem_image_of_mem f (in_hull f x n)))
  have h1 (i : ℕ) : height (C i) = 1 := by
    refine le_antisymm ?_ (height_positive _ ((hit i).often hl) hi)
    by_contra! ht
    have h2 : 2 ≤ height (C i) := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr ht
    exact (ltZ i).ne (maximal_surface hdim h2 (ltZ i).le)
  let A (i : ℕ) : Layer f x :=
    ⟨C i,minimal_curve (h1 i) hi ((hit i).often hl),ltZ i⟩
  exact ⟨⟨A,link⟩,hit⟩

/-- Every fixed proper closed exceptional locus is avoided at all sufficiently
deep levels, in the same ultrafilter. -/
theorem Chain.escape (D : Chain f x) (hdim : topologicalKrullDim X ≤ 2)
    (hf : Continuous f) (hd : TotallyDense f x) (hi : Injective (fun n : ℕ => f^[n] x))
    (hl : (U : Filter ℕ) ≤ atTop) (ht : ∀ i, Follows U f x i (D.layer i).carrier)
    {E : Set X} (he : IsClosed E) (hs : E ⊂ hull f x) :
    ∀ᶠ i in atTop, ∀ᶠ n in (U : Filter ℕ), f^[n-i] x ∉ E := by
  obtain ⟨S,hS,hcl,hir,hE⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible he
  have avoid := (hS.preimage (D.distinct hd).injOn).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at avoid
  filter_upwards [avoid] with i hnot
  apply Ultrafilter.eventually_not.mpr
  intro h
  let C := D.layer i
  have hc : C.carrier ⊆ E := by
    have ho : Follows U f x i (C.carrier ∩ E) := (ht i).and h
    exact (C.minimal.small _ (C.minimal.closed.inter he) inter_subset_left
      (ho.often hl)).trans inter_subset_right
  obtain ⟨B,hB,hcb⟩ := isIrreducible_iff_sUnion_isClosed.mp C.minimal.irreducible
    hS.toFinset (fun B h => hcl B (hS.mem_toFinset.mp h)) (by rwa [hS.coe_toFinset,← hE])
  have hb := hS.mem_toFinset.mp hB
  let T : IrreducibleCloseds X := ⟨B,hir B hb,hcl B hb⟩
  let Z : IrreducibleCloseds X := ⟨hull f x,hd.irreducible hf,isClosed_closure⟩
  have htz : T < Z :=
    Set.ssubset_of_subset_of_ssubset (hE.symm ▸ subset_sUnion_of_mem hb : B ⊆ E) hs
  have eq : C.closed = T := by
    apply (show C.closed ≤ T from hcb).eq_or_lt.resolve_right
    intro lt
    have h2 : 2 ≤ height T := (add_le_add_left (C.height_one hdim hf hd hi).ge 1).trans
      (height_add_one_le lt)
    exact htz.ne (maximal_surface hdim h2 htz.le)
  apply hnot
  change C.carrier ∈ S
  rw [show C.carrier = B from congrArg (fun A : IrreducibleCloseds X => (A : Set X)) eq]
  exact hb

end DML
