module

public import DML.Surface
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

/-! Uniform interval estimates at the end of §12.1. -/
@[expose] public section
namespace DML
open Filter Function TopologicalSpace Order
open scoped Classical

noncomputable def count (A : ℕ → Prop) (a n : ℕ) : ℕ :=
  ((Finset.Ico a (a+n)).filter A).card

/-- Uniform formulation of zero upper Banach density. -/
def Sparse (A : ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∃ N, ∀ n ≥ N, ∀ a, k * count A a n ≤ n

namespace Sparse
variable {A B : ℕ → Prop}

theorem union (ha : Sparse A) (hb : Sparse B) : Sparse (fun n => A n ∨ B n) := by
  intro k
  obtain ⟨r,hr⟩ := ha (2*k)
  obtain ⟨s,hs⟩ := hb (2*k)
  refine ⟨max r s,fun n hn a => ?_⟩
  have h : count (fun m => A m ∨ B m) a n ≤ count A a n + count B a n := by
    unfold count
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro m hm
    simp only [Finset.mem_union,Finset.mem_filter] at hm ⊢
    exact hm.2.imp (And.intro hm.1) (And.intro hm.1)
  have H := Nat.mul_le_mul_left k h
  rw [Nat.mul_add] at H
  have ha' := hr n (by omega) a
  have hb' := hs n (by omega) a
  rw [Nat.mul_assoc] at ha' hb'
  omega

theorem of_separated (h : ∀ p : ℕ, 0 < p → ∀ᶠ m in atTop, A m → ¬ A (m+p)) :
    Sparse A := by
  intro k
  let b := 2*k
  have he : ∀ᶠ m in atTop, ∀ i : Fin b, 0 < i.val → A m → ¬ A (m+i.val) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < i.val
    · exact (h _ hi).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hi' => (hi hi').elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨b*N+b,fun n hn a => ?_⟩
  let S := (Finset.Ico a (a+n)).filter A
  let L := S.filter (fun m => N ≤ m)
  have hcard : count A a n ≤ N + L.card := by
    have hs : S ⊆ Finset.range N ∪ L := by
      intro m hm
      by_cases hm' : N ≤ m
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hm'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    have h' := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h'
    exact h'
  have hb : b * L.card ≤ n+b := by
    have hh : ((Finset.range b) ×ˢ L).card ≤ (Finset.Ico a (a+n+b)).card := by
      apply Finset.card_le_card_of_injOn (fun z => z.2 + z.1)
      · rintro ⟨i,m⟩ hmi
        simp only [L,S,Finset.mem_coe,Finset.mem_product,Finset.mem_range,Finset.mem_filter,
          Finset.mem_Ico] at hmi ⊢
        omega
      · rintro ⟨i,m⟩ hm ⟨j,l⟩ hl heq
        simp only [L,S,Finset.mem_coe,Finset.mem_product,Finset.mem_range,Finset.mem_filter,
          Finset.mem_Ico,Prod.mk.injEq] at hm hl heq ⊢
        rcases lt_trichotomy m l with hm' | hm' | hm'
        · have hno := hN m hm.2.2 ⟨l-m,by omega⟩ (by dsimp; omega) hm.2.1.2
          exact (hno (by simpa only [Nat.add_sub_of_le hm'.le] using hl.2.1.2)).elim
        · omega
        · have hno := hN l hl.2.2 ⟨m-l,by omega⟩ (by dsimp; omega) hl.2.1.2
          exact (hno (by simpa only [Nat.add_sub_of_le hm'.le] using hm.2.1.2)).elim
    rw [Finset.card_product,Finset.card_range,Nat.card_Ico] at hh
    omega
  have hc := Nat.mul_le_mul_left b hcard
  rw [Nat.mul_add] at hc
  have hh : b * count A a n ≤ n+n := by omega
  rw [show b = 2*k from rfl,Nat.mul_assoc] at hh
  omega

end Sparse

variable {X : Type*} [TopologicalSpace X] [T0Space X] [NoetherianSpace X]
  {f : X → X} {x : X} {Y : Set X}

theorem sparse_irreducible (hdim : topologicalKrullDim X ≤ 2) (hf : Continuous f)
    (hd : TotallyDense f x) (hi : Injective (fun n : ℕ => f^[n] x))
    (hc : IsClosed Y) (hir : IsIrreducible Y) (hs : Y ⊂ hull f x) :
    Sparse (fun n => f^[n] x ∈ Y) := by
  apply Sparse.of_separated
  intro p hp
  by_cases hy : Often f x Y
  · obtain ⟨B,hB,hmin⟩ := minimal_target hc hy
    let D : IrreducibleCloseds X := ⟨B,hmin.irreducible,hmin.closed⟩
    let C : IrreducibleCloseds X := ⟨Y,hir,hc⟩
    let Z : IrreducibleCloseds X := ⟨hull f x,hd.irreducible hf,isClosed_closure⟩
    have he : D = C := by
      apply (show D ≤ C from hB).eq_or_lt.resolve_right
      intro hlt
      have h1 := height_positive D hmin.hits hi
      have h2 : 2 ≤ height C := (add_le_add_left h1 1).trans (height_add_one_le hlt)
      have hmax := maximal_surface hdim h2 (show C ≤ Z from hs.1)
      exact hs.2 (show Z ≤ C from hmax.ge)
    have hby : B = Y := congrArg (fun T : IrreducibleCloseds X => (T : Set X)) he
    subst B
    exact hmin.separated hd hf hs.2 p hp
  · exact (not_frequently.mp hy).mono fun _ hn h => (hn h).elim

theorem sparse_proper (hdim : topologicalKrullDim X ≤ 2) (hf : Continuous f)
    (hd : TotallyDense f x) (hi : Injective (fun n : ℕ => f^[n] x))
    (hc : IsClosed Y) (hs : Y ⊂ hull f x) :
    Sparse (fun n => f^[n] x ∈ Y) := by
  obtain ⟨S,hS,hcl,hir,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  clear hc
  induction S,hS using Set.Finite.induction_on with
  | empty =>
    intro k
    exact ⟨0,fun n _ a => by simp [count]⟩
  | @insert A S _ _ ih =>
    rw [Set.sUnion_insert] at hs ⊢
    have ha := sparse_irreducible hdim hf hd hi (hcl A (by simp)) (hir A (by simp))
      (Set.ssubset_of_subset_of_ssubset Set.subset_union_left hs)
    exact ha.union (ih (fun B h => hcl B (Set.mem_insert_of_mem _ h))
      (fun B h => hir B (Set.mem_insert_of_mem _ h))
      (Set.ssubset_of_subset_of_ssubset Set.subset_union_right hs))

end DML
