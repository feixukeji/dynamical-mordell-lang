module

public import LayerAvoidance

/-! A positive upper Banach density set has positive upper Banach
density overlap with a nonzero translate. We use this to maintain
positive density during Noetherian descent. -/
@[expose] public noncomputable section
namespace DML.Sparse
open Filter Set Function
open scoped Classical

variable {A B : ℕ → Prop}

theorem shift (ha : Sparse A) (p : ℕ) : Sparse (fun n => A (n+p)) := by
  intro k
  obtain ⟨N,hN⟩ := ha k
  refine ⟨N,fun n hn a => le_trans (Nat.mul_le_mul_left k ?_) (hN n hn (a+p))⟩
  unfold count
  apply Finset.card_le_card_of_injOn (fun i => i+p)
  · intro i hi
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_Ico] at hi ⊢
    exact ⟨by omega,hi.2⟩
  · exact fun _ _ _ _ h => Nat.add_right_cancel h

theorem frequently (ha : ¬ Sparse A) : ∃ᶠ n in atTop, A n :=
  fun h => ha (of_separated fun _ _ => h.mono fun _ hn h' => (hn h').elim)

theorem not_all : ¬ Sparse (fun _ => True) := by
  intro h
  obtain ⟨N,hN⟩ := h 2
  have := hN (N+1) (by omega) 0
  simp [count] at this

theorem gap_count (b : ℕ)
    (gap : ∀ n d, 0 < d → d < b → A n → ¬ A (n+d)) (a n : ℕ) :
    b * count A a n ≤ n + b := by
  let S := (Finset.Ico a (a+n)).filter A
  have h : ((Finset.range b) ×ˢ S).card ≤ (Finset.Ico a (a+n+b)).card := by
    apply Finset.card_le_card_of_injOn (fun z => z.2 + z.1)
    · rintro ⟨i,m⟩ hm
      simp only [S,Finset.mem_coe,Finset.mem_product,Finset.mem_range,Finset.mem_filter,
        Finset.mem_Ico] at hm ⊢
      omega
    · rintro ⟨i,m⟩ hm ⟨j,l⟩ hl he
      simp only [S,Finset.mem_coe,Finset.mem_product,Finset.mem_range,Finset.mem_filter,
        Finset.mem_Ico,Prod.mk.injEq] at hm hl he ⊢
      rcases lt_trichotomy m l with h|h|h
      · exact (gap m (l-m) (by omega) (by omega) hm.2.2
          (by rw [Nat.add_sub_of_le h.le]; exact hl.2.2)).elim
      · omega
      · exact (gap l (m-l) (by omega) (by omega) hl.2.2
          (by rw [Nat.add_sub_of_le h.le]; exact hm.2.2)).elim
  rw [Finset.card_product,Finset.card_range,Nat.card_Ico,show a+n+b-a = n+b by omega] at h
  exact h

theorem overlap (ha : ¬ Sparse A) :
    ∃ p : ℕ, 0 < p ∧ ¬ Sparse (fun n => A n ∧ A (n+p)) := by
  by_contra! h
  apply ha
  intro k
  let b := 4*k
  let bad (n : ℕ) := ∃ p ∈ Ioo 0 b, A n ∧ A (n+p)
  have hb : Sparse bad := finite_union (Set.finite_Ioo 0 b)
    (fun p n => A n ∧ A (n+p)) fun p hp => h p hp.1
  let good (n : ℕ) := A n ∧ ¬ bad n
  have hg : ∀ n d, 0 < d → d < b → good n → ¬ good (n+d) :=
    fun n d hd hl hn he => hn.2 ⟨d,⟨hd,hl⟩,hn.1,he.1⟩
  obtain ⟨N,hN⟩ := hb (2*k)
  refine ⟨max b N,fun n hn a => ?_⟩
  have hc : count A a n ≤ count good a n + count bad a n := by
    unfold count
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro m hm
    simp only [Finset.mem_filter,Finset.mem_union] at hm ⊢
    by_cases h' : bad m
    · exact Or.inr ⟨hm.1,h'⟩
    · exact Or.inl ⟨hm.1,hm.2,h'⟩
  have h₁ := gap_count b hg a n
  have h₂ := hN n (by omega) a
  have h₃ := Nat.mul_le_mul_left k hc
  change 4*k * _ ≤ _ at h₁
  rw [Nat.mul_assoc] at h₁ h₂
  rw [Nat.mul_add] at h₃
  omega

end DML.Sparse
