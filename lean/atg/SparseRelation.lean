module

public import PairDescent

/-! A relation which is transitive off a proper closed exceptional
set and whose good classes are small cannot contain a positive density
of layer squares. Transitivity is needed only on actual orbit points. -/
@[expose] public noncomputable section
namespace DML.Candidate
open AlgebraicGeometry TopologicalSpace Set Filter Function

variable {K : Type} [Field K] [CharZero K] {c : Candidate K}
    {P : Type} [TopologicalSpace P] (G : c.PairGrid P)

theorem dense_after_sparse {A : ℕ → Prop} (ha : Sparse A)
    {T : Set c.X} (ht : IsClosed T) (h : ∀ n, ¬ A n → c.orb n ∈ T) : T = univ := by
  by_contra hn
  apply Sparse.not_all
  apply (ha.union (c.sparse T ht hn)).mono
  intro n _
  exact or_iff_not_imp_left.mpr (h n)

namespace PairGrid

theorem multiples {R : Set P} (hr : IsClosed R)
    {E : Set c.X} (he : IsClosed E) (hen : E ≠ univ)
    (trans : ∀ i j k, c.orb i ∉ E → c.orb j ∉ E → c.orb k ∉ E →
      G.pair i j ∈ R → G.pair j k ∈ R → G.pair i k ∈ R)
    (refl : ∀ i, c.orb i ∉ E → G.pair i i ∈ R)
    {b : ℕ} (h : ∀ n, G.pair n (n+b) ∈ R) (k n : ℕ) :
    G.pair n (n+b*k) ∈ R := by
  have bad : Sparse (fun n => c.orb n ∈ E) := c.sparse E he hen
  induction k generalizing n with
  | zero =>
    have eq : G.graph 0 ⁻¹' R = univ := by
      apply dense_after_sparse bad (hr.preimage (G.graph_cont 0))
      intro j hj
      rw [mem_preimage,G.diag,Nat.add_zero]
      exact refl j hj
    rw [← G.diag,Nat.mul_zero]
    exact eq.ge (mem_univ _)
  | succ k ih =>
    have eq : G.graph (b*(k+1)) ⁻¹' R = univ := by
      apply dense_after_sparse (bad.union ((bad.shift (b*k)).union (bad.shift (b*(k+1)))))
        (hr.preimage (G.graph_cont _))
      intro j hj
      push Not at hj
      rw [mem_preimage,G.diag]
      apply trans j (j+b*k) _ hj.1 hj.2.1 hj.2.2 (ih j)
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact h _
    rw [← G.diag]
    exact eq.ge (mem_univ _)

theorem sparse_relation [NoetherianSpace P] {R : Set P} (hr : IsClosed R)
    {E : Set c.X} (he : IsClosed E) (hen : E ≠ univ)
    (trans : ∀ i j k, c.orb i ∉ E → c.orb j ∉ E → c.orb k ∉ E →
      G.pair i j ∈ R → G.pair j k ∈ R → G.pair i k ∈ R)
    (refl : ∀ i, c.orb i ∉ E → G.pair i i ∈ R)
    (thin : ∀ i, c.orb i ∉ E → ∃ T : Set c.X, IsClosed T ∧ T ≠ univ ∧
      ∀ j, G.pair i j ∈ R → c.orb j ∈ T) : Sparse (G.contains R) := by
  by_contra h
  obtain ⟨b,hb,hg⟩ := G.full_graph hr h
  obtain ⟨i,hi⟩ : ∃ i, c.orb i ∉ E := by
    by_contra! ho
    exact hen (eq_univ_of_univ_subset (c.full ▸ hull_subset (f := ⇑c.f) (x := c.x) he ho))
  obtain ⟨T,ht,hn,ht'⟩ := thin i hi
  apply hn
  apply eq_univ_of_univ_subset
  rw [← c.full,← c.dense b i hb]
  apply hull_subset ht
  intro k
  rw [ap_apply,Nat.add_comm]
  exact ht' _ (G.multiples hr he hen trans refl hg k i)

end PairGrid
end DML.Candidate
