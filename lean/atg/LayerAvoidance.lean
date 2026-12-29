module

public import Wandering

/-! Section 12.3. A curve whose image under an iterate is a wandering
closed point meets the backward chain only at a sparse set of indices.
No density assumption on that second orbit is needed. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry TopologicalSpace Set Filter Function Order
open scoped Classical

namespace Sparse

theorem mono {A B : ℕ → Prop} (hb : Sparse B) (h : ∀ n, A n → B n) : Sparse A := by
  intro k
  obtain ⟨r,hr⟩ := hb k
  refine ⟨r,fun n hn a => le_trans (Nat.mul_le_mul_left k (Finset.card_le_card ?_)) (hr n hn a)⟩
  intro m hm
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,h m (Finset.mem_filter.mp hm).2⟩

theorem finite_union {ι : Type*} {s : Set ι} (hs : s.Finite) (A : ι → ℕ → Prop)
    (h : ∀ i ∈ s, Sparse (A i)) : Sparse (fun n => ∃ i ∈ s, A i n) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact of_separated fun _ _ => Eventually.of_forall fun _ h => by simp at h
  | @insert i t _ _ ih =>
    simp only [Set.exists_mem_insert]
    exact (h i (mem_insert _ _)).union (ih fun j hj => h j (mem_insert_of_mem _ hj))

end Sparse

namespace Candidate
variable {K : Type} [Field K] [CharZero K] (c : Candidate K)

theorem other_orbit_gaps (i : ℕ) (q : c.X)
    (hq : Function.Injective (fun n : ℕ => (⇑c.f)^[n] q))
    (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n in atTop, (⇑c.f)^[n] q ∈ (c.chain.layer i).carrier →
      (⇑c.f)^[n+p] q ∉ (c.chain.layer i).carrier := by
  have := qp_noetherian c.π
  let C := c.chain.layer i
  let E := C.carrier ∩ ((⇑c.f)^[p] ⁻¹' C.carrier)
  by_contra h
  have he : Often c.f q E := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,hh⟩ := frequently_atTop.mp
      (show ∃ᶠ n in atTop, ¬ ((⇑c.f)^[n] q ∈ C.carrier → (⇑c.f)^[n+p] q ∉ C.carrier)
        from fun ht => h (ht.mono fun _ h' => not_not.mp h')) N
    push Not at hh
    refine ⟨n,hn,hh.1,?_⟩
    rw [mem_preimage,← iterate_add_apply,Nat.add_comm]
    exact hh.2
  obtain ⟨D,hD,hd⟩ := minimal_target
    (C.minimal.closed.inter (C.minimal.closed.preimage (c.f.continuous.iterate p))) he
  let Z : IrreducibleCloseds c.X := ⟨D,hd.irreducible,hd.closed⟩
  have eq : Z = C.closed := by
    apply (show Z ≤ C.closed from hD.trans inter_subset_left).eq_or_lt.resolve_right
    intro hlt
    have hh : 2 ≤ height C.closed :=
      (add_le_add_left (height_positive Z hd.hits hq) 1).trans (height_add_one_le hlt)
    rw [show height C.closed = 1 from c.curves i] at hh
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hh
  exact C.not_periodic c.dense hp fun _ hx => (hD (show _ ∈ Z from eq.symm ▸ hx)).2

theorem sparse_intersection (z : c.X) (a : ℕ)
    (hc : IsClosed {(⇑c.f)^[a] z})
    (hi : Function.Injective (fun n : ℕ => (⇑c.f)^[n] ((⇑c.f)^[a] z))) :
    Sparse (fun i => ((c.chain.layer i).carrier ∩ closure {z}).Nonempty) := by
  let q := (⇑c.f)^[a] z
  have hit (i : ℕ) (h : a ≤ i) (hmem : ((c.chain.layer i).carrier ∩ closure {z}).Nonempty) :
      (⇑c.f)^[i-a] q ∈ (c.chain.layer 0).carrier := by
    obtain ⟨x,hx,hz⟩ := hmem
    have he : (⇑c.f)^[a] x = q :=
      ((specializes_iff_mem_closure.mpr hz).map (c.f.continuous.iterate a)).mem_closed hc rfl
    rw [← he,← iterate_add_apply,Nat.sub_add_cancel h]
    apply c.chain.maps 0 i
    simpa using hx
  apply Sparse.of_separated
  intro p hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (c.other_orbit_gaps 0 q hi p hp)
  filter_upwards [eventually_ge_atTop (N+a)] with i hi' hi₁ hi₂
  apply hN (i-a) (by omega) (hit i (by omega) hi₁)
  rw [show i-a+p = i+p-a by omega]
  exact hit _ (by omega) hi₂

end Candidate
end DML
