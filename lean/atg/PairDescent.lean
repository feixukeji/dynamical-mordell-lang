module

public import Overlap

/-! Constancy on a positive density of layers forces a relation on
an entire iterate graph. This uses a minimal closed subset of the
space of pairs, avoiding an algebraic-dependence or fibration input. -/
@[expose] public noncomputable section
namespace DML.Candidate
open AlgebraicGeometry TopologicalSpace Set Filter Function

variable {K : Type} [Field K] [CharZero K] (c : Candidate K)
variable {P : Type} [TopologicalSpace P]

def orb (n : ℕ) : c.X := (⇑c.f)^[n] c.x

structure PairGrid (P : Type) [TopologicalSpace P] where
  pair : ℕ → ℕ → P
  F : P → P
  cont : Continuous F
  step : ∀ n m, F (pair n m) = pair (n+1) (m+1)
  graph : ℕ → c.X → P
  graph_cont : ∀ b, Continuous (graph b)
  diag : ∀ b n, graph b (c.orb n) = pair n (n+b)

namespace PairGrid
variable {c} (G : c.PairGrid P)

def contains (R : Set P) (i : ℕ) : Prop :=
  ∀ n m, c.orb n ∈ (c.chain.layer i).carrier → c.orb m ∈ (c.chain.layer i).carrier →
    G.pair n m ∈ R

theorem steps (n m p : ℕ) : G.F^[p] (G.pair n m) = G.pair (n+p) (m+p) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [iterate_succ_apply',ih,G.step,Nat.add_assoc,Nat.add_assoc]

theorem shifted {R : Set P} {i p : ℕ} (h : G.contains R i) :
    G.contains (G.F^[p] ⁻¹' R) (i+p) := by
  intro n m hn hm
  rw [mem_preimage,G.steps]
  apply h
  · rw [orb,Nat.add_comm,iterate_add_apply]
    exact c.chain.maps i p hn
  · rw [orb,Nat.add_comm,iterate_add_apply]
    exact c.chain.maps i p hm

variable [NoetherianSpace P]

theorem invariant_part {R : Set P} (hr : IsClosed R) (h : ¬ Sparse (G.contains R)) :
    ∃ W ⊆ R, IsClosed W ∧ ¬ Sparse (G.contains W) ∧
      ∃ p : ℕ, 0 < p ∧ MapsTo (G.F^[p]) W W := by
  let S : Set (Closeds P) := {Z | (Z : Set P) ⊆ R ∧ ¬ Sparse (G.contains Z)}
  obtain ⟨W,⟨hw,hs⟩,hmin⟩ := wellFounded_lt.has_min S ⟨⟨R,hr⟩,Subset.rfl,h⟩
  obtain ⟨p,hp,hn⟩ := Sparse.overlap hs
  let V : Closeds P := ⟨(W : Set P) ∩ (G.F^[p] ⁻¹' W),
    W.isClosed.inter (W.isClosed.preimage (G.cont.iterate p))⟩
  have hv : V ∈ S := by
    refine ⟨inter_subset_left.trans hw,fun hv => hn ((hv.shift p).mono ?_)⟩
    intro i hi n m hx hy
    exact ⟨hi.2 n m hx hy,G.shifted hi.1 n m hx hy⟩
  have hle : V ≤ W := inter_subset_left
  have he := hle.eq_or_lt.resolve_right (hmin V hv)
  exact ⟨W,hw,W.isClosed,hs,p,hp,fun _ hx => (show _ ∈ (V : Set P) from he.symm ▸ hx).2⟩

theorem full_graph {R : Set P} (hr : IsClosed R) (h : ¬ Sparse (G.contains R)) :
    ∃ b : ℕ, 0 < b ∧ ∀ n, G.pair n (n+b) ∈ R := by
  obtain ⟨W,hw,cl,hs,p,hp,inv⟩ := G.invariant_part hr h
  obtain ⟨i,hi⟩ := (Sparse.frequently hs).exists
  obtain ⟨n,hn⟩ := (c.chain.layer i).minimal.hits.exists
  obtain ⟨m,hm,hmem⟩ := frequently_atTop.mp (c.chain.layer i).minimal.hits (n+1)
  let b := m-n
  have incl : hull ((⇑c.f)^[p]) (c.orb n) ⊆ G.graph b ⁻¹' W := by
    apply hull_subset (cl.preimage (G.graph_cont b))
    intro j
    change G.graph b (((⇑c.f)^[p])^[j] ((⇑c.f)^[n] c.x)) ∈ W
    rw [ap_apply,Nat.add_comm]
    have h' := inv.iterate j (hi n m hn hmem)
    rw [← iterate_mul,G.steps] at h'
    rw [show (⇑c.f)^[n+p*j] c.x = c.orb (n+p*j) from rfl,G.diag,
      show n+p*j+b = m+p*j by unfold b; omega]
    exact h'
  rw [orb,c.dense p n hp,c.full] at incl
  refine ⟨b,by unfold b; omega,fun j => ?_⟩
  rw [← G.diag]
  exact hw (incl (mem_univ _))

end PairGrid
end DML.Candidate
