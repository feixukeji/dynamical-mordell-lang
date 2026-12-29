module

public import LogTarget

/-! A finite collection of curves may be deleted when each is
eventually mapped to a wandering closed point. The property is stable
under every positive iterate, even if the contraction depths differ. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set Function Filter

variable {X : Scheme.{0}}

/-- The excluded locus is covered by finitely many point closures
whose generic points eventually land on wandering closed orbits. -/
def ThinBoundary (f : X ⟶ X) (E : Set X) : Prop :=
  ∃ S : Set X, S.Finite ∧ E ⊆ ⋃ z ∈ S, closure {z} ∧
    ∀ z ∈ S, ∃ a : ℕ, IsClosed {(⇑f)^[a] z} ∧
      Function.Injective (fun n : ℕ => (⇑f)^[n] ((⇑f)^[a] z))

theorem ThinBoundary.empty (f : X ⟶ X) : ThinBoundary f ∅ :=
  ⟨∅,finite_empty,empty_subset _,fun _ h => h.elim⟩

theorem ThinBoundary.iterate [JacobsonSpace X] (f : X ⟶ X) [LocallyOfFiniteType f]
    {E : Set X} (h : ThinBoundary f E) {k : ℕ} (hk : 0 < k) :
    ThinBoundary (morphismIterate f k) E := by
  obtain ⟨S,hS,sub,land⟩ := h
  refine ⟨S,hS,sub,fun z hz => ?_⟩
  obtain ⟨a,hc,hi⟩ := land z hz
  let q := (⇑f)^[a] z
  have hcl (n : ℕ) : IsClosed {(⇑f)^[n] q} := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [iterate_succ_apply']
      exact f.closePoints_subset_preimage_closedPoints
        (show (⇑f)^[n] q ∈ closedPoints X from ih)
  have he : ⇑(morphismIterate f k) = (⇑f)^[k] := funext (iterate_apply _ _)
  rw [he]
  have ha : a ≤ k*a := by simpa using Nat.mul_le_mul_right a hk
  refine ⟨a,?_,?_⟩
  · rw [← iterate_mul,← Nat.sub_add_cancel ha,iterate_add_apply]
    exact hcl _
  · intro n m hnm
    simp only [← iterate_mul,← iterate_add_apply] at hnm
    have eq : k*n+(k*a-a) = k*m+(k*a-a) := by
      apply hi
      simp only [← iterate_add_apply,Nat.add_assoc,Nat.sub_add_cancel ha]
      exact hnm
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel eq)

variable {K : Type} [Field K] [CharZero K]

theorem Candidate.sparse_boundary (c : Candidate K) {U : c.X.Opens}
    (h : ThinBoundary c.f (U : Set c.X)ᶜ) :
    Sparse (fun i => ¬ (c.chain.layer i).carrier ⊆ U) := by
  obtain ⟨S,hS,sub,land⟩ := h
  have sparse (z : c.X) (hz : z ∈ S) :
      Sparse (fun i => ((c.chain.layer i).carrier ∩ closure {z}).Nonempty) := by
    obtain ⟨a,hc,hi⟩ := land z hz
    exact c.sparse_intersection z a hc hi
  apply (Sparse.finite_union hS _ sparse).mono
  intro i hi
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hi
  obtain ⟨z,hz⟩ := mem_iUnion.mp (sub hxu)
  obtain ⟨hs,he⟩ := mem_iUnion.mp hz
  exact ⟨z,hs,x,hx,he⟩

end DML
