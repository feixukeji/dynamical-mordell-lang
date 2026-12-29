module

public import DML.Returns
public import Mathlib.Topology.NoetherianSpace

/-! Reduction to a totally dense return orbit, without assuming dominance. -/
@[expose] public section
namespace DML
open Function TopologicalSpace Set
variable {X : Type*} [TopologicalSpace X] {f : X → X} {x : X} {Y : Set X}

def hull (f : X → X) (x : X) : Set X := closure (range fun n : ℕ => f^[n] x)

theorem in_hull (f : X → X) (x : X) (n : ℕ) : f^[n] x ∈ hull f x :=
  subset_closure (mem_range_self n)

theorem hull_subset {C : Set X} (hc : IsClosed C) (h : ∀ n : ℕ, f^[n] x ∈ C) :
    hull f x ⊆ C := closure_minimal (range_subset_iff.mpr h) hc

theorem hull_maps (hf : Continuous f) (x : X) : MapsTo f (hull f x) (hull f x) := by
  apply MapsTo.closure _ hf
  rintro _ ⟨n,rfl⟩
  exact ⟨n+1,iterate_succ_apply' f n x⟩

omit [TopologicalSpace X] in
theorem ap_apply (f : X → X) (x : X) (k m n : ℕ) :
    (f^[k])^[n] (f^[m] x) = f^[k*n + m] x := by
  rw [iterate_add_apply, iterate_mul]

theorem sub_hull (f : X → X) (x : X) (k m : ℕ) :
    hull (f^[k]) (f^[m] x) ⊆ hull f x := by
  apply hull_subset isClosed_closure
  intro n
  rw [ap_apply]
  exact in_hull f x _

def TotallyDense (f : X → X) (x : X) : Prop :=
  ∀ k m : ℕ, 0 < k → hull (f^[k]) (f^[m] x) = hull f x

/-- Select a minimal closed orbit support among the bad progressions. -/
theorem minimal_bad [NoetherianSpace X] (hb : ¬Visits f x Y) :
    ∃ k m : ℕ, 0 < k ∧ ¬Visits (f^[k]) (f^[m] x) Y ∧
      ∀ a b : ℕ, 0 < a → ¬Visits ((f^[k])^[a]) ((f^[k])^[b] (f^[m] x)) Y →
        hull ((f^[k])^[a]) ((f^[k])^[b] (f^[m] x)) = hull (f^[k]) (f^[m] x) := by
  let S : Set (Closeds X) := {C | ∃ k m : ℕ, 0 < k ∧ ¬Visits (f^[k]) (f^[m] x) Y ∧
    (C : Set X) = hull (f^[k]) (f^[m] x)}
  have hs : S.Nonempty := ⟨⟨hull f x,isClosed_closure⟩,1,0,Nat.zero_lt_one,hb,rfl⟩
  obtain ⟨C,⟨k,m,hk,hn,hC⟩,hmin⟩ := wellFounded_lt.has_min S hs
  refine ⟨k,m,hk,hn,fun a b ha he => ?_⟩
  let D : Closeds X := ⟨hull ((f^[k])^[a]) ((f^[k])^[b] (f^[m] x)),isClosed_closure⟩
  have hD : D ∈ S := by
    refine ⟨k*a,k*b+m,Nat.mul_pos hk ha,?_,?_⟩ <;>
      rw [← ap_apply,iterate_mul]
    · exact he
    · rfl
  have hle : (D : Set X) ⊆ (C : Set X) := hC.symm ▸ sub_hull (f^[k]) (f^[m] x) a b
  have hDC : D = C := (show D ≤ C from hle).eq_or_lt.resolve_right (hmin D hD)
  exact (congrArg (fun Z : Closeds X => (Z : Set X)) hDC).trans hC

/-- For each step an exceptional residue is dense by minimality. Continuity
propagates this to every later residue because every tail is dense as well. -/
theorem total_of_minimal (hf : Continuous f) (hb : ¬Visits f x Y)
    (hmin : ∀ a b : ℕ, 0 < a → ¬Visits (f^[a]) (f^[b] x) Y →
      hull (f^[a]) (f^[b] x) = hull f x) : TotallyDense f x := by
  intro k m hk
  apply Subset.antisymm (sub_hull _ _ _ _)
  have ht (b : ℕ) : hull f (f^[b] x) = hull f x :=
    hmin 1 b Nat.zero_lt_one (fun h => hb (Visits.of_shift b h))
  have hbad : ¬∀ i : Fin k, Visits (f^[k]) (f^[i.val] x) Y :=
    fun h => hb (Visits.of_classes hk h)
  obtain ⟨i,hi⟩ := not_forall.mp hbad
  have hid := hmin k i.val hk hi
  let r := k+m-i.val
  have hr : r + i.val = k+m := by unfold r; omega
  have hm : MapsTo (f^[r]) (hull f x) (hull (f^[k]) (f^[m] x)) := by
    rw [← hid]
    apply MapsTo.closure _ (hf.iterate r)
    rintro _ ⟨n,rfl⟩
    refine ⟨n+1,?_⟩
    dsimp only
    rw [ap_apply,ap_apply,← iterate_add_apply,Nat.mul_succ]
    congr 1
    omega
  calc
    hull f x = hull f (f^[r] x) := (ht r).symm
    _ ⊆ hull (f^[k]) (f^[m] x) := by
      apply hull_subset isClosed_closure
      intro n
      rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]
      exact hm (in_hull f x n)

theorem dense_bad [NoetherianSpace X] (hf : Continuous f) (hb : ¬Visits f x Y) :
    ∃ k m : ℕ, 0 < k ∧ ¬Visits (f^[k]) (f^[m] x) Y ∧ TotallyDense (f^[k]) (f^[m] x) := by
  obtain ⟨k,m,hk,hn,hmin⟩ := minimal_bad hb
  exact ⟨k,m,hk,hn,total_of_minimal (hf.iterate k) hn hmin⟩

end DML
