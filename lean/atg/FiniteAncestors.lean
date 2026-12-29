module

public import Mathlib.Order.KonigLemma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Logic.Function.Iterate

/-! The first entrance levels of a finite set form an inverse
system. Kőnig's lemma supplies a backward path with no repetitions
if their union is infinite. -/
@[expose] public section
namespace DML.Graph
open Function Set

variable {X : Type*} (f : X → X) (S B : Set X)

def ancestors := {x ∈ S | ∃ n : ℕ, f^[n] x ∈ B}
def level (n : ℕ) := {x ∈ S | f^[n] x ∈ B ∧ ∀ m < n, f^[m] x ∉ B}

theorem level_map (hS : MapsTo f S S) {i j : ℕ} (h : i ≤ j) :
    MapsTo (f^[j-i]) (level f S B j) (level f S B i) := by
  rintro x ⟨hx,hj,he⟩
  refine ⟨hS.iterate _ hx,?_,fun m hm => ?_⟩
  · rwa [← iterate_add_apply,Nat.add_sub_of_le h]
  · rw [← iterate_add_apply]
    exact he _ (by omega)

theorem finite_ancestors (hS : MapsTo f S S) (hb : B.Finite)
    (hf : ∀ U : Set X, U.Finite → (f ⁻¹' U).Finite)
    (stop : ∀ a : ℕ → X, (∀ i, a i ∈ S) → (∀ i, f (a (i+1)) = a i) → ¬ Injective a) :
    (ancestors f S B).Finite := by
  classical
  by_contra bad
  let A := level f S B
  have fin (i : ℕ) : (A i).Finite := by
    induction i with
    | zero => exact hb.subset fun _ h => h.2.1
    | succ i ih =>
      apply (hf _ ih).subset
      intro x hx
      have h := level_map f S B hS (Nat.le_succ i) hx
      simpa using h
  have non (i : ℕ) : (A i).Nonempty := by
    by_contra hn
    apply bad
    apply ((finite_Iio i).biUnion (fun j _ => fin j)).subset
    rintro x ⟨hx,hex⟩
    let m := Nat.find hex
    have hm : x ∈ A m := ⟨hx,Nat.find_spec hex,fun _ h => Nat.find_min hex h⟩
    have hlt : m < i := lt_of_not_ge fun hi => hn ⟨_,level_map f S B hS hi hm⟩
    exact mem_iUnion₂.mpr ⟨m,hlt,hm⟩
  have finA (i : ℕ) : Finite ↥(A i) := (fin i).to_subtype
  have nonA (i : ℕ) : Nonempty ↥(A i) := (non i).to_subtype
  let p {i j : ℕ} (h : i ≤ j) (a : A j) : A i :=
    ⟨_,level_map f S B hS h a.property⟩
  obtain ⟨a,ha⟩ := exists_seq_forall_proj_of_forall_finite (α := fun i => A i) p
    (fun i x => Subtype.ext (by simp [p])) (by
      intro i j k h₁ h₂ x
      apply Subtype.ext
      change f^[j-i] (f^[k-j] x.val) = f^[k-i] x.val
      rw [← iterate_add_apply,show j-i+(k-j) = k-i by omega]) (fun _ _ => Set.toFinite _)
  apply stop (fun i => (a i).val) (fun i => (a i).property.1)
    (fun i => by simpa [p] using congrArg Subtype.val (ha (Nat.le_succ i)))
  intro i j e
  change (a i).val = (a j).val at e
  apply le_antisymm
  · by_contra! h
    exact (a i).property.2.2 j h (e.symm ▸ (a j).property.2.1)
  · by_contra! h
    exact (a j).property.2.2 i h (e ▸ (a i).property.2.1)

end DML.Graph
