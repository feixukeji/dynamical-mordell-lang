module

public import DML.Surface

/-! The backward sequence and diagonal visits of Lemma 3.2 and §12.1. -/
@[expose] public section
namespace DML
open Filter Function Set TopologicalSpace Order

variable {X : Type*} [TopologicalSpace X] {f : X → X} {x : X} {Y : Set X}

theorem Often.predecessors (h : Often f x Y) : Often f x (f ⁻¹' Y ∩ hull f x) := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,he⟩ := frequently_atTop.mp h (N+1)
  refine ⟨n-1,by omega,?_,in_hull f x _⟩
  rw [mem_preimage, ← iterate_succ_apply' f (n-1) x, show (n-1).succ = n by omega]
  exact he

theorem Often.successors (h : Often f x Y) : Often f x (closure (f '' Y)) := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,he⟩ := frequently_atTop.mp h N
  refine ⟨n+1,by omega,subset_closure ?_⟩
  rw [iterate_succ_apply']
  exact mem_image_of_mem f he

/-- State used in choosing each predecessor. -/
structure Layer (f : X → X) (x : X) where
  carrier : Set X
  minimal : MinimalTarget f x carrier
  proper : carrier ⊂ hull f x

namespace Layer
variable (C : Layer f x)

def closed : IrreducibleCloseds X :=
  ⟨C.carrier,C.minimal.irreducible,C.minimal.closed⟩

theorem predecessor [NoetherianSpace X] (hf : Continuous f) (hd : TotallyDense f x) :
    ∃ B : Layer f x, closure (f '' B.carrier) = C.carrier := by
  obtain ⟨B,hB,hmin⟩ := minimal_target
    ((C.minimal.closed.preimage hf).inter isClosed_closure) C.minimal.hits.predecessors
  have hm : MapsTo f B C.carrier := hB.trans inter_subset_left
  have hs : B ⊂ hull f x := by
    refine ⟨hB.trans inter_subset_right,fun h => C.proper.2 ?_⟩
    rw [← hd 1 1 Nat.zero_lt_one]
    apply hull_subset C.minimal.closed
    intro n
    rw [ap_apply,Nat.one_mul,iterate_succ_apply']
    exact hm (h (in_hull f x n))
  have hc := closure_minimal hm.image_subset C.minimal.closed
  exact ⟨⟨B,hmin,hs⟩,Subset.antisymm hc
    (C.minimal.small _ isClosed_closure hc hmin.hits.successors)⟩

theorem not_periodic (hd : TotallyDense f x) {p : ℕ} (hp : 0 < p) :
    ¬MapsTo (f^[p]) C.carrier C.carrier := by
  intro hm
  obtain ⟨n,hn⟩ := C.minimal.hits.exists
  apply C.proper.2
  rw [← hd p n hp]
  exact hull_subset C.minimal.closed fun m => hm.iterate m hn

theorem height_one [T0Space X] [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 2)
    (hf : Continuous f) (hd : TotallyDense f x) (hi : Injective (fun n : ℕ => f^[n] x)) :
    height C.closed = 1 := by
  let Z : IrreducibleCloseds X := ⟨hull f x,hd.irreducible hf,isClosed_closure⟩
  have hlt : C.closed < Z := C.proper
  have hle : height Z ≤ 2 := WithBot.coe_le_coe.mp ((height_le_krullDim Z).trans hdim)
  refine le_antisymm ?_ (height_positive C.closed C.minimal.hits hi)
  by_contra! h
  have h2 : 2 ≤ height C.closed := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h
  exact (show ¬(2 : ℕ∞)+1 ≤ 2 by decide)
    (((add_le_add_left h2 1).trans (height_add_one_le hlt)).trans hle)

end Layer

structure Chain (f : X → X) (x : X) where
  layer : ℕ → Layer f x
  link : ∀ i, closure (f '' (layer (i+1)).carrier) = (layer i).carrier

theorem Layer.chain [NoetherianSpace X] (A : Layer f x) (hf : Continuous f)
    (hd : TotallyDense f x) : ∃ D : Chain f x, D.layer 0 = A := by
  choose g hg using fun B : Layer f x => B.predecessor hf hd
  exact ⟨⟨fun i => g^[i] A,fun i => by rw [iterate_succ_apply']; exact hg _⟩,rfl⟩

namespace Chain
variable (D : Chain f x)

theorem maps (i j : ℕ) : MapsTo (f^[j]) (D.layer (i+j)).carrier (D.layer i).carrier := by
  induction j with
  | zero => exact mapsTo_id _
  | succ j ih =>
    intro z hz
    rw [iterate_succ_apply]
    apply ih
    rw [← D.link (i+j)]
    exact subset_closure (mem_image_of_mem f hz)

theorem distinct (hd : TotallyDense f x) : Injective (fun i => (D.layer i).carrier) := by
  by_contra hn
  obtain ⟨i,p,hp,he⟩ := repeat_pair hn
  change (D.layer (p+i)).carrier = (D.layer i).carrier at he
  rw [Nat.add_comm] at he
  have hm := D.maps i p
  rw [he] at hm
  exact (D.layer i).not_periodic hd hp hm

/-- A single increasing sequence works simultaneously for every fixed depth.
The stronger conclusion holds at every index j ≥ i, with no hidden threshold. -/
theorem diagonal :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ j, j ≤ n j ∧
      ∀ i ≤ j, f^[n j - i] x ∈ (D.layer i).carrier := by
  have hit (j N : ℕ) : ∃ m ≥ N, f^[m] x ∈ (D.layer j).carrier :=
    frequently_atTop.mp (D.layer j).minimal.hits N
  choose m hm hmem using hit
  let a : ℕ → ℕ := Nat.rec (m 0 0) (fun i r => m (i+1) r)
  have ha (j : ℕ) : f^[a j] x ∈ (D.layer j).carrier := by
    cases j with
    | zero => exact hmem 0 0
    | succ i => exact hmem (i+1) (a i)
  refine ⟨fun j => a j+j,strictMono_nat_of_lt_succ ?_,fun j => ⟨by dsimp; omega,?_⟩⟩
  · intro i
    have : a i ≤ a (i+1) := hm (i+1) (a i)
    omega
  · intro i hi
    have hm' := D.maps i (j-i)
    rw [Nat.add_sub_of_le hi] at hm'
    dsimp only
    rw [show a j+j-i = j-i+a j by omega, iterate_add_apply]
    exact hm' (ha j)

end Chain

theorem Obstruction.backward [NoetherianSpace X] {Z C : IrreducibleCloseds X}
    (h : Obstruction f x Y Z C) (hf : Continuous f) :
    ∃ D : Chain f x, (D.layer 0).carrier = (C : Set X) ∧
      Injective (fun i => (D.layer i).carrier) := by
  have hs : (C : Set X) ⊂ hull f x := by rw [← h.support]; exact h.strict
  let A : Layer f x := ⟨C,h.target,hs⟩
  obtain ⟨D,hD⟩ := A.chain hf h.dense
  exact ⟨D,by rw [hD],D.distinct h.dense⟩

end DML
