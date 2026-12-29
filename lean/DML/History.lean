module

public import DML.AffineCycle
public import Mathlib.Topology.Compactness.Compact

/-! Compactness and coherent predecessors for the local backward criterion. -/
@[expose] public section
namespace DML.Local
open Function Set Filter
open scoped Topology

variable {S : Type*} {G : S → S}

def History (G : S → S) := {z : ℕ → S // ∀ n, G (z (n+1)) = z n}

namespace History

def atDepth (i : ℕ) (z : History G) : S := z.val i

def advance (z : History G) : History G :=
  ⟨fun n => G (z.val n), fun n => congrArg G (z.property n)⟩

theorem forward (z : History G) (i n : ℕ) :
    atDepth i (advance^[n] z) = G^[n] (atDepth i z) :=
  (show Semiconj (atDepth i) advance G from fun _ => rfl).iterate_right n z

theorem rewind (z : History G) (i m : ℕ) :
    G^[m] (atDepth (i+m) z) = atDepth i z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply,← Nat.add_assoc,
      show G (atDepth (i+m+1) z) = atDepth (i+m) z from z.property (i+m)]
    exact ih

/-- Arbitrarily deep preimages in a compact Hausdorff space can be made
compatible, with no bound on the fiber cardinalities. -/
theorem exists_of_depth [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (hG : Continuous G) (x : S) (hx : ∀ n : ℕ, ∃ y, G^[n] y = x) :
    ∃ z : History G, atDepth 0 z = x := by
  let T (n : ℕ) : Set (ℕ → S) := {w | w 0 = x} ∩
      ⋂ i < n, {w | G (w (i+1)) = w i}
  have hc (n) : IsClosed (T n) :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (hG.comp (continuous_apply _)) (continuous_apply _))
  have hne (n) : (T n).Nonempty := by
    obtain ⟨y,hy⟩ := hx n
    refine ⟨fun i => G^[n-i] y,hy,mem_iInter.mpr fun i =>
      mem_iInter.mpr fun hi => ?_⟩
    change G (G^[n-(i+1)] y) = G^[n-i] y
    rw [← iterate_succ_apply' G _ y,show (n-(i+1)).succ = n-i by omega]
  have hsub (n) : T (n+1) ⊆ T n := by
    intro w hw
    exact ⟨hw.1,mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      mem_iInter.mp (mem_iInter.mp hw.2 i) (by omega)⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hsub hne (hc 0).isCompact hc
  have step (i) : G (w (i+1)) = w i :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hw (i+1)).2 i) (by omega)
  exact ⟨⟨w,step⟩,(mem_iInter.mp hw 0).1⟩

end History

theorem Expr.pull {K ι τ T : Type*} [NormedField K] {v : ι → S → K}
    {w : τ → T → K} (g : T → S) (hv : ∀ i, Expr w (fun y => v i (g y)))
    {F : S → K} (h : Expr v F) : Expr w (fun y => F (g y)) := by
  induction h with
  | const c hc => exact .const c hc
  | coord i => exact hv i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | lim s _ hs ih => exact .lim (fun n y => s n (g y)) ih (fun y => hs (g y))

end DML.Local
