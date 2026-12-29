module

public import DML.Components

/-! The topological part of the quasi-projective surface theorem.
Height here is the Krull dimension of a closed irreducible subset. -/
@[expose] public section
namespace DML
open Function TopologicalSpace Set Filter Order
variable {X : Type*} [TopologicalSpace X] [T0Space X] {f : X → X} {x : X} {Y : Set X}

theorem height_positive (C : IrreducibleCloseds X) (h : Often f x C)
    (hi : Injective (fun n : ℕ => f^[n] x)) : 1 ≤ height C := by
  obtain ⟨i,hiC⟩ := h.exists
  obtain ⟨j,hj,hjC⟩ := frequently_atTop.mp h (i+1)
  have hne : f^[i] x ≠ f^[j] x := fun he => (show i ≠ j by omega) (hi he)
  have lt : ∃ A : IrreducibleCloseds X, A < C := by
    by_contra! hn
    have he (z : X) (hz : z ∈ C) : closure {z} = (C : Set X) := by
      let A : IrreducibleCloseds X :=
        ⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩
      have hle : A ≤ C := closure_minimal (singleton_subset_iff.mpr hz) C.isClosed
      have hac := hle.eq_or_lt.resolve_right (hn A)
      exact congrArg (fun T : IrreducibleCloseds X => (T : Set X)) hac
    have heq := (he _ hiC).trans (he _ hjC).symm
    exact hne ((specializes_iff_closure_subset.mpr heq.ge).antisymm
      (specializes_iff_closure_subset.mpr heq.le)).eq
  obtain ⟨A,hA⟩ := lt
  exact le_trans (le_add_self : 1 ≤ height A + 1) (height_add_one_le hA)

/-- A counterexample forces a strict chain of irreducible closed sets.
The smaller set is actually visited at arbitrarily late times. -/
structure Obstruction (f : X → X) (x : X) (Y : Set X)
    (Z C : IrreducibleCloseds X) : Prop where
  support : (Z : Set X) = hull f x
  curve : (C : Set X) ⊆ Y
  strict : C < Z
  dense : TotallyDense f x
  distinct : Injective (fun n : ℕ => f^[n] x)
  target : MinimalTarget f x C
  bad : ¬ Visits f x Y

variable [NoetherianSpace X]

omit [T0Space X] in
theorem obstruction_of_bad (hf : Continuous f) (hy : IsClosed Y) (hb : ¬Visits f x Y) :
    ∃ k m : ℕ, 0 < k ∧ ∃ Z C : IrreducibleCloseds X,
      Obstruction (f^[k]) (f^[m] x) Y Z C := by
  obtain ⟨k,m,hk,hn,hd⟩ := dense_bad hf hb
  let g := f^[k]
  let y := f^[m] x
  let Z : IrreducibleCloseds X :=
    ⟨hull g y,hd.irreducible (hf.iterate k),isClosed_closure⟩
  have hit : Often g y (Y ∩ Z) := by
    have ho : Often g y Y := fun h => hn (PeriodicTail.of_eventually_not h)
    exact ho.mono fun n h => ⟨h,in_hull g y n⟩
  obtain ⟨C,hC,ht⟩ := minimal_target (hy.inter Z.isClosed) hit
  refine ⟨k,m,hk,Z,⟨C,ht.irreducible,ht.closed⟩,rfl,hC.trans inter_subset_left,
    lt_of_le_not_ge (hC.trans inter_subset_right) ?_,hd,Visits.injective_of_not hn,ht,hn⟩
  intro hzc
  have all (n : ℕ) : g^[n] y ∈ Y := (hC (hzc (in_hull g y n))).1
  exact hn ⟨1,Nat.zero_lt_one,Eventually.of_forall fun n => iff_of_true (all _) (all _)⟩

omit [NoetherianSpace X] in
theorem Obstruction.dimension {Z C : IrreducibleCloseds X} (h : Obstruction f x Y Z C) :
    1 ≤ height C ∧ 2 ≤ height Z := by
  have hc := height_positive C h.target.hits h.distinct
  exact ⟨hc,(add_le_add_left hc 1).trans (height_add_one_le h.strict)⟩

/-- Unconditional DML for continuous endomorphisms in dimension at most one. -/
theorem curve_dml (hdim : topologicalKrullDim X ≤ 1)
    (hf : Continuous f) (x : X) (hy : IsClosed Y) : Visits f x Y := by
  by_contra hb
  obtain ⟨_,_,_,Z,_,h⟩ := obstruction_of_bad hf hy hb
  have hle : height Z ≤ 1 := WithBot.coe_le_coe.mp ((height_le_krullDim Z).trans hdim)
  exact (show ¬(2 : ℕ∞) ≤ 1 by decide) (h.dimension.2.trans hle)

omit [NoetherianSpace X] in
theorem surface_heights (hdim : topologicalKrullDim X ≤ 2)
    {Z C : IrreducibleCloseds X} (h : Obstruction f x Y Z C) :
    height Z = 2 ∧ height C = 1 := by
  have hle : height Z ≤ 2 := WithBot.coe_le_coe.mp ((height_le_krullDim Z).trans hdim)
  refine ⟨le_antisymm hle h.dimension.2,le_antisymm ?_ h.dimension.1⟩
  have he : height C + 1 ≤ 2 := (height_add_one_le h.strict).trans hle
  by_contra! hlt
  have h2 : 2 ≤ height C := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr hlt
  exact (show ¬(2 : ℕ∞) + 1 ≤ 2 by decide) ((add_le_add_left h2 1).trans he)

omit [NoetherianSpace X] [T0Space X] in
theorem maximal_surface (hdim : topologicalKrullDim X ≤ 2)
    {Z : IrreducibleCloseds X} (hz : 2 ≤ height Z)
    {T : IrreducibleCloseds X} (hzt : Z ≤ T) : Z = T := by
  apply hzt.eq_or_lt.resolve_right
  intro h
  have ht : height T ≤ 2 := WithBot.coe_le_coe.mp ((height_le_krullDim T).trans hdim)
  exact (show ¬(2 : ℕ∞) + 1 ≤ 2 by decide)
    (((add_le_add_left hz 1).trans (height_add_one_le h)).trans ht)

/-- On an irreducible surface every nondense orbit already satisfies DML. -/
theorem nondense_dml [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 2)
    (hf : Continuous f) (hx : hull f x ≠ univ) (hy : IsClosed Y) : Visits f x Y := by
  by_contra hb
  obtain ⟨k,m,_,Z,C,h⟩ := obstruction_of_bad hf hy hb
  let T : IrreducibleCloseds X := ⟨univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  have he : Z = T := maximal_surface hdim h.dimension.2 (subset_univ _)
  apply hx
  apply eq_univ_of_univ_subset
  have hs : (Z : Set X) ⊆ hull f x := h.support.symm ▸ sub_hull f x k m
  rw [he] at hs
  exact hs

end DML
