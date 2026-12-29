module

public import DML.Backward
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! Scheme endomorphisms. All points here are scheme points, including
nonclosed points. A field extension may be handled on the base change. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Function Set Order

theorem TotallyDense.dominates {X : Type*} [TopologicalSpace X] {f : X → X} {x : X}
    (hd : TotallyDense f x) (hf : Continuous f) :
    closure (f '' hull f x) = hull f x := by
  refine Subset.antisymm (closure_minimal (hull_maps hf x).image_subset isClosed_closure) ?_
  calc
    hull f x = hull f (f x) := (hd 1 1 Nat.zero_lt_one).symm
    _ ⊆ closure (f '' hull f x) := by
      apply hull_subset isClosed_closure
      intro n
      rw [← iterate_succ_apply,iterate_succ_apply']
      exact subset_closure (mem_image_of_mem f (in_hull f x n))

variable {X : Scheme} [IsNoetherian X] (f : X ⟶ X)

def SchemeDML {X : Scheme} (g : X ⟶ X) : Prop :=
  ∀ (x : X) (Y : Set X), IsClosed Y → Visits g x Y

theorem scheme_curve (hdim : topologicalKrullDim X ≤ 1) : SchemeDML f :=
  fun x _ hy => curve_dml hdim f.continuous x hy

/-- All non-dominant endomorphisms of irreducible Noetherian surfaces. -/
theorem nondominant_surface [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 2)
    (h : ¬ IsDominant f) : SchemeDML f := by
  intro x Y hy
  apply Visits.of_shift 1
  apply nondense_dml hdim f.continuous _ hy
  intro he
  apply h
  refine ⟨denseRange_iff_closure_range.mpr (eq_univ_of_univ_subset ?_)⟩
  rw [← he]
  apply hull_subset isClosed_closure
  intro n
  rw [← iterate_add_apply, iterate_succ_apply']
  exact subset_closure (mem_range_self _)

omit [AlgebraicGeometry.IsNoetherian X] in
/-- The support of a bad return is a full two-dimensional component, even
for reducible or nonreduced schemes. -/
theorem surface_component (hdim : topologicalKrullDim X ≤ 2)
    {Z : IrreducibleCloseds X} (hz : 2 ≤ height Z) :
    (Z : Set X) ∈ irreducibleComponents X := by
  refine ⟨Z.isIrreducible,fun T ht hs => ?_⟩
  let A : IrreducibleCloseds X := ⟨closure T,ht.closure,isClosed_closure⟩
  have e : Z = A := maximal_surface hdim hz (hs.trans subset_closure)
  rw [e]
  exact subset_closure

/-- Necessary conditions for failure of Theorem 1.1. No geometric exclusion
of such an infinite chain is assumed in this theorem. -/
theorem scheme_obstruction (hdim : topologicalKrullDim X ≤ 2)
    {x : X} {Y : Set X} (hy : IsClosed Y) (hb : ¬ Visits f x Y) :
    ∃ k m : ℕ, 0 < k ∧
      let g := (⇑f)^[k]
      let y := (⇑f)^[m] x
      ∃ (Z : IrreducibleCloseds X) (D : Chain g y) (n : ℕ → ℕ),
        (Z : Set X) ∈ irreducibleComponents X ∧ height Z = 2 ∧
        closure (g '' Z) = Z ∧ hull g y = Z ∧ TotallyDense g y ∧
        Injective (fun i : ℕ => g^[i] y) ∧
        (D.layer 0).carrier ⊆ Y ∧
        Injective (fun i => (D.layer i).carrier) ∧
        (∀ i, height (D.layer i).closed = 1) ∧
        StrictMono n ∧ ∀ j, j ≤ n j ∧
          ∀ i ≤ j, g^[n j-i] y ∈ (D.layer i).carrier := by
  obtain ⟨k,m,hk,Z,C,h⟩ := obstruction_of_bad f.continuous hy hb
  obtain ⟨D,h0,hd⟩ := h.backward (f.continuous.iterate k)
  obtain ⟨n,hn,hdiag⟩ := D.diagonal
  refine ⟨k,m,hk,Z,D,n,surface_component hdim h.dimension.2,
    (surface_heights hdim h).1,?_,h.support.symm,h.dense,h.distinct,
    h0.le.trans h.curve,hd,fun i => (D.layer i).height_one hdim
      (f.continuous.iterate k) h.dense h.distinct,hn,hdiag⟩
  rw [h.support]
  exact h.dense.dominates (f.continuous.iterate k)

end DML
