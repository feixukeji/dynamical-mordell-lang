module

public import TestExtension

/-! Tests on an arbitrary algebraic extension. Take the directed limit over
finite sets of coefficients. Only ground-field elements satisfy Northcott. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Filter Set IntermediateField OAI.NumberTheory.Transcendence.Arith

structure Geometric (K E L : Type) [Field K] [Field E] [Algebra K E] [Field L] [CharZero L] where
  I : Type
  large : Filter I
  [proper : large.NeBot]
  e : I → E → L
  w : I → ℝ
  one_le : ∀ i, 1 ≤ w i
  zero : ∀ᶠ i in large, e i 0 = 0
  one : ∀ᶠ i in large, e i 1 = 1
  add : ∀ x y, ∀ᶠ i in large, e i (x+y) = e i x + e i y
  mul : ∀ x y, ∀ᶠ i in large, e i (x*y) = e i x * e i y
  bound : ∀ x : K, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in large, height (e i (algebraMap K E x)) ≤ C * w i
  northcott : ∀ C : ℝ, {x : K | ∀ᶠ i in large,
    height (e i (algebraMap K E x)) ≤ C * w i}.Finite

attribute [instance] Geometric.proper

namespace Tests
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    [Algebra.IsAlgebraic ℚ L] (s : Tests K L)
    (E : Type) [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]

private def retract (F : IntermediateField K E) (x : E) : F :=
  open Classical in if h : x ∈ F then ⟨x,h⟩ else 0

omit [CharZero K] [Algebra.IsAlgebraic K E] in
private theorem retract_eq (F : IntermediateField K E) (x : F) : retract E F x.val = x := by
  simp [retract,x.property]

include s in
theorem geometric_extension : Nonempty (Geometric K E L) := by
  classical
  let F := fun u : Finset E => IntermediateField.adjoin K (u : Set E)
  have fd (u : Finset E) : FiniteDimensional K (F u) :=
    finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  choose a ha using fun u : Finset E => s.finite_extension (F u)
  let I := Σ u : Finset E, (a u).I
  let f : Filter I := (atTop : Filter (Finset E)).bind fun u =>
    Filter.map (Sigma.mk u) (a u).large
  have hf (p : I → Prop) : (∀ᶠ i in f, p i) ↔ ∀ᶠ u in (atTop : Filter (Finset E)),
      ∀ᶠ j in (a u).large, p ⟨u,j⟩ := by
    simp only [f,eventually_bind,eventually_map]
  let e := fun i : I => fun x => (a i.1).e i.2 (retract E (F i.1) x)
  let w := fun i : I => (a i.1).w i.2
  have he (u : Finset E) (j : (a u).I) (x : F u) :
      e ⟨u,j⟩ x.val = (a u).e j x := by
    change (a u).e j (retract E (F u) x.val) = _
    rw [retract_eq]
  have base (x : K) (p : L → ℝ → Prop) :
      (∀ᶠ i in f, p (e i (algebraMap K E x)) (w i)) ↔
      (∀ᶠ i in s.large, p (s.e i x) (s.w i)) := by
    rw [hf]
    have hh (u : Finset E) :
        (∀ᶠ j in (a u).large, p (e ⟨u,j⟩ (algebraMap K E x)) (w ⟨u,j⟩)) ↔
        (∀ᶠ i in s.large, p (s.e i x) (s.w i)) := by
      change (∀ᶠ j in (a u).large, p (e ⟨u,j⟩ (algebraMap K (F u) x).val) ((a u).w j)) ↔ _
      simp only [he,ha]
    exact ⟨fun h => (hh h.exists.choose).mp h.exists.choose_spec,
      fun h => Eventually.of_forall fun u => (hh u).mpr h⟩
  have mem (x : E) : ∀ᶠ u in (atTop : Filter (Finset E)), x ∈ F u := by
    filter_upwards [eventually_ge_atTop ({x} : Finset E)] with u hu
    exact subset_adjoin K (u : Set E) (hu (Finset.mem_singleton_self _))
  have : f.NeBot := by
    refine ⟨fun h => ?_⟩
    have h0 : ∀ᶠ _ in f, False := by rw [h]; simp
    obtain ⟨_,hu⟩ := ((hf _).mp h0).exists
    exact hu.exists.choose_spec
  refine ⟨⟨I,f,e,w,fun i => (a i.1).one_le i.2,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hf]
    refine Eventually.of_forall fun u => ?_
    filter_upwards [(a u).zero] with j hj using (he u j 0).trans hj
  · rw [hf]
    refine Eventually.of_forall fun u => ?_
    filter_upwards [(a u).one] with j hj using (he u j 1).trans hj
  · intro x y
    rw [hf]
    filter_upwards [mem x,mem y] with u hx hy
    let r : F u := ⟨x,hx⟩
    let t : F u := ⟨y,hy⟩
    filter_upwards [(a u).add r t] with j hj
    exact (he u j (r+t)).trans (hj.trans (congrArg₂ (· + ·) (he u j r).symm (he u j t).symm))
  · intro x y
    rw [hf]
    filter_upwards [mem x,mem y] with u hx hy
    let r : F u := ⟨x,hx⟩
    let t : F u := ⟨y,hy⟩
    filter_upwards [(a u).mul r t] with j hj
    exact (he u j (r*t)).trans (hj.trans (congrArg₂ (· * ·) (he u j r).symm (he u j t).symm))
  · intro x
    obtain ⟨C,hC,h⟩ := s.bound x
    exact ⟨C,hC,(base x (fun z v => height z ≤ C*v)).mpr h⟩
  · intro C
    exact (s.northcott C).subset fun x h => (base x (fun z v => height z ≤ C*v)).mp h

end Tests

theorem geometric_tests {K : Type} [Field K] [CharZero K]
    (h : (⊤ : IntermediateField ℚ K).FG) :
    Nonempty (Geometric K (AlgebraicClosure K) (AlgebraicClosure ℚ)) := by
  obtain ⟨s⟩ := exists_tests h
  exact s.geometric_extension _

end DML.Specialization
