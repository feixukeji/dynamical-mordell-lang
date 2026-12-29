module

public import PencilNorthcott

/-! A system of algebraic specializations. Each fixed finite computation is
respected on a large set. The large set is allowed to depend on the computation.
The height of a coefficient is tested relative to a single common weight. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Set Filter OAI.NumberTheory.Transcendence.Arith

structure Tests (K L : Type) [Field K] [Field L] [CharZero L] where
  I : Type
  large : Filter I
  [proper : large.NeBot]
  e : I → K → L
  w : I → ℝ
  one_le : ∀ i, 1 ≤ w i
  zero : ∀ᶠ i in large, e i 0 = 0
  one : ∀ᶠ i in large, e i 1 = 1
  add : ∀ x y, ∀ᶠ i in large, e i (x+y) = e i x + e i y
  mul : ∀ x y, ∀ᶠ i in large, e i (x*y) = e i x * e i y
  bound : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in large, height (e i x) ≤ C * w i
  northcott : ∀ C : ℝ, {x | ∀ᶠ i in large, height (e i x) ≤ C * w i}.Finite

attribute [instance] Tests.proper

namespace Tests
variable {K L : Type} [Field K] [Field L] [CharZero L]

def numberField [NumberField K] (σ : K →+* L) : Tests K L where
  I := Unit
  large := ⊤
  e _ := σ
  w _ := 1
  one_le _ := le_rfl
  zero := Eventually.of_forall fun _ => map_zero σ
  one := Eventually.of_forall fun _ => map_one σ
  add x y := Eventually.of_forall fun _ => map_add σ x y
  mul x y := Eventually.of_forall fun _ => map_mul σ x y
  bound x := ⟨height (σ x),height_nonneg _,Eventually.of_forall fun _ => by rw [mul_one]⟩
  northcott C := (Equations.finite_height C).subset (fun x hx => by
    change ∀ᶠ _ : Unit in ⊤, height (σ x) ≤ C * 1 at hx
    obtain ⟨i,hi⟩ := hx.exists
    simpa only [height_map,mul_one,mem_ofPred_eq] using hi)

variable (s : Tests K L)

def restrict {E : Type} [Field E] (σ : E →+* K) : Tests E L where
  I := s.I
  large := s.large
  e i x := s.e i (σ x)
  w := s.w
  one_le := s.one_le
  zero := by rw [map_zero]; exact s.zero
  one := by rw [map_one]; exact s.one
  add x y := by rw [map_add]; exact s.add _ _
  mul x y := by rw [map_mul]; exact s.mul _ _
  bound x := s.bound _
  northcott C := (s.northcott C).preimage (f := σ) σ.injective.injOn

theorem nonneg (i : s.I) : 0 ≤ s.w i := zero_le_one.trans (s.one_le i)

theorem ne_zero {x : K} (h : x ≠ 0) : ∀ᶠ i in s.large, s.e i x ≠ 0 := by
  filter_upwards [s.mul x x⁻¹,s.one] with i hi ho
  rw [mul_inv_cancel₀ h,ho] at hi
  exact left_ne_zero_of_mul_eq_one hi.symm

theorem sum {J : Type} (u : Finset J) (a : J → K) :
    ∀ᶠ i in s.large, s.e i (∑ j ∈ u, a j) = ∑ j ∈ u, s.e i (a j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using s.zero
  | @insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [ih,s.add (a j) (∑ k ∈ u, a k)] with i h h' using h'.trans (by rw [h])

theorem simultaneous {J : Type} [Fintype J] (v : J → K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in s.large, ∀ j, height (s.e i (v j)) ≤ C * s.w i := by
  choose a ha h using fun j => s.bound (v j)
  refine ⟨∑ j, a j,Finset.sum_nonneg (fun j _ => ha j),eventually_all.mpr ?_⟩
  intro j
  filter_upwards [h j] with i hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ j)) (s.nonneg i))

end Tests
end DML.Specialization
