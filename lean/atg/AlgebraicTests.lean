module

public import AlgebraicValues
public import AlgebraicInterpolation

/-! The Northcott property ascends along a finite simple extension. We
interpolate each representative on all conjugates, with a common weight. -/
@[expose] public noncomputable section
namespace DML.Specialization.Tests
open Polynomial Set Filter OAI.NumberTheory.Transcendence.Arith

variable {K L E : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] [IsAlgClosed L] [Field E] [Algebra K E]
    (s : Tests K L) (b : PowerBasis K E)

theorem alg_finite (A : ℝ) :
    {x | ∀ᶠ y in s.above (minpoly K b.gen), height (s.alg b y x) ≤ A * s.w y.1}.Finite := by
  obtain ⟨B,_,hr⟩ := s.root_bound (minpoly.ne_zero b.isIntegral_gen)
  obtain ⟨C,_,hC⟩ := interpolation_bound b.dim
  let D := max 1 (max A B)
  have hd : 1 ≤ D := le_max_left ..
  have hA : A ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hB : B ≤ D := (le_max_right ..).trans (le_max_right ..)
  have hm := minpoly.monic b.isIntegral_gen
  have hs := (minpoly.irreducible b.isIntegral_gen).separable
  refine ((finite_polynomials b.dim (s.northcott (C*D))).preimage
    (f := rep b) (rep_injective b).injOn).subset ?_
  intro x hx
  refine ⟨(rep_degree b x).le,?_⟩
  intro j
  change ∀ᶠ y in s.above (minpoly K b.gen), height (s.alg b y x) ≤ A * s.w y.1 at hx
  change ∀ᶠ i in s.large, height (s.e i ((rep b x).coeff j)) ≤ C * D * s.w i
  filter_upwards [s.roots hm hs b.natDegree_minpoly,hr,s.above_iff.mp hx,s.coeff (rep b x)]
    with i hi hri hxi he
  obtain ⟨t,ht,ht'⟩ := hi
  rw [← he,mul_assoc]
  exact hC ((s.degree_le i _).trans_lt (rep_degree b x)) ht
    (one_le_mul_of_one_le_of_one_le hd (s.one_le i))
    (fun k => (hri _ (ht' k)).trans (mul_le_mul_of_nonneg_right hB (s.nonneg i)))
    (fun k => (hxi _ (ht' k)).trans (mul_le_mul_of_nonneg_right hA (s.nonneg i))) j

def algebraic : Tests E L where
  I := s.I × L
  large := s.above (minpoly K b.gen)
  proper := s.above_proper (minpoly.monic b.isIntegral_gen)
    (minpoly.irreducible b.isIntegral_gen).separable (b.natDegree_minpoly.symm ▸ b.dim_pos)
  e := s.alg b
  w y := s.w y.1
  one_le y := s.one_le y.1
  zero := s.alg_zero b
  one := s.alg_one b
  add := s.alg_add b
  mul := s.alg_mul b
  bound := s.alg_bound b
  northcott := s.alg_finite b

end DML.Specialization.Tests
