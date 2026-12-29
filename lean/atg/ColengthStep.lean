module

public import JetMinimal
public import LinearApproximation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A lower bound on the number of independent conditions required
to force valuation ≥ N. A finite-dimensional test is allowed to impose
extra conditions. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
open Module

def OrderCost (K : Type) [Field K] [Algebra K F] (V : AddValuation F (WithTop ℤ))
    (z : Fin 2 → F) (β : ℕ) : Prop :=
  ∀ (N : ℕ) {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (f : Poly K →ₗ[K] U), (∀ P, f P = 0 → ↑(N:ℤ) ≤ V (aeval z P)) →
    N^2 ≤ 2 * β * finrank K U

theorem jet_rank {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (f : Poly K →ₗ[K] U) (L : Poly K →ₗ[K] Poly K) (r : ℕ)
    (hf : ∀ p, f p = 0 → jet K r p = 0) (hL : ∀ p, jet K r (L p) = 0) :
    r^2 + 2 * finrank K (f.comp L).range ≤ 2 * finrank K U := by
  let M := (f.comp L).range
  let g := (f.comp (assemble K r)).coprod M.subtype
  have hi : Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    rintro ⟨a,⟨b,⟨p,rfl⟩⟩⟩ he
    change f (assemble K r a) + f (L p) = 0 at he
    rw [← map_add] at he
    have e := hf _ he
    rw [map_add,hL,add_zero,jet_assemble] at e
    subst a
    rw [map_zero,zero_add] at he
    exact Prod.ext rfl (Subtype.ext he)
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,finrank_pi] at hdim
  have h := triangle_card r
  change r^2 + 2 * finrank K M ≤ _
  nlinarith

theorem colength_arithmetic (r l N β c n : ℕ) (hr : r^2 + 2*c ≤ 2*n)
    (ht : (N-r*l)^2 ≤ 2*β*c) : N^2 ≤ 2*(l^2+β)*n := by
  apply le_trans _ (show (l^2+β)*(r^2+2*c) ≤ 2*(l^2+β)*n by
    convert Nat.mul_le_mul_left (l^2+β) hr using 1
    ring)
  by_cases h : N ≤ r*l
  · exact (Nat.pow_le_pow_left h 2).trans (by nlinarith)
  let k := N-r*l
  have he : N = r*l + k := (Nat.add_sub_of_le (le_of_not_ge h)).symm
  have hk : k^2 ≤ 2*β*c := ht
  have hcross : 2*(r*l*k) ≤ β*r^2 + l^2*(2*c) := by
    have hsq : (2*(r*l*k))^2 ≤ (β*r^2 + l^2*(2*c))^2 := by
      have hm := Nat.mul_le_mul_left (4*r^2*l^2) hk
      have ha := sq_nonneg ((β:ℤ)*r^2-l^2*(2*c))
      zify at hm ⊢
      nlinarith only [hm,ha]
    by_contra! hlt
    exact hsq.not_gt (Nat.pow_lt_pow_left hlt (by decide))
  rw [he]
  nlinarith only [hcross,hk]

end DML.Eigen
