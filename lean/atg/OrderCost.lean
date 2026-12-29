module

public import ColengthStep
public import LiftEstimate
public import DivisorChart
public import Mathlib.RingTheory.Polynomial.Basic

/-! Estimate the colength of the valuation filtration from below.
Choosing the minimum jet among *all* polynomials above the threshold
allows one to pass to the next chart without any proximity hypothesis. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
open Module
variable {z w : Fin 2 → F} {u t : F} {r l N : ℕ}

theorem tail_estimate {P Q : F} (hu : V u = ↑(l:ℤ))
    (hp : ↑(N:ℤ) ≤ V (u^r * P - Q)) (hq : ↑(N:ℤ) ≤ V Q) (h : r*l ≤ N) :
    ↑((N-r*l:ℕ):ℤ) ≤ V P := by
  have hh := (le_min hp hq).trans (V.map_add _ _)
  rw [sub_add_cancel,V.map_mul,V.map_pow,hu,← WithTop.coe_nsmul,nsmul_eq_mul,
    ← Nat.cast_mul] at hh
  apply (WithTop.add_le_add_iff_left (WithTop.coe_ne_top (a := ((r*l:ℕ):ℤ)))).mp
  rw [← WithTop.coe_add,← Nat.cast_add,Nat.add_sub_of_le h]
  exact hh

theorem order_cost_step {β : ℕ}
    (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (hl : 0 < l) (hu : V u = ↑(l:ℤ)) (ht : 0 ≤ V t)
    (i : Fin 2) (hz : ∀ j, evaluateChart t u (jetSub K i j) = z j)
    (g : Fin 2 → Polynomial (Polynomial K)) (hw : ∀ j, evaluateChart t u (g j) = w j)
    (tail : OrderCost K V w β) : OrderCost K V z (l^2+β) := by
  intro n U _ _ _ f hf
  obtain ⟨p,hne,hp⟩ := poly_kernel_nonzero f
  obtain ⟨k,hmin,q,hq,hq'⟩ := minimum_jet {p | ↑(n:ℤ) ≤ V (aeval z p)}
    ⟨p,hf _ hp,hne⟩
  obtain ⟨L,hL⟩ := linearize_lifts hv (lift_estimate hv hl hu ht i hz g hw q hq (hmin q hq) hq')
  apply colength_arithmetic k l n β (finrank K (f.comp L).range) (finrank K U)
  · exact jet_rank f L k (fun a ha => hmin a (hf a ha)) (fun a => (hL a).1)
  by_cases he : k*l ≤ n
  · apply tail _ (f.comp L).rangeRestrict
    intro P hP
    have heq : f (L P) = 0 := congrArg Subtype.val hP
    exact tail_estimate hu (hL P).2 (hf _ heq) he
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),zero_pow (by decide : 2 ≠ 0)]
    exact Nat.zero_le _

theorem DivisorChart.stop_cost {x y : F} (E : DivisorChart K V x y) :
    OrderCost K V ![x/y,y] 0 := by
  intro n U _ _ _ f hf
  by_cases h : n = 0
  · simp [h]
  exfalso
  let L := (Polynomial.aeval (X (0:Fin 2) : Poly K) : Polynomial K →ₐ[K] Poly K)
  apply (Polynomial.not_finite (R := K))
  apply Module.Finite.of_injective (f.comp L.toLinearMap)
  apply (injective_iff_map_eq_zero _).mpr
  intro P hp
  by_contra hne
  have hv := hf (L P) hp
  change ↑(n:ℤ) ≤ V (aeval ![x/y,y] (Polynomial.aeval (X 0) P)) at hv
  rw [← Polynomial.aeval_algHom_apply,aeval_X] at hv
  change ↑(n:ℤ) ≤ V (Polynomial.aeval (x/y) P) at hv
  rw [E.direction P hne] at hv
  exact h (Nat.eq_zero_of_le_zero (by exact_mod_cast hv))

end DML.Eigen
