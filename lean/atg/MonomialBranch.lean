module

public import HeavyCoordinate
public import MonomialCluster
public import IrrationalEigen
public import ClusterSeries
import Mathlib.Tactic.FinCases

/-! Consequences in a monomial chart. A nonstandard pair of primitive
weights violates the nef bound in the original plane coordinates.
For a degree-bounded pullback an irrational heavy coordinate already
forces a pure power. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace PrimitiveModel

variable {z : Fin 2 → F} {φ : F →ₐ[K] F} {d : ℕ} (M : PrimitiveModel K z φ d)

theorem cluster : Cluster K M.W z (M.m*M.n) (M.m+M.n-1) := by
  have eq : ![z 0,z 1] = z := by funext i; fin_cases i <;> rfl
  have h := cluster_of_blowPath (K := K) M.W M.path M.hx M.hy M.coord₀ M.coord₁
  rwa [eq] at h

theorem nef_standard {s : ℝ} (hs : s^2 = (M.m:ℝ)*M.n)
    (hb : SlopeBound K z M.W s) : M.m = 1 ∧ M.n = 1 := by
  have hm := hb (X 0) (X_ne_zero _) M.m (by rw [aeval_X,M.coord₀])
  have hn := hb (X 1) (X_ne_zero _) M.n (by rw [aeval_X,M.coord₁])
  rw [totalDegree_X,Nat.cast_one,mul_one] at hm hn
  have hm' : 0 < (M.m:ℝ) := Nat.cast_pos.mpr M.hm
  have hn' : 0 < (M.n:ℝ) := Nat.cast_pos.mpr M.hn
  have h₁ : (M.m:ℝ) = s := by nlinarith
  have h₂ : (M.n:ℝ) = s := by nlinarith
  have e : M.m = M.n := Nat.cast_injective (R := ℝ) (h₁.trans h₂.symm)
  have h := M.primitive
  rw [e,Nat.coprime_self] at h
  exact ⟨e.trans h,h⟩

end PrimitiveModel

theorem pure_coordinate {z : Fin 2 → F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}
    (h : Realizes K z w v) (ha : 0 < w.1) (hb : 0 < w.2)
    (φ : F →ₐ[K] F) {d : ℕ} (hd : 0 < d)
    (he : ∀ i, v (φ (z i)) = d • v (z i))
    (P Q : Fin 2 → Poly K) (hdeg : ∀ i, (P i).totalDegree ≤ d)
    (hφ : ∀ i, φ (z i) = aeval z (P i) / aeval z (Q i)) :
    ∃ (j : Fin 2) (c : K), c ≠ 0 ∧ P j = C c * X j ^ d ∧
      ∀ y : Fin 2 → K, aeval y (P j) = 0 ↔ y j = 0 := by
  have ne : w.1 ≠ w.2 := fun e => different_weights v h.first h.second h.indep
    (by rw [h.first,h.second,e])
  obtain ⟨j,hj,hmax⟩ : ∃ j : Fin 2, 0 < ![w.1,w.2] j ∧
      ∀ k : Fin 2, k ≠ j → ![w.1,w.2] k < ![w.1,w.2] j := by
    rcases lt_or_gt_of_ne ne with hl|hl
    · exact ⟨1,hb,by intro k; fin_cases k <;> simp [hl]⟩
    · exact ⟨0,ha,by intro k; fin_cases k <;> simp [hl]⟩
  have hj' : v (z j) = ↑(![w.1,w.2] j) := by fin_cases j; exact h.first; exact h.second
  have hne : φ (z j) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr
    (v.ne_top_iff.mp (by rw [hj']; exact WithTop.coe_ne_top))
  have hp : P j ≠ 0 := fun e => hne (by rw [hφ,e,map_zero,zero_div])
  have hq : Q j ≠ 0 := fun e => hne (by rw [hφ,e,map_zero,div_zero])
  have hv (A : Poly K) (hn : A ≠ 0) :
      v (aeval z A) = ↑(weight w A hn) :=
    monomial_values v h.trivial z w h.first h.second h.indep A hn
  have he' := he j
  rw [hφ,v.map_div,hv _ hp,hv _ hq,hj',← WithTop.coe_nsmul,nsmul_eq_mul] at he'
  have eq : weight w (P j) hp - weight w (Q j) hq = (d:ℝ) * ![w.1,w.2] j :=
    WithTop.coe_inj.mp he'
  have hpos : 0 ≤ weight w (Q j) hq := by
    apply Finset.le_inf'
    intro i _
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) ha.le) (mul_nonneg (Nat.cast_nonneg _) hb.le)
  obtain ⟨c,hc,e⟩ := heavy_coordinate w j hj hmax d _ hp (hdeg j) (by linarith)
  exact ⟨j,c,hc,e,fun y => by simp [e,hc,hd.ne']⟩

end DML.Eigen
