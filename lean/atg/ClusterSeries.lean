module

public import ClusterConditions
public import NefIntegral
import Mathlib.Tactic.Positivity

/-! A linear-conditions proof of integrality of the nef slope. The
growth estimate counts actual polynomials of bounded degree. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {V : AddValuation F (WithTop ℤ)}
open Module

variable {z : Fin 2 → F} {β A : ℕ} (T : Cluster K V z β A)
    (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)

def SlopeBound (K : Type) [Field K] [Algebra K F] (z : Fin 2 → F)
    (V : AddValuation F (WithTop ℤ)) (s : ℝ) : Prop :=
  ∀ P : Poly K, P ≠ 0 → ∀ j : ℕ, ↑(j:ℤ) ≤ V (aeval z P) → (j:ℝ) ≤ s * P.totalDegree

def HasSeries (K : Type) [Field K] [Algebra K F] (z : Fin 2 → F)
    (V : AddValuation F (WithTop ℤ)) (k order r : ℕ) : Prop :=
  ∃ W : Submodule K (Triangle (k+1) → K), r ≤ finrank K W ∧
    ∀ p ∈ W, ↑(order:ℤ) ≤ V (aeval z (assemble K (k+1) p))

include T hv

theorem Cluster.system {k m r : ℕ}
    (h : 2*r + m^2 * β + m * A ≤ (k+1)*(k+2)) :
    HasSeries K z V k (m*β) r := by
  obtain ⟨U,_,_,_,L,hr,hL⟩ := T.plane_conditions hv m k
  refine ⟨L.ker,kernel_lower L r ?_,fun p hp => hL p hp⟩
  rw [finrank_pi]
  have hcard : 2 * Fintype.card (Triangle (k+1)) = (k+1)*(k+2) := triangle_card _
  omega

theorem Cluster.dimension_bound {s : ℝ} (hs : 0 < s) (hs2 : s^2 = β)
    (bound : SlopeBound K z V s) (m k : ℕ) (hlt : (k:ℝ) < m*s) :
    (k:ℝ)^2-(m:ℝ)^2*β+3*k-m*A ≤ 0 := by
  obtain ⟨U,_,_,_,L,hr,hL⟩ := T.plane_conditions hv m k
  have hinj : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p he
    by_contra hn
    have hp := (map_ne_zero_iff _ (assemble_injective K (k+1))).mpr hn
    have h := bound _ hp (m*β) (hL p he)
    have hdeg : (assemble K (k+1) p).totalDegree ≤ k := assemble_totalDegree K _ _
    have hle := h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) hs.le)
    rw [Nat.cast_mul,← hs2] at hle
    linarith [mul_lt_mul_of_pos_left hlt hs]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi] at hdim
  have hcount : (k+1)*(k+2) ≤ m^2 * β + m * A := by
    have hcard : 2 * Fintype.card (Triangle (k+1)) = (k+1)*(k+2) := triangle_card _
    omega
  have hreal : ((k:ℝ)+1)*(k+2) ≤ (m:ℝ)^2 * β + m * A := by exact_mod_cast hcount
  linarith

theorem Cluster.series {s : ℝ} (hs : 0 < s) (hs2 : s^2 = β)
    (bound : SlopeBound K z V s) (ha : (A:ℝ)+1 ≤ 3*s) :
    ∃ n : ℕ, 0 < n ∧ s = n ∧ ∀ m : ℕ,
      HasSeries K z V (2*m*n) (2*m*β) (m+1) := by
  obtain ⟨n,hn,he,hgrowth⟩ := nef_integral hs hs2 ha (T.dimension_bound hv hs hs2 bound)
  refine ⟨n,hn,he,fun m => T.system hv ?_⟩
  have h := hgrowth (2*m)
  push_cast at h
  have he' : 2*((m:ℝ)+1)+(2*m)^2*β + 2*m*A ≤ (2*m*n+1)*(2*m*n+2) := by linarith
  exact_mod_cast he'

end DML.Eigen
