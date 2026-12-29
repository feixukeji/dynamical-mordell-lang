module

public import StrictLift
public import JetRemainder
public import ExceptionalOrder
public import IntegralDerivative
import Mathlib.Tactic.Ring

/-! Divide in the blowup chart by the strict transform of a polynomial
of least ordinary order. Up to any prescribed valuation order, every
function in the new chart lifts after multiplying by the exceptional
factor to that ordinary order. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
variable {z w : Fin 2 → F} {u t : F} {r l N : ℕ}

theorem eval_blow (u t : F) (g : Fin 2 → Polynomial (Polynomial K))
    (hg : ∀ j, evaluateChart t u (g j) = z j) (P : Poly K) :
    evaluateChart t u (aeval g P) = aeval z P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evaluateChart,Polynomial.algebraMap_apply]
  | add p q h k => rw [map_add,map_add,map_add,h,k]
  | mul_X p i h => rw [map_mul,map_mul,map_mul,h,aeval_X,aeval_X,hg]

theorem regular_chart (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (hu : 0 ≤ V u) (ht : 0 ≤ V t) (P : Polynomial (Polynomial K)) :
    0 ≤ V (evaluateChart t u P) := by
  let D : Derivation K F F := 0
  have hp (a : F) (h : 0 ≤ V a) : RegularPair V D a := ⟨h,by simp [D]⟩
  have hc (c : K) : RegularPair V D (algebraMap K F c) := by
    apply hp
    by_cases h : c = 0
    · simp [h]
    exact (hv c h).ge
  have hi (Q : Polynomial K) : RegularPair V D (Polynomial.aeval t Q) := by
    apply RegularPair.poly (Polynomial.aeval t).toRingHom
    · intro c; simpa using hc c
    · simpa using hp t ht
  exact (RegularPair.poly (evaluateChart (K := K) t u)
    (fun Q => by simpa [evaluateChart] using hi Q)
    (by simpa [evaluateChart] using hp u hu) P).1

theorem lift_estimate (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (hl : 0 < l) (hu : V u = ↑(l:ℤ)) (ht : 0 ≤ V t)
    (i : Fin 2) (hz : ∀ j, evaluateChart t u (jetSub K i j) = z j)
    (g : Fin 2 → Polynomial (Polynomial K)) (hw : ∀ j, evaluateChart t u (g j) = w j)
    (p : Poly K) (hp : ↑(N:ℤ) ≤ V (aeval z p))
    (h₀ : jet K r p = 0) (h₁ : jet K (r+1) p ≠ 0) (B : Poly K) :
    ∃ q : Poly K, jet K r q = 0 ∧
      ↑(N:ℤ) ≤ V (u^r * aeval w B - aeval z q) := by
  let e := evaluateChart (K := K) t u
  have he : e Polynomial.X = u := by simp [e,evaluateChart]
  have hr (Q) : 0 ≤ V (e Q) := regular_chart hv (by rw [hu]; exact_mod_cast (Nat.zero_le l)) ht Q
  obtain ⟨Q,hQ,hne,hd⟩ := strict_jet p r h₀ h₁ i
  obtain ⟨R,A,H,hR,hh⟩ := jet_remainder Q (aeval g B) hne r hd N
  obtain ⟨q,hq,hq'⟩ := strict_lift r i R hh
  refine ⟨q,hq,?_⟩
  have eq : u^r * e Q = aeval z p := by
    rw [← eval_blow u t _ hz,hQ,map_mul,map_pow]
    exact congrArg (· ^ r * e Q) he.symm
  have eq' : u^r * aeval w B - aeval z q = e A * aeval z p + u^N * (u^r * e H) := by
    rw [← eval_blow u t _ hw,← eval_blow u t _ hz,hR,hq',← eq]
    change u^r * e (R + A * Q + Polynomial.X^N * H) - e (Polynomial.X^r * R) = _
    simp only [map_add,map_mul,map_pow,he]
    ring
  rw [eq']
  apply le_trans _ (V.map_add ..)
  simp only [V.map_mul,V.map_pow,hu]
  refine le_min (hp.trans (le_add_of_nonneg_left (hr A))) ?_
  have hn : (↑(N:ℤ) : WithTop ℤ) ≤ N • (↑(l:ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_nsmul,nsmul_eq_mul,← Nat.cast_mul]
    exact_mod_cast Nat.le_mul_of_pos_right N hl
  exact hn.trans (le_add_of_nonneg_right (add_nonneg
    (nsmul_nonneg (by exact_mod_cast (Nat.zero_le l)) _) (hr H)))

end DML.Eigen
