module

public import ExceptionalPrime
public import ExceptionalRing
public import Mathlib.RingTheory.Derivation.Basic

/-! Derivations integral on both coordinates preserve the local ring
at the generic point of the exceptional line. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

def RegularPair (V : AddValuation F (WithTop ℤ)) (D : Derivation K F F) (z : F) : Prop :=
  0 ≤ V z ∧ 0 ≤ V (D z)

namespace RegularPair
variable {D : Derivation K F F} {x y : F}

theorem add (hx : RegularPair V D x) (hy : RegularPair V D y) : RegularPair V D (x+y) := by
  refine ⟨(le_min hx.1 hy.1).trans (V.map_add ..),?_⟩
  rw [map_add]
  exact (le_min hx.2 hy.2).trans (V.map_add ..)

theorem mul (hx : RegularPair V D x) (hy : RegularPair V D y) : RegularPair V D (x*y) := by
  constructor
  · rw [V.map_mul]; exact add_nonneg hx.1 hy.1
  rw [D.leibniz,smul_eq_mul,smul_eq_mul]
  apply le_trans _ (V.map_add ..)
  rw [V.map_mul,V.map_mul]
  exact le_min (add_nonneg hx.1 hy.2) (add_nonneg hy.1 hx.2)

theorem div (hx : RegularPair V D x) (hy : RegularPair V D y) (h : V y = 0) :
    RegularPair V D (x/y) := by
  have hn := V.ne_top_iff.mp (show V y ≠ ⊤ by rw [h]; exact WithTop.coe_ne_top)
  have h0 : 0 ≤ V (x/y) := by rw [V.map_div,h,sub_zero]; exact hx.1
  have e : y * D (x/y) = D x - (x/y) * D y := by
    rw [eq_sub_iff_add_eq,← smul_eq_mul,← smul_eq_mul,← D.leibniz,mul_div_cancel₀ _ hn]
  refine ⟨h0,?_⟩
  rw [← zero_add (V (D _)),← h,← V.map_mul,e,h]
  exact (le_min hx.2 (by rw [V.map_mul]; exact add_nonneg h0 hy.2)).trans (V.map_sub ..)

theorem poly {R : Type} [CommRing R] (g : Polynomial R →+* F)
    (hc : ∀ c, RegularPair V D (g (Polynomial.C c))) (hx : RegularPair V D (g Polynomial.X))
    (p : Polynomial R) : RegularPair V D (g p) := by
  induction p using Polynomial.induction_on with
  | C c => exact hc c
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c ih => rw [pow_succ,← mul_assoc,map_mul]; exact ih.mul hx

end RegularPair

theorem derivative_integral (x y : F) (h : IntermediateField.adjoin K ({x,y} : Set F) = ⊤)
    (hy : V y = 1) (hr : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval (x/y) P) = 0)
    (D : Derivation K F F) (h₀ : 0 ≤ V (D (x/y))) (h₁ : 0 ≤ V (D y))
    (a : F) (ha : 0 ≤ V a) : 0 ≤ V (D a) := by
  have below (P : Polynomial K) : 0 ≤ V (Polynomial.aeval (x/y) P) := by
    by_cases hP : P = 0
    · simp [hP]
    exact (hr P hP).ge
  have hc (P : Polynomial K) : RegularPair V D (Polynomial.aeval (x/y) P) := by
    apply RegularPair.poly (Polynomial.aeval (x/y)).toRingHom
    · intro c
      refine ⟨below _,?_⟩
      change 0 ≤ V (D (Polynomial.aeval (x/y) (Polynomial.C c)))
      rw [Polynomial.aeval_C,D.map_algebraMap,V.map_zero]; exact le_top
    · refine ⟨below _,?_⟩
      change 0 ≤ V (D (Polynomial.aeval (x/y) Polynomial.X))
      rwa [Polynomial.aeval_X]
  let g := evaluateChart (K := K) (x/y) y
  have hg (P) : RegularPair V D (g P) := by
    apply RegularPair.poly
    · intro c
      simpa [g,evaluateChart] using hc c
    · simpa [g,evaluateChart] using
        (show RegularPair V D y from ⟨by rw [hy]; decide,h₁⟩)
  obtain ⟨P,Q,hQ,rfl⟩ := (exceptional_ring V x y h hy hr a).mp ha
  have hz : V (g Q) = 0 := le_antisymm (le_of_not_gt (fun hv =>
    hQ (Ideal.mem_span_singleton.mp ((evaluateChart_pos_iff V y _ hy hr Q).mp hv)))) (hg Q).1
  exact ((hg P).div (hg Q) hz).2

end DML.Eigen
