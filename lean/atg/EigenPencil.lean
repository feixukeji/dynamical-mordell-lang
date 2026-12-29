module

public import RationalPencil
public import ExcessInvariant
public import TowerCoordinates
public import Mathlib.Analysis.Real.Sqrt

/-! From a divisorial eigenvaluation to a relatively algebraically
closed invariant rational subfield, unless an irreducible plane
equation pulls back to a power of itself. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)
    {φ : F →ₐ[K] F} {d : ℕ} (hd : 1 < d)
    (he : ∀ q, V (φ q) = d • V q)
    (g : PlaneExpression ![a,b] V φ d)

include E S in
theorem PointTower.beta_pos (ha : 0 < V a) : 0 < β := by
  cases S with
  | stop => exact (ha.ne E.parameter_value.symm).elim
  | left c hp _ _ => exact Nat.add_pos_left (pow_pos hp _) _
  | right c hp _ _ => exact Nat.add_pos_left (pow_pos hp _) _

variable [CharZero K]
include E S hd he g

theorem invariant_pencil (ha : 0 < V a)
    (hn : ∀ P : Poly K, Prime P → ¬ PowerCurve g P) :
    ∃ (n : ℕ) (B : RationalPencil K φ V), 0 < n ∧ n^2 = β ∧
      A+1 ≤ 3*n ∧ SlopeBound K ![a,b] V (n:ℝ) ∧
      ratioField ![a,b] n E.trivial ≤ IntermediateField.adjoin K {B.r} := by
  let s := Real.sqrt β
  have hβ := S.beta_pos E ha
  have hs : 0 < s := Real.sqrt_pos.2 (Nat.cast_pos.mpr hβ)
  have hs' : s^2 = β := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb := (slope_or_curve E S he g (tower_injective E S) hs hs').resolve_right
    (fun ⟨P,hP,hc⟩ => hn P hP hc)
  have hc := canonical_estimate E S hd he g hs hb
  obtain ⟨n,B,hn',e,hr⟩ := pencil_of_slope E S hd he g hs hs' hb
  rw [e] at hs' hc hb
  exact ⟨n,B,hn',by exact_mod_cast hs',by exact_mod_cast hc,hb,hr⟩

theorem curve_or_pencil [IsAlgClosed K] (ha : 0 < V a) :
    (∃ (P : Poly K) (c : K), Prime P ∧ c ≠ 0 ∧
      φ (aeval ![a,b] P) * (aeval ![a,b] g.Q)^P.totalDegree =
        algebraMap K F c * (aeval ![a,b] P)^d) ∨
    (∃ (r : F) (P Q : Polynomial K), Transcendental K r ∧
      (∀ t : F, IsAlgebraic (IntermediateField.adjoin K {r}) t →
        t ∈ IntermediateField.adjoin K {r}) ∧
      (∀ t ∈ IntermediateField.adjoin K {r}, t ≠ 0 → V t = 0) ∧
      Polynomial.aeval r Q ≠ 0 ∧ φ r = Polynomial.aeval r P / Polynomial.aeval r Q) := by
  by_cases h : ∃ P, Prime P ∧ PowerCurve g P
  · obtain ⟨P,hp,c,hc,e⟩ := h
    exact Or.inl ⟨P,c,hp,hc,e⟩
  obtain ⟨_,B,_⟩ := invariant_pencil E S hd he g ha (fun P hp hc => h ⟨P,hp,hc⟩)
  exact Or.inr ⟨B.r,B.num,B.den,B.transcendental,B.closed,B.trivial,B.denom_ne,B.commutes⟩

end DML.Eigen
