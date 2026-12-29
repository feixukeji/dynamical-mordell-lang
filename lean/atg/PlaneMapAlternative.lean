module

public import EigenPencil
public import TranslatedCharts

/-! A coordinate-level alternative with no assumptions on a resolution,
intersection pairing, canonical divisor or linear system. The starting
irrational valuation needs to satisfy two scalar identities only. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

theorem constant_value {z : Fin 2 → F}
    (ht : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (hz : ∀ i, 0 < V (z i)) (P : Poly K) (hP : constantCoeff P ≠ 0) :
    V (aeval z P) = 0 := by
  have h (Q : Poly K) : 0 < V (aeval z Q - algebraMap K F (constantCoeff Q)) := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C,constantCoeff_C,sub_self,V.map_zero]
      exact WithTop.coe_lt_top _
    | add p q hp hq =>
      rw [map_add,map_add,map_add,add_sub_add_comm]
      exact (lt_min hp hq).trans_le (V.map_add ..)
    | mul_X p i _ =>
      rw [map_mul,map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero,aeval_X,V.map_mul]
      exact (hz i).trans_le (le_add_of_nonneg_left
        (chart_nonnegative ht (fun j => (hz j).le) p))
  have hh := h P
  have he := ht _ hP
  have hn : V (aeval z P - algebraMap K F (constantCoeff P)) ≠
      V (algebraMap K F (constantCoeff P)) := by rw [he]; exact hh.ne'
  have e := V.map_add_of_distinct_val hn
  rwa [sub_add_cancel,he,min_eq_right hh.le] at e

def CurveOrPencil (K : Type) [Field K] [Algebra K F] (φ : F →ₐ[K] F)
    (z : Fin 2 → F) (Q : Poly K) (d : ℕ) : Prop :=
  (∃ (P : Poly K) (c : K), Prime P ∧ c ≠ 0 ∧
    φ (aeval z P) * (aeval z Q)^P.totalDegree = algebraMap K F c * (aeval z P)^d) ∨
  (∃ (r : F) (A B : Poly K) (p q : Polynomial K), Transcendental K r ∧
    aeval z B ≠ 0 ∧ r = aeval z A / aeval z B ∧
    (∀ t : F, IsAlgebraic (IntermediateField.adjoin K {r}) t →
      t ∈ IntermediateField.adjoin K {r}) ∧
    Polynomial.aeval r q ≠ 0 ∧ φ r = Polynomial.aeval r p / Polynomial.aeval r q)

variable [CharZero K] [IsAlgClosed K]
variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)
    {φ : F →ₐ[K] F} {d : ℕ} (hd : 1 < d)
    (he : ∀ q, V (φ q) = d • V q)
    (g : PlaneExpression ![a,b] V φ d)

include E S hd he in
theorem divisorial_alternative (ha : 0 < V a) (hb : 0 < V b)
    (P : Fin 2 → Poly K) (Q : Poly K) (hP : ∀ i, (P i).totalDegree ≤ d)
    (hQ : Q.totalDegree ≤ d) (h₀ : constantCoeff Q ≠ 0)
    (hφ : ∀ i, φ (![a,b] i) = aeval ![a,b] (P i) / aeval ![a,b] Q) :
    CurveOrPencil K φ ![a,b] Q d := by
  have hval := constant_value (z := ![a,b]) E.trivial (by intro i; fin_cases i; exact ha; exact hb) Q h₀
  let G : PlaneExpression ![a,b] V φ d := ⟨P,Q,hP,hQ,hval,hφ⟩
  rcases curve_or_pencil E S hd he G ha with h|⟨r,p,q,hr,hcl,_,hq,heq⟩
  · exact Or.inl h
  obtain ⟨U,W,hw⟩ := rational_expression ![a,b] (tower_adjoin E S) r
  have hn : aeval ![a,b] W ≠ 0 := by
    intro hz
    rw [hz,div_zero] at hw
    exact hr (hw.symm ▸ isAlgebraic_zero)
  exact Or.inr ⟨r,U,W,p,q,hr,hn,hw,hcl,hq,heq⟩

theorem irrational_alternative (z : Fin 2 → F)
    (gen : IntermediateField.adjoin K ({z 0,z 1} : Set F) = ⊤)
    (path : ChartPath K (z 0) (z 1) a b) (φ : F →ₐ[K] F) (hd : 1 < d)
    (P : Fin 2 → Poly K) (Q : Poly K) (hP : ∀ i, (P i).totalDegree ≤ d)
    (hQ : Q.totalDegree ≤ d) (h₀ : constantCoeff Q ≠ 0)
    (hφ : ∀ i, φ (![a,b] i) = aeval ![a,b] (P i) / aeval ![a,b] Q)
    (v : AddValuation F (WithTop ℝ)) (hv : TrivialOn K v)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hi : Irrational (α/γ))
    (hz₀ : v (z 0) = ↑α) (hz₁ : v (z 1) = ↑γ)
    (hscale : ∀ i, v (φ (z i)) = d • v (z i)) :
    CurveOrPencil K φ ![a,b] Q d := by
  obtain ⟨M⟩ := irrational_eigen z gen φ (by omega : 0 < d) v hv hα hγ hi hz₀ hz₁ hscale
  obtain ⟨ha,hb,_,_,T⟩ := M.translated path
  exact divisorial_alternative ⟨M.gen,M.hy,M.direction⟩ T hd M.eigen ha hb P Q hP hQ h₀ hφ

end DML.Eigen
