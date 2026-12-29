module

public import TowerColength
public import TranslatedCharts

/-! The value in the final point chart is the ordinary jet order.
Thus two inequalities suffice to test all polynomials on that chart. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AddValuation F (WithTop ℤ)} {x y : F} {r d : ℕ}

theorem DivisorChart.jet_value (E : DivisorChart K V x y) (P : Poly K)
    (h₀ : jet K r P = 0) (h₁ : jet K (r+1) P ≠ 0) :
    V (aeval ![x,y] P) = ↑(r:ℤ) := by
  have hz (j) : evaluateChart (x/y) y (jetSub K 1 j) = ![x,y] j := by
    fin_cases j <;> simp [evaluateChart,jetSub,E.parameter_ne]
  obtain ⟨Q,hQ,hne,_⟩ := strict_jet P r h₀ h₁ 1
  have hn : Q ≠ 0 := fun h => hne (by simp [h])
  have he := value_evaluateChart V y (x/y) E.hy E.direction Q hn
  have ht : Q.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hne)
  rw [← eval_blow y (x/y) _ hz,hQ,map_mul,map_pow,V.map_mul,V.map_pow,he,ht]
  simp [evaluateChart,E.hy]

theorem jet_lower (ht : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (P : Poly K) (h : jet K r P = 0)
    {z : Fin 2 → F} (hz : ∀ i, ↑(d:ℤ) ≤ V (z i)) :
    r • (↑(d:ℤ) : WithTop ℤ) ≤ V (aeval z P) := by
  classical
  have hterm (m) (hm : m ∈ P.support) :
      r • (↑(d:ℤ) : WithTop ℤ) ≤ V (aeval z (monomial m (P.coeff m))) := by
    have hlo : r ≤ m 0 + m 1 := by
      by_contra! he
      let t : Triangle r := ⟨⟨m 0,by omega⟩,⟨m 1,by change m 1 < r - m 0; omega⟩⟩
      have e : triangleExponent t = m := by
        ext i
        fin_cases i <;> simp [triangleExponent,t,Finsupp.add_apply]
      have he' := congrFun h t
      change P.coeff (triangleExponent t) = 0 at he'
      exact (mem_support_iff.mp hm) (e ▸ he')
    rw [aeval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,V.map_mul,
      ht _ (mem_support_iff.mp hm),zero_add,V.map_mul,V.map_pow,V.map_pow]
    have hl : (0:WithTop ℤ) ≤ ↑(d:ℤ) := by exact_mod_cast Nat.zero_le d
    apply (nsmul_le_nsmul_left hl hlo).trans
    rw [add_nsmul]
    exact add_le_add (nsmul_le_nsmul_right (hz _) _) (nsmul_le_nsmul_right (hz _) _)
  rw [P.as_sum,map_sum]
  generalize P.support = S at *
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (hterm a (by simp)) (ih (fun b hb => hterm b (by simp [hb])))).trans
      (V.map_add ..)

theorem DivisorChart.jet_dominates (E : DivisorChart K V x y)
    (φ : F →ₐ[K] F) (hx : ↑(d:ℤ) ≤ V (φ x)) (hy : ↑(d:ℤ) ≤ V (φ y))
    (P : Poly K) :
    d • V (aeval ![x,y] P) ≤ V (φ (aeval ![x,y] P)) := by
  by_cases hp : P = 0
  · rw [hp,map_zero,map_zero φ,V.map_zero]; exact le_top
  obtain ⟨r,h0,Q,hQ,h1⟩ := minimum_jet {P} ⟨P,rfl,hp⟩
  obtain rfl : Q = P := hQ
  rw [E.jet_value _ (h0 _ rfl) h1]
  have hz : ∀ i, ↑(d:ℤ) ≤ V ((φ ∘ ![x,y]) i) := by
    intro i; fin_cases i; exact hx; exact hy
  have he : φ (aeval ![x,y] Q) = aeval (φ ∘ ![x,y]) Q := by
    clear hp h0 h1
    induction Q using MvPolynomial.induction_on with
    | C c => rw [aeval_C,aeval_C,φ.commutes]
    | add p q ih jh => rw [map_add,map_add,map_add,ih,jh]
    | mul_X p i ih => rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,ih]; rfl
  rw [he,← WithTop.coe_nsmul,nsmul_eq_mul,mul_comm,← nsmul_eq_mul,WithTop.coe_nsmul]
  exact jet_lower E.trivial Q (h0 _ rfl) hz

end DML.Eigen
