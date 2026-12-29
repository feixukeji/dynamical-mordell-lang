module

public import VectorCenter
public import DirectionalTranslation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial Polynomial

private theorem top_pow {K : Type} [Field K] (p : Polynomial K) (r : ℕ)
    (hp : p.natDegree ≤ r) (n : ℕ) :
    (p^n).natDegree ≤ r*n ∧ (p^n).coeff (r*n) = (p.coeff r)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hp)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 hp, ih.2, pow_succ]

private theorem top_prod {K ι : Type} [Field K] [DecidableEq ι]
    (g : ι → Polynomial K) (a : ι → K) (r : ℕ)
    (hg : ∀ i, (g i).natDegree ≤ r) (ha : ∀ i, (g i).coeff r = a i)
    (s : Finset ι) (e : ι → ℕ) :
    (∏ i ∈ s, g i ^ e i).natDegree ≤ r * (∑ i ∈ s, e i) ∧
    (∏ i ∈ s, g i ^ e i).coeff (r * (∑ i ∈ s, e i)) = ∏ i ∈ s, a i ^ e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, Nat.mul_add]
    have h := top_pow (g i) r (hg i) (e i)
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h.1 ih.1, h.2, ih.2, ha]

private theorem flow_top {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (g : ι → Polynomial K) (a : ι → K) (r : ℕ)
    (hg : ∀ i, (g i).natDegree ≤ r) (ha : ∀ i, (g i).coeff r = a i)
    {P : MvPolynomial ι K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval g P).natDegree ≤ r*d ∧ (aeval g P).coeff (r*d) = eval a P := by
  classical
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ip iq =>
    simp only [map_add, Polynomial.coeff_add]
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ip.1 iq.1), by rw [ip.2, iq.2]⟩
  | monomial e c he =>
    have he' : (∑ i ∈ e.support, e i) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using he
    rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
    change (Polynomial.C c * (∏ i ∈ e.support, g i ^ e i)).natDegree ≤ r*d ∧
      (Polynomial.C c * (∏ i ∈ e.support, g i ^ e i)).coeff (r*d) =
        c * (∏ i ∈ e.support, a i ^ e i)
    have ht := top_prod g a r hg ha e.support (fun i => e i)
    rw [he'] at ht
    constructor
    · exact Polynomial.natDegree_mul_le.trans (by simpa using ht.1)
    · rw [Polynomial.coeff_C_mul, ht.2]

private theorem flow_derivative {K : Type} [Field K]
    (g : Fin 3 → Polynomial K) (D : Fin 3 → Form K)
    (hg : ∀ i, Polynomial.derivative (g i) = aeval g (D i)) (P : Form K) :
    Polynomial.derivative (aeval g P) = aeval g (dir D P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dir_C]
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, dir_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, hp, hg, dir_mul, dir_X,
      map_add, map_mul, map_mul, MvPolynomial.aeval_X]
    rw [add_comm,mul_comm _ (g i)]

private theorem derivative_matrix {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 3) K)
    (g : Fin 3 → Polynomial K) (i : Fin 3) :
    Polynomial.derivative ((M.map Polynomial.C).mulVec g i) =
      (M.map Polynomial.C).mulVec (fun j => Polynomial.derivative (g j)) i := by
  simp [Matrix.mulVec, dotProduct, Polynomial.derivative_mul, map_sum]

private theorem flow_degree {K : Type} [Field K] [CharZero K]
    {H : Fin 3 → Polynomial K} (M : Matrix (Fin 3) (Fin 3) K)
    (hM : M^3 = 0)
    (hH : ∀ i, Polynomial.derivative (H i) = (M.map Polynomial.C).mulVec H i) :
    ∀ i, (H i).natDegree ≤ 2 := by
  have h₂ (i : Fin 3) : Polynomial.derivative (Polynomial.derivative (H i)) =
      ((M^2).map Polynomial.C).mulVec H i := by
    rw [hH, derivative_matrix]
    simp_rw [hH]
    rw [Matrix.mulVec_mulVec]
    rw [← Matrix.map_mul, ← pow_two]
  have h₃ (i : Fin 3) : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (H i))) = 0 := by
    rw [h₂, derivative_matrix]
    simp_rw [hH]
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ, hM]
    simp
  intro i
  have h₀ : (Polynomial.derivative (Polynomial.derivative (H i))).natDegree = 0 :=
    Polynomial.derivative_eq_zero.mp (h₃ i)
  have h₁ : (Polynomial.derivative (H i)).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_derivative] at h₀
    omega
  rw [Polynomial.natDegree_derivative] at h₁
  omega

private theorem eval_linForm {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (g : Fin 3 → R) (a : Fin 3 → K) :
    aeval g (linForm a) = ∑ j, algebraMap K R (a j) * g j := by
  simp [linForm]

private theorem flow_curve {K : Type} [Field K] [CharZero K]
    (M : Matrix (Fin 3) (Fin 3) K) (hM : M^3 = 0) (v : Fin 3 → K) :
    ∃ g : Fin 3 → Polynomial K,
      (∀ i, (g i).natDegree ≤ 2) ∧
      (∀ i, (g i).coeff 2 = ((M^2).mulVec v i) / 2) ∧
      (∀ i, Polynomial.derivative (g i) = aeval g (linForm (M i))) := by
  classical
  let w := M.mulVec v
  let z := (M^2).mulVec v
  have hz : M.mulVec w = z := by simp [w, z, Matrix.mulVec_mulVec, pow_two]
  have hzz : M.mulVec z = 0 := by
    rw [show z = (M^2).mulVec v from rfl, Matrix.mulVec_mulVec, ← pow_succ', hM]
    simp
  let emb : (Fin 3 → K) → (Fin 3 → Polynomial K) := fun u i => Polynomial.C (u i)
  have hemb (u : Fin 3 → K) :
      (M.map Polynomial.C).mulVec (emb u) = emb (M.mulVec u) := by
    funext i
    exact (Polynomial.C.map_mulVec M u i).symm
  let g : Fin 3 → Polynomial K := emb v + (Polynomial.X : Polynomial K) • emb w +
    ((Polynomial.X : Polynomial K)^2 * Polynomial.C (1 / 2 : K)) • emb z
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    dsimp [g, emb]
    apply (Polynomial.natDegree_add_le _ _).trans
    refine max_le ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
    · apply Polynomial.natDegree_mul_le.trans
      apply (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl).trans
      simp
  · intro i
    dsimp [g, emb]
    simp [Polynomial.coeff_add]
    rw [← Polynomial.C_mul, Polynomial.coeff_C_mul]
    simp [z, div_eq_mul_inv, mul_comm]
  · intro i
    rw [eval_linForm]
    have he : (∑ j, algebraMap K (Polynomial K) (M i j) * g j) =
        (M.map Polynomial.C).mulVec g i := rfl
    rw [he]
    simp only [g, Matrix.mulVec_add, Matrix.mulVec_smul, hemb, hz, hzz]
    simp [emb, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hh : Polynomial.C (1 / 2 : K) * Polynomial.C (2 : K) = 1 := by
      rw [← map_mul]
      have h : (1 / 2 : K) * 2 = 1 := by exact div_mul_cancel₀ _ (by norm_num)
      rw [h, map_one]
    change _ = Polynomial.C (w i) + Polynomial.C (z i) * Polynomial.X
    calc
      _ = Polynomial.C (w i) +
          (Polynomial.C (1 / 2 : K) * Polynomial.C (2 : K)) *
            (Polynomial.C (z i) * Polynomial.X) := by simp only [one_div,mul_left_comm,mul_comm]
      _ = _ := by rw [hh, one_mul]

theorem linear_flow_square {K : Type} [Field K] [CharZero K]
    (F : Fin 3 → Form K) {d : ℕ} (hd : 1 < d) (hF : ∀ i, (F i).IsHomogeneous d)
    (hbase : ∀ v : Fin 3 → K, v ≠ 0 → (fun i => eval v (F i)) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) K) (c : K)
    (hD : ∀ i, dir (fun j => linForm (M j)) (F i) =
      MvPolynomial.C c * (∑ j, MvPolynomial.C (M i j) * F j))
    (hM : M^3 = 0) (hM2 : M^2 ≠ 0) : False := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → K, (M^2).mulVec v ≠ 0 := by
    by_contra! hn
    apply hM2
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simpa using hn v
  obtain ⟨g, hg, hg2, hgD⟩ := flow_curve M hM v
  let H : Fin 3 → Polynomial K := fun i => aeval g (F i)
  have hH (i : Fin 3) : Polynomial.derivative (H i) =
      (((c • M).map Polynomial.C).mulVec H) i := by
    dsimp only [H]
    rw [flow_derivative g _ hgD, hD i]
    simp only [map_mul, map_sum, MvPolynomial.aeval_C]
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum,
      smul_eq_mul, mul_assoc]
  have hN : (c • M)^3 = 0 := by rw [smul_pow, hM, smul_zero]
  have hdeg := flow_degree (c • M) hN hH
  have hv' : (fun i => ((M^2).mulVec v i) / 2) ≠ 0 := by
    intro hh
    apply hv
    funext i
    have hi := congrFun hh i
    simpa using hi
  obtain ⟨i, hi⟩ : ∃ i, eval (fun j => ((M^2).mulVec v j) / 2) (F i) ≠ 0 := by
    simpa only [Function.ne_iff, Pi.zero_apply] using hbase _ hv'
  apply hi
  have ht := (flow_top g _ 2 hg hg2 (hF i)).2
  rw [← ht]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (hdeg i) (by omega : 2 < 2*d))

theorem linear_flow_nonzero {K : Type} [Field K] [CharZero K]
    (F : Fin 3 → Form K) {d : ℕ} (hd : 1 < d) (hF : ∀ i, (F i).IsHomogeneous d)
    (hbase : ∀ v : Fin 3 → K, v ≠ 0 → (fun i => eval v (F i)) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) K) (c : K)
    (hD : ∀ i, dir (fun j => linForm (M j)) (F i) =
      MvPolynomial.C c * (∑ j, MvPolynomial.C (M i j) * F j))
    (hne : M ≠ 0) : M^3 ≠ 0 := by
  classical
  intro hM
  have hM2 := of_not_not (linear_flow_square F hd hF hbase M c hD hM)
  obtain ⟨v,hv⟩ : ∃ v : Fin 3 → K, M.mulVec v ≠ 0 := by
    by_contra! hn
    apply hne
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simpa using hn v
  let w := M.mulVec v
  let emb : (Fin 3 → K) → (Fin 3 → Polynomial K) := fun u i => Polynomial.C (u i)
  let g := emb v + (Polynomial.X : Polynomial K) • emb w
  have hemb (u : Fin 3 → K) :
      (M.map Polynomial.C).mulVec (emb u) = emb (M.mulVec u) := by
    funext i
    exact (Polynomial.C.map_mulVec M u i).symm
  have hw : M.mulVec w = 0 := by rw [show w = M.mulVec v from rfl,
    Matrix.mulVec_mulVec,← pow_two,hM2]; simp
  have hgD (i : Fin 3) : Polynomial.derivative (g i) = aeval g (linForm (M i)) := by
    rw [eval_linForm]
    have he : (∑ j, algebraMap K (Polynomial K) (M i j) * g j) =
        (M.map Polynomial.C).mulVec g i := rfl
    rw [he]
    simp only [g,Matrix.mulVec_add,Matrix.mulVec_smul,hemb,hw]
    simp [emb,Polynomial.derivative_mul,w]
  let H : Fin 3 → Polynomial K := fun i => aeval g (F i)
  have hH (i : Fin 3) : Polynomial.derivative (H i) =
      (((c • M).map Polynomial.C).mulVec H) i := by
    dsimp only [H]
    rw [flow_derivative g _ hgD,hD i]
    simp [Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,smul_eq_mul,mul_assoc]
  have h₂ (i) : Polynomial.derivative (Polynomial.derivative (H i)) = 0 := by
    rw [hH,derivative_matrix]
    simp_rw [hH]
    rw [Matrix.mulVec_mulVec,← Matrix.map_mul,← pow_two,smul_pow,hM2,smul_zero]
    simp
  have hg (i) : (g i).natDegree ≤ 1 := by
    dsimp [g,emb]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hg1 (i) : (g i).coeff 1 = w i := by
    simp [g,emb,Polynomial.coeff_add]
  obtain ⟨i,hi⟩ : ∃ i, eval w (F i) ≠ 0 := by
    simpa only [Function.ne_iff,Pi.zero_apply] using hbase _ hv
  have he := Polynomial.derivative_eq_zero.mp (h₂ i)
  rw [Polynomial.natDegree_derivative] at he
  apply hi
  rw [← (flow_top g w 1 hg hg1 (hF i)).2]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (show (H i).natDegree < 1*d by omega)

end DML.ProjectivePlane
