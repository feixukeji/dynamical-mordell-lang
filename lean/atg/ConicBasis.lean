module
public import LinearTransport
public import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial
open scoped Matrix

theorem conic_rows {K : Type} [Field K] {P : Form K} (hp : P.IsHomogeneous 2) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, ∀ v : Triple K,
      2 * MvPolynomial.eval v P = ∑ i, v i * (M *ᵥ v) i := by
  classical
  choose a ha using fun i => exists_linear_row (pderiv i P) (by
    simpa using (hp.pderiv (i := i)))
  refine ⟨Matrix.of a,?_⟩
  intro v
  have hh := congrArg (MvPolynomial.eval v) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at hh
  simp only [ha, eval_linForm] at hh
  simpa [Matrix.mulVec, dotProduct] using hh.symm

theorem conic_quadratic {K : Type} [Field K] [CharZero K] {P : Form K}
    (hp : P.IsHomogeneous 2) :
    ∃ Q : QuadraticForm K (Triple K), ∀ v, Q v = MvPolynomial.eval v P := by
  classical
  obtain ⟨M,hM⟩ := conic_rows hp
  refine ⟨(2 : K)⁻¹ • M.toQuadraticForm',?_⟩
  intro v
  simp only [smul_apply, smul_eq_mul, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply]
  have hh : (∑ x, ∑ j, v x * (v j * M x j)) = 2 * MvPolynomial.eval v P := by
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using (hM v).symm
  rw [hh]
  field_simp

theorem conic_not_product {K : Type} [Field K] {P A B : Form K}
    (_hp : P.IsHomogeneous 2) (h : Prime P)
    (ha : A.IsHomogeneous 1) (hb : B.IsHomogeneous 1) : P ≠ A * B := by
  classical
  intro he
  have hn : A ≠ 0 ∧ B ≠ 0 := mul_ne_zero_iff.mp (he ▸ h.ne_zero)
  have da := ha.totalDegree hn.1
  have db := hb.totalDegree hn.2
  rcases h.irreducible.isUnit_or_isUnit he with hu | hu
  · have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega

theorem conic_diagonal {K : Type} [Field K] [CharZero K] {P : Form K}
    (hp : P.IsHomogeneous 2) :
    ∃ (w : Fin 3 → K) (e : Triple K ≃ₗ[K] Triple K),
      ∀ v, MvPolynomial.eval v P = ∑ i, w i * (e v i * e v i) := by
  classical
  obtain ⟨Q,hQ⟩ := conic_quadratic hp
  have : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  have he : ∃ w : Fin 3 → K,
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares K w) := by
    have hf : Module.finrank K (Triple K) = 3 := by simp [Triple]
    have hh := Q.equivalent_weightedSumSquares
    rw [hf] at hh
    exact hh
  obtain ⟨w,⟨e⟩⟩ := he
  refine ⟨w,e.toLinearEquiv,?_⟩
  intro v
  rw [← hQ, ← e.map_app]
  simpa [QuadraticMap.weightedSumSquares_apply, smul_eq_mul] using
    (QuadraticMap.weightedSumSquares_apply w (e v))

def conicCoord {K : Type} [Field K] (e : Triple K ≃ₗ[K] Triple K) (i : Fin 3) : Form K :=
  linForm (fun j => e (Pi.single j 1) i)

theorem conicCoord_homogeneous {K : Type} [Field K] (e : Triple K ≃ₗ[K] Triple K) (i : Fin 3) :
    (conicCoord e i).IsHomogeneous 1 := linForm_homogeneous _

theorem conicCoord_eval {K : Type} [Field K] (e : Triple K ≃ₗ[K] Triple K) (i : Fin 3)
    (v : Triple K) : MvPolynomial.eval v (conicCoord e i) = e v i := by
  classical
  have hh := congrFun (LinearMap.toMatrix'_mulVec e.toLinearMap v) i
  simpa [conicCoord, eval_linForm, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply] using hh

theorem conic_not_two_squares {K : Type} [Field K] [IsAlgClosed K]
    {P A B : Form K} (hp : P.IsHomogeneous 2) (h : Prime P)
    (ha : A.IsHomogeneous 1) (hb : B.IsHomogeneous 1) : P ≠ A^2 + B^2 := by
  classical
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have ht' : (C t : Form K)^2 = -1 := by rw [← map_pow,ht]; simp
  have hb' := hb.C_mul t
  have he : (A + C t * B) * (A - C t * B) = A^2 + B^2 := by
    linear_combination -B^2 * ht'
  intro hh
  exact conic_not_product hp h (ha.add hb') (ha.sub hb') (hh.trans he.symm)

end DML.ProjectivePlane
