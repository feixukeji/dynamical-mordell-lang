module

public import DirectionalTranslation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Ideal.Operations

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial
variable {K : Type} [Field K]

private theorem homogeneous_mem {R : Type} [CommRing R] [Algebra K R]
    {P : Form K} {d : ℕ} (hp : P.IsHomogeneous d)
    (x : Fin 3 → R) (I : Ideal R) (hx : ∀ i, x i ∈ I) :
    aeval x P ∈ I^d := by
  rw [P.as_sum]
  simp only [map_sum]
  apply Ideal.sum_mem
  intro v hv
  rw [aeval_monomial]
  apply Ideal.mul_mem_left
  rw [hp.degree_eq_sum_deg_support hv]
  change (∏ i ∈ v.support, x i ^ v i) ∈ I ^ (∑ i ∈ v.support, v i)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hx i) (v i))

private theorem projection_identity [CharZero K] {v : Fin 3 → K} {P : Form K}
    (h : dir (fun i => C (v i)) P = 0) (j : Fin 3) :
    aeval (fun i => X i - C (v i / v j) * X j) P = P := by
  apply MvPolynomial.funext
  intro z
  change (aeval z : Form K →ₐ[K] K) (aeval (fun i => X i - C (v i / v j) * X j) P) = _
  rw [comp_aeval_apply]
  have he : (fun i => (aeval z : Form K →ₐ[K] K) (X i - C (v i / v j) * X j)) =
      (fun i => z i + (-z j / v j) * v i) := by
    funext i
    simp only [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [he]
  simpa only [aeval_eq_eval] using translate_constant h z (-z j / v j)

theorem translated_mem_pow [CharZero K] {v : Fin 3 → K} (hv : v ≠ 0)
    {P : Form K} {d : ℕ} (hp : P.IsHomogeneous d)
    (h : dir (fun i => C (v i)) P = 0)
    (R : Type) [CommRing R] [Algebra K R] (x : Fin 3 → R) (I : Ideal R) (s : R)
    (hx : ∀ i, x i - s * algebraMap K R (v i) ∈ I) :
    aeval x P ∈ I^d := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hv
    funext i
    exact hn i
  let w : Fin 3 → Form K := fun i => X i - C (v i / v j) * X j
  have hw (i : Fin 3) : (aeval x) (w i) ∈ I := by
    have he : (aeval x) (w i) =
        (x i - s * algebraMap K R (v i)) -
          algebraMap K R (v i / v j) * (x j - s * algebraMap K R (v j)) := by
      simp only [w, map_sub, map_mul, aeval_X, aeval_C]
      have hvj : v i / v j * v j = v i := div_mul_cancel₀ _ hj
      have hh := congrArg (algebraMap K R) hvj
      rw [map_mul] at hh
      rw [← hh]
      ring
    rw [he]
    exact I.sub_mem (hx i) (I.mul_mem_left _ (hx j))
  have hm := homogeneous_mem hp (fun i => (aeval x) (w i)) I hw
  rw [← comp_aeval_apply] at hm
  change (aeval x) (aeval (fun i => X i - C (v i / v j) * X j) P) ∈ I^d at hm
  rw [projection_identity h j] at hm
  exact hm

end DML.ProjectivePlane
