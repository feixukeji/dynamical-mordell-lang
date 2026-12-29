module

public import IntegralDerivative
public import JetDivision
public import BlowupJet
public import WeightChart

/-! Linearize individual lifts using a splitting of a surjective
linear projection. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
variable {z w : Fin 2 → F} {u t : F} {r l N : ℕ}

theorem linearize_lifts (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (h : ∀ B : Poly K, ∃ q : Poly K, jet K r q = 0 ∧
      ↑(N:ℤ) ≤ V (u^r * aeval w B - aeval z q)) :
    ∃ L : Poly K →ₗ[K] Poly K, ∀ B, jet K r (L B) = 0 ∧
      ↑(N:ℤ) ≤ V (u^r * aeval w B - aeval z (L B)) := by
  let err (p : Poly K × Poly K) := u^r * aeval w p.1 - aeval z p.2
  let M : Submodule K (Poly K × Poly K) := {
    carrier := {p | jet K r p.2 = 0 ∧ ↑(N:ℤ) ≤ V (err p)}
    zero_mem' := by simp [err]
    add_mem' := by
      intro a b ha hb
      have e : err (a+b) = err a + err b := by simp [err]; ring
      refine ⟨by rw [Prod.snd_add,map_add,ha.1,hb.1,add_zero],?_⟩
      rw [e]
      exact (le_min ha.2 hb.2).trans (V.map_add ..)
    smul_mem' := by
      intro c a ha
      have e : err (c • a) = algebraMap K F c * err a := by
        simp [err,Algebra.smul_def]; ring
      refine ⟨by rw [Prod.smul_snd,map_smul,ha.1,smul_zero],?_⟩
      rw [e,V.map_mul]
      have h₀ : 0 ≤ V (algebraMap K F c) := by
        by_cases hc : c = 0
        · simp [hc]
        exact (hv _ hc).ge
      exact ha.2.trans (le_add_of_nonneg_left h₀) }
  let f := (LinearMap.fst K (Poly K) (Poly K)).comp M.subtype
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨q,hq⟩ := h x
    exact ⟨⟨(x,q),hq⟩,rfl⟩
  obtain ⟨j,hj⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨(LinearMap.snd K (Poly K) (Poly K)).comp (M.subtype.comp j),?_⟩
  intro B
  have he : (j B).val.1 = B := DFunLike.congr_fun hj B
  have hh : ↑(N:ℤ) ≤ V (u^r * aeval w (j B).val.1 - aeval z (j B).val.2) := (j B).property.2
  rw [he] at hh
  exact ⟨(j B).property.1,hh⟩

end DML.Eigen
