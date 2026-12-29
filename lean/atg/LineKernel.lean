module

public import PlaneGeometry
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat

/-! A split plane in three coordinates is the kernel of any nonzero form annihilating it. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry Matrix Set
open scoped Matrix

variable {K : Type} [Field K]

theorem annihilated_mem_range {A : Matrix (Fin 3) (Fin 2) K} (hA : PSpace.MatInj A)
    {c : Fin 3 → K} (hc : c ≠ 0)
    (he : ∀ v : Fin 2 → K, ∑ i, c i * (A *ᵥ v) i = 0)
    (w : Fin 3 → K) (hw : ∑ i, c i * w i = 0) :
    w ∈ Set.range A.mulVec := by
  classical
  let l := dotProductBilin K K c
  have hle : A.mulVecLin.range ≤ l.ker := by
    rintro _ ⟨v, rfl⟩
    exact he v
  have hn : l.ker ≠ ⊤ := by
    intro ht
    have hz (v : Fin 3 → K) : l v = 0 := by
      have hv : v ∈ l.ker := ht ▸ Submodule.mem_top
      exact hv
    apply hc
    funext i
    have hi := hz (Pi.single i 1)
    simpa [l, dotProductBilin, dotProduct_single_one] using hi
  have hinj : Function.Injective A.mulVecLin := by
    obtain ⟨B, hB⟩ := hA
    intro x y hxy
    have h := congrArg (fun v => B *ᵥ v) hxy
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec] using h
  have hr : Module.finrank K ↥A.mulVecLin.range = 2 := by
    simpa using LinearMap.finrank_range_of_inj hinj
  have hk : Module.finrank K ↥l.ker < 3 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
    simpa using h
  have heq : A.mulVecLin.range = l.ker :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hr]; omega)
  have hw' : w ∈ l.ker := hw
  rw [← heq] at hw'
  exact hw'

theorem annihilates_mulVec_of_columns {A : Matrix (Fin 3) (Fin 2) K} {c : Fin 3 → K}
    (hc : ∀ j : Fin 2, ∑ i, c i * A i j = 0) :
    ∀ v : Fin 2 → K, ∑ i, c i * (A *ᵥ v) i = 0 := by
  classical
  intro v
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]

end DML.ProjectivePlane
