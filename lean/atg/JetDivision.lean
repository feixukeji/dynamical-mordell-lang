module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Projection

@[expose] public noncomputable section
namespace DML.Eigen

theorem linear_division {K A B : Type} [Field K] [AddCommGroup A] [Module K A]
    [CommRing B] [IsDomain B] [Algebra K B] (L : A →ₗ[K] B) {b : B} (hb : b ≠ 0) :
    ∃ D : A →ₗ[K] B, ∀ a : A, b ∣ L a → L a = b * D a := by
  have hi : Function.Injective (LinearMap.mulLeft K b) := by
    intro x y h
    exact mul_left_cancel₀ hb h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.mulLeft K b)
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨g.comp L,?_⟩
  intro a ha
  obtain ⟨x,hx⟩ := ha
  have he : g (b*x) = x := DFunLike.congr_fun hg x
  change L a = b * g (L a)
  rw [hx, he]

theorem kernel_lower {K A B : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (L : A →ₗ[K] B) (r : ℕ) (h : r + Module.finrank K B ≤ Module.finrank K A) :
    r ≤ Module.finrank K L.ker := by
  have he := L.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le L.range
  omega

end DML.Eigen
