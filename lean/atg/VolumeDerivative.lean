module

public import PullbackOrder

/-! Cramer's rule without dividing by a local trivialization: replace
one coordinate in the volume by the function to differentiate. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {π : X ⟶ S} {q : Y ⟶ S}
    {r : ℕ} (h : SmoothN π r) (x : X) (z : Fin r → X.Os x)

def diffVolume (i : Fin r) (a : X.Os x) : X.Os x :=
  h.volume x (update z i a)

theorem diff_rule (i : Fin r) : Leibniz (diffVolume h x z i) := by
  have he (a b : X.Os x) : cotangent.dx π x (a*b) =
      a • cotangent.dx π x b + b • cotangent.dx π x a :=
    Diff.dx_mul _ _ _
  constructor
  · intro a b
    simp only [diffVolume,SmoothN.volume,comp_update,map_add,AlternatingMap.map_update_add]
  · intro a b
    simp only [diffVolume,SmoothN.volume,comp_update,he,AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul,smul_eq_mul]

theorem euler_volume (i : Fin r) :
    euler z (diffVolume h x z) (z i) = h.volume x z * z i := by
  unfold euler
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [diffVolume,update_eq_self,mul_comm]
  · intro j _ hji
    have e : diffVolume h x z j (z i) = 0 := by
      unfold diffVolume SmoothN.volume
      apply AlternatingMap.map_eq_zero_of_eq _ _ _ hji
      rw [Function.comp_apply,Function.comp_apply,update_self,update_of_ne hji.symm]
    rw [e,mul_zero]

theorem diff_chain (w : SmoothN q r) (u : Y ⟶ X) (hu : u ≫ π = q)
    (y : Y) (b : Fin r → X.Os (u y)) (i : Fin r) (a : X.Os (u y)) :
    diffVolume w y (u.mapOs y ∘ b) i (u.mapOs y a) =
      h.jacobian w hu y * u.mapOs y (diffVolume h (u y) b i a) := by
  rw [diffVolume,← comp_update,h.volume_pull w hu]
  rfl

end DML.Ramification
