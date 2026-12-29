import PrimeSectionEquationBasis

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

private theorem alt_one_add {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M [⋀^Fin 1]→ₗ[R] R) (a b : M) :
    f (fun _ => a + b) = f (fun _ => a) + f (fun _ => b) := by
  have hu (m : M) : Function.update (fun _ : Fin 1 => (0 : M)) 0 m = fun _ => m := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    simp
  simpa only [hu] using f.map_update_add (fun _ => 0) 0 a b

private theorem alt_one_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M [⋀^Fin 1]→ₗ[R] R) (r : R) (a : M) :
    f (fun _ => r • a) = r * f (fun _ => a) := by
  simpa using f.map_smul_univ (fun _ => r) (fun _ => a)

set_option backward.isDefEq.respectTransparency false in
theorem relative_volume_leibniz {X B : Scheme.{0}} {p : X ⟶ B} (h : SmoothN p 1)
    (x : X) (a b : X.Os x) :
    h.volume x (fun _ => a*b) =
      a * h.volume x (fun _ => b) + b * h.volume x (fun _ => a) := by
  have hd : cotangent.dx p x (a*b) =
      a • cotangent.dx p x b + b • cotangent.dx p x a :=
    Diff.dx_mul ((cotangent.family p).diff.stalk x) a b
  change h.cot.volume x (fun _ => cotangent.dx p x (a*b)) = _
  rw [hd, alt_one_add, alt_one_smul, alt_one_smul]
  rfl

end DML.Ramification
