import NumericPullbackScaling
import SplitDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Numeric

variable {K : Type} [Field K] [IsAlgClosed K] {X D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) [IsProjective π]
    (q : D ⟶ Sp K) [IsProjective q]
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ}
    (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H)
    (v : D ⟶ X) (hv : v ≫ π = q)

include π q hf ha hp hv

theorem degree_after_iterate_numeric (hD : topologicalKrullDim D = 1) (l : ℕ) :
    degree ((v ≫ morphismIterate f l).lineMap H) = (d:ℤ)^l * degree (v.lineMap H) := by
  have h := numClass_iterate_scaled π q f hf ha hp v hv l
  let t : Test D := ⟨D,inferInstance,hD,𝟙 _,inferInstance⟩
  have he := congrArg (fun z : NOne D => z.val t) h
  change (degree ((𝟙 D : D ⟶ D).lineMap ((v ≫ morphismIterate f l).lineMap H)) : ℝ) =
    (d:ℝ)^l * (degree ((𝟙 D : D ⟶ D).lineMap (v.lineMap H)) : ℝ) at he
  rw [Scheme.Hom.id_lineMap,MonoidHom.id_apply,MonoidHom.id_apply] at he
  exact_mod_cast he

omit [AlgebraicGeometry.IsIntegral D] in
theorem eval_iterate_numeric (F : NOne D →ₗ[ℝ] ℝ) (n : ℕ) :
    F (numClass ((v ≫ morphismIterate f n).lineMap H)) =
      (d:ℝ)^n * F (numClass (v.lineMap H)) := by
  rw [numClass_iterate_scaled π q f hf ha hp v hv,map_smul,smul_eq_mul]

end DML.Ramification
