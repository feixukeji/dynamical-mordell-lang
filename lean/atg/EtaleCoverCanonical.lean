import RuledMapLift
import CanonicalCurveEtale

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
theorem canonical_degree_etale_cover {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {B D : Scheme.{0}} [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral D]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (a : D ⟶ B) [IsFinite a] [IsDominant a] [Etale a] [IsProjective (a ≫ ρ)]
    (wa : SmoothN (a ≫ ρ) 1) :
    degree (canonical (a ≫ ρ)) = (coverDegree a : ℤ) * degree (canonical ρ) := by
  have := w.smooth
  have := wa.smooth
  let J := w.jacobian wa (rfl : a ≫ ρ = a ≫ ρ)
  have hreg := w.reg_jacobian wa (rfl : a ≫ ρ = a ≫ ρ)
  have hu : IsUnit J := Pi.isUnit_iff.mpr (fun y => w.isUnit_jacobian wa rfl (a.etaleAt y))
  have hL : ((canonical (a ≫ ρ)) / a.lineMap (canonical ρ)).Isomorphic 1 :=
    (show (1 : D.Line).Isomorphic ((canonical (a ≫ ρ)) / a.lineMap (canonical ρ)) from
      ⟨hu.unit,(mul_one _).trans hreg.eq_principalLine.symm⟩).symm
  have he := degree_congr (a ≫ ρ) (dim_curve wa) hL
  have hzero : degree (1 : D.Line) = 0 := by
    have hh := degree_mul (a ≫ ρ) (dim_curve wa) (1 : D.Line) 1
    rw [one_mul] at hh
    omega
  rw [hzero,degree_div (a ≫ ρ) (dim_curve wa),flat_projection ρ (dim_curve w)
    (a ≫ ρ) (dim_curve wa) a rfl] at he
  omega

end DML.Ramification
