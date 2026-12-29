import RelativeSectionDerivative

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem unit_of_primitive_derivative {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (D : R →+ M)
    (hD : ∀ a b : R, D (a*b) = a • D b + b • D a)
    (b : Module.Basis (Fin 1) R M) {q a : R}
    (hq : q ∈ maximalIdeal R) (he : D (q*a) = b 0) : IsUnit a := by
  by_contra ha
  have ha' : a ∈ maximalIdeal R := mem_nonunits_iff.mpr ha
  have hh := congrArg (fun v : M => b.repr v 0) he
  rw [hD, map_add, map_smul, map_smul] at hh
  have hh' : q * (b.repr (D a) 0) + a * (b.repr (D q) 0) = 1 := by
    simpa using hh
  have h1 : (1 : R) ∈ maximalIdeal R := hh' ▸
    (add_mem (Ideal.mul_mem_right _ _ hq) (Ideal.mul_mem_right _ _ ha'))
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

end DML.Ramification
