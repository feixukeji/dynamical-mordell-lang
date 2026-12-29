import ParameterOrder

noncomputable section
namespace DML.Ramification
open IsLocalRing

theorem cubic_origin {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    {x y : R} (hx : Prime x) (_hy : Prime y) (hne : ¬ x ∣ y)
    (he : maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y})
    {E T H : R} (_hE : E ∈ maximalIdeal R) (hT : IsUnit T) :
    x^2*E + x*y^2*T + y^4*H ∉ maximalIdeal R ^ 4 := by
  intro h
  have hy : y ∈ maximalIdeal R := he.ge (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hy4 : y^4*H ∈ maximalIdeal R ^ 4 :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hy _)
  have hh : x * (x*E + y^2*T) ∈ maximalIdeal R ^ (3+1) := by
    have hh := (maximalIdeal R ^ 4).sub_mem h hy4
    convert hh using 1
    ring
  have hc := cancel_parameter hx hne he 3 hh
  have hm : T*y^2 ∈ Ideal.span {x} ⊔ maximalIdeal R ^ 3 := by
    have hx' : x*E ∈ Ideal.span {x} ⊔ maximalIdeal R ^ 3 :=
      Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    have hh := (Ideal.span {x} ⊔ maximalIdeal R ^ 3).sub_mem
      (Ideal.mem_sup_right hc) hx'
    simpa [mul_comm] using hh
  exact pure_power_order hx hne he 2 hT hm

end DML.Ramification
