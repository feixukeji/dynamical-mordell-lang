module

public import EffectiveQuotient
public import ReturningIntersection
public import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Order IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle

set_option backward.isDefEq.respectTransparency false in
theorem square_at_specialization {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (π : X ⟶ Sp K) (h : SmoothN π 2) {x : X} (hx : height x = 1)
    {L : X.Line} {s : X.Raw} (hs : L.Reg s)
    (hsx : s x ∈ maximalIdeal (X.Os x)^2) :
    ∀ t ∈ closure {x}, s t ∈ maximalIdeal (X.Os t)^2 := by
  have := h.smooth
  have dim : topologicalKrullDim X = 2 := by
    have he := π.rdim_eq_dim (genericPoint X)
    rw [h.rdim] at he
    exact_mod_cast he.symm
  let E := primeLine x
  let e := primeEquation x
  have he : E.Reg e := (cuts_cartier (prime_cartier h x hx)).reg
  have hne : ∀ y : X, e y ≠ 0 := prime_equation_ne h hx
  have hd0 : e x ^ 2 ∣ s x := by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    change s x ∈ Ideal.span {primeEquation x x} ^ 2
    rw [← (cuts_cartier (prime_cartier h x hx)).stalk x, stalk_at_prime]
    exact hsx
  have hd (y : X) (hy : height y = 1) : e y ^ 2 ∣ s y := by
    by_cases hyx : y = x
    · subst y; exact hd0
    · have hu : IsUnit (e y) := (prime_equation_unit h hx y).mpr
        (fun hm => hyx (prime_eq_of_mem hx hy hm))
      exact (hu.pow 2).dvd
  intro t ht
  have := normal_of_smooth π t
  have hr : (L / E^2).Regular t (X.atGen s / (X.atGen e)^2) := by
    apply LineBundle.Regular.of_dvr
    intro y hy hy'
    have := hy'
    have hh := height_dvr π dim y
    have hh' := regular_ratio (he.pow 2) hs y (pow_ne_zero _ (hne y)) (hd y hh)
    simpa only [map_pow] using hh'
  have hd' : e t ^ 2 ∣ s t := by
    change coeff (L / E^2) t * (X.atGen s / (X.atGen e)^2) ∈ X.fnLocal t at hr
    obtain ⟨r,hr⟩ := hr
    refine ⟨r,?_⟩
    apply X.toFn_injective t
    rw [map_mul, map_pow, (he t).toFn, (hs t).toFn, hr, coeff_div, coeff_pow]
    have he' : X.atGen e ≠ 0 := by
      have hh := (map_ne_zero_iff _ (X.toFn_injective t)).mpr (hne t)
      rw [(he t).toFn] at hh
      exact right_ne_zero_of_mul hh
    field_simp [he', E.coeff_ne_zero t]
  obtain ⟨r,hr⟩ := hd'
  rw [hr]
  have het : e t ∈ maximalIdeal (X.Os t) :=
    mem_nonunits_iff.mpr (mt (prime_equation_unit h hx t).mp (not_not.mpr ht))
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow het 2)

end DML.Ramification
