module

public import RadialOrder

/-! Extend the radial identity from generators to the local ring
by successive approximation. No continuity of arbitrary derivations
on the completion is needed. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]
namespace Radial
variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)
include r

theorem chain [IsNoetherianRing R] (φ : R →+* R) [IsLocalHom φ]
    (hφ : ∀ c, φ (ι c) = ι c) (u : R)
    (hx : D (φ x) = φ x * u) (hy : D (φ y) = φ y * u) (z : R) :
    D (φ z) = φ (D z) * u := by
  let A (a : R) := D (φ a) - φ (D a) * u
  have step (a b : R) (c : K) :
      A (ι c + (x*a + y*b)) = φ x * A a + φ y * A b := by
    unfold A
    simp only [map_add,map_mul,hφ,r.rule.add,r.rule.mul,r.const,r.dx,r.dy,hx,hy,map_zero]
    ring
  have mem (a) (ha : a ∈ maximalIdeal R) : φ a ∈ maximalIdeal R :=
    show a ∈ (maximalIdeal R).comap φ by rwa [maximalIdeal_comap]
  have h (n : ℕ) (a : R) : A a ∈ maximalIdeal R ^ n := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      obtain ⟨c,b,t,rfl⟩ := r.expand a
      rw [step,pow_succ']
      exact add_mem (Ideal.mul_mem_mul (mem _ r.xm) (ih b))
        (Ideal.mul_mem_mul (mem _ r.ym) (ih t))
  have hz := Ideal.mem_iInf.mpr (fun n => h n z)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hz
  exact sub_eq_zero.mp hz

end Radial

end DML.ProjectivePlane
