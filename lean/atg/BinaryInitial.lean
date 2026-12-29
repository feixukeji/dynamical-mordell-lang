module

public import RadialOrder

/-! A homogeneous representative of a prescribed jet. The auxiliary
polynomial dehomogenizes it after any map into a field. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]
namespace Radial

variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)
include r

theorem binary_jet {F : Type} [Field F] (ψ : R →+* F) (hy : ψ y ≠ 0)
    (n : ℕ) {a : R} (ha : a ∈ maximalIdeal R ^ n) :
    ∃ (w : R) (P : Polynomial K), a - w ∈ maximalIdeal R ^ (n+1) ∧
      D w = (n:R) * w ∧ (P = 0 → w = 0) ∧
      ψ w = ψ y ^ n * P.eval₂ (ψ.comp ι) (ψ x / ψ y) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨c,hc⟩ := r.coeff a
    refine ⟨ι c,Polynomial.C c,by simpa using hc,by simp [r.const],?_,by simp⟩
    intro h
    rw [Polynomial.C_eq_zero.mp h,map_zero]
  | succ n ih =>
    obtain ⟨b,c,hb,rfl⟩ := parameter_split r.gen n ha
    obtain ⟨w,P,hbw,hw,hp,hψ⟩ := ih hb
    obtain ⟨d,hd⟩ := r.coeff c
    refine ⟨x * w + ι d * y^(n+1), Polynomial.X * P + Polynomial.C d,?_,?_,?_,?_⟩
    · rw [add_sub_add_comm,← mul_sub,← sub_mul,pow_succ' (maximalIdeal R) (n+1)]
      exact add_mem (Ideal.mul_mem_mul r.xm hbw)
        (Ideal.mul_mem_mul hd (Ideal.pow_mem_pow r.ym _))
    · rw [r.rule.add,r.rule.mul,r.rule.mul,r.const,r.dx,hw,r.rule.deriv_power,r.dy]
      push_cast
      ring
    · intro e
      have ed : d = 0 := by
        have ht := congrArg (Polynomial.eval (0 : K)) e
        simpa using ht
      have ep : P = 0 := by simpa [ed] using e
      rw [hp ep,ed,map_zero,mul_zero,zero_mul,add_zero]
    · rw [map_add,map_mul,map_mul,map_pow,hψ,Polynomial.eval₂_add,Polynomial.eval₂_mul,
        Polynomial.eval₂_X,Polynomial.eval₂_C,RingHom.comp_apply,pow_succ]
      field_simp

end Radial

end DML.ProjectivePlane
