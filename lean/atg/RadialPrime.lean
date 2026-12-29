module

public import RadialStable

/-! An Euler-stable nonzero prime on a two-dimensional smooth germ
over an algebraically closed field contains an equation of a line. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]

namespace Radial
variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)
include r

theorem prime_line [IsNoetherianRing R] [CharZero K] [IsAlgClosed K]
    (I : Ideal R) [I.IsPrime] (hne : I ≠ ⊥) (hi : ∀ a ∈ I, D a ∈ I) :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ι α * x + ι β * y ∈ I := by
  classical
  by_cases hy : y ∈ I
  · exact ⟨0,1,Or.inr one_ne_zero,by simpa using hy⟩
  let F := FractionRing (R ⧸ I)
  let ψ : R →+* F := (algebraMap (R ⧸ I) F).comp (Ideal.Quotient.mk I)
  have ker (z) : ψ z = 0 ↔ z ∈ I := by
    rw [show ψ z = algebraMap (R ⧸ I) F (Ideal.Quotient.mk I z) from rfl,
      map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ I) F),Ideal.Quotient.eq_zero_iff_mem]
  have hψ : ψ y ≠ 0 := mt (ker _).mp hy
  by_contra hn
  have nonroot (P : Polynomial K) (hP : P.eval₂ (ψ.comp ι) (ψ x / ψ y) = 0) : P = 0 := by
    by_contra hp
    have hmem : ψ x / ψ y ∈ (P.map (ψ.comp ι)).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hp)).mpr
        ((Polynomial.eval_map _ _).trans hP)
    rw [(IsAlgClosed.splits P).roots_map] at hmem
    obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp hmem
    have eq : ψ x = ψ (ι c) * ψ y := (div_eq_iff hψ).mp hc.symm
    apply hn
    refine ⟨1,-c,Or.inl one_ne_zero,(ker _).mp ?_⟩
    simp [eq]
  apply hne
  apply eq_bot_iff.mpr
  intro a ha
  have small (n : ℕ) : a ∈ maximalIdeal R ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨w,P,hw,hw',hp,he⟩ := r.binary_jet ψ hψ n ih
      have hwI : w ∈ I := r.stable_jet I hi hw' (by
        rw [← sub_sub_cancel a w]
        exact sub_mem (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hw))
      have hP := nonroot P ((mul_eq_zero.mp (he.symm.trans ((ker _).mpr hwI))).resolve_left
        (pow_ne_zero _ hψ))
      rwa [hp hP,sub_zero] at hw
  have h := Ideal.mem_iInf.mpr small
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at h

end Radial

end DML.ProjectivePlane
