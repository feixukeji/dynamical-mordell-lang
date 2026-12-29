module

public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Henselian

/-! Lift a finite tuple in a finite residue field with no polynomial
relations over ℤ. The bad choices at each step form a countable set. -/
@[expose] public noncomputable section
namespace DML
open Set
variable {R k : Type} [CommRing R] [IsDomain R] [CharZero R] [Uncountable R]
    [Field k] (p : R →+* k) (hp : Function.Surjective p) (q : ℕ)
    (hq : q ≠ 0) (hk : (q : k) = 0)
include hp hq hk

theorem independent_lift (ι : Type) [Fintype ι] (x : ι → k) :
    ∃ v : ι → R, AlgebraicIndependent ℤ v ∧ ∀ i, p (v i) = x i := by
  classical
  refine Fintype.induction_empty_option (P := fun J => ∀ x : J → k,
      ∃ v : J → R, AlgebraicIndependent ℤ v ∧ ∀ i, p (v i) = x i)
    (fun α β _ e ih x => ?_) (fun x => ?_) (fun α _ ih x => ?_) ι x
  ·
    obtain ⟨v,hi,hv⟩ := ih (x ∘ e)
    exact ⟨v ∘ e.symm, hi.comp e.symm e.symm.injective, fun i => by simpa using hv (e.symm i)⟩
  ·
    exact ⟨PEmpty.elim, algebraicIndependent_empty_type_iff.mpr
      (FaithfulSMul.algebraMap_injective ℤ R),fun i => i.elim⟩
  ·
    obtain ⟨v,hi,hv⟩ := ih (fun i => x (some i))
    let A := Algebra.adjoin ℤ (range v)
    have : Countable (MvPolynomial α ℤ) := by
      apply Function.Injective.countable (f := fun x : MvPolynomial α ℤ => AddMonoidAlgebra.coeff x)
      rintro ⟨a⟩ ⟨b⟩ h
      exact congrArg AddMonoidAlgebra.ofCoeff h
    have : Countable A := Function.Injective.countable hi.aevalEquiv.symm.injective
    obtain ⟨a,ha⟩ := hp (x none)
    have inj : Function.Injective (fun z : R => a + q*z) :=
      fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq) (add_left_cancel h)
    have hb := (Algebraic.countable A R).preimage inj
    have he : ∃ z : R, Transcendental A (a + q*z) := by
      by_contra! bad
      exact not_countable_univ (α := R) (hb.mono fun z _ => not_not.mp (bad z))
    obtain ⟨z,hz⟩ := he
    refine ⟨_,(hi.option_iff_transcendental _).mpr hz,?_⟩
    rintro (_|i)
    · simp [hk,ha]
    · exact hv i

theorem polynomial_lift (n : ℕ) (x : MvPolynomial (Fin n) ℤ →+* k) :
    ∃ y : MvPolynomial (Fin n) ℤ →+* R, Function.Injective y ∧ p.comp y = x := by
  obtain ⟨v,hi,hv⟩ := independent_lift p hp q hq hk (Fin n) fun i => x (MvPolynomial.X i)
  refine ⟨(MvPolynomial.aeval v).toRingHom,algebraicIndependent_iff_injective_aeval.mp hi,?_⟩
  apply MvPolynomial.ringHom_ext
  · intro z
    exact DFunLike.congr_fun (Subsingleton.elim
      ((p.comp (MvPolynomial.aeval v).toRingHom).comp MvPolynomial.C) (x.comp MvPolynomial.C)) z
  · intro i
    change p (MvPolynomial.aeval v (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X,hv]

end DML
