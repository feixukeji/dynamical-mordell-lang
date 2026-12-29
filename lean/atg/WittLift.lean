module

public import Place
public import IndependentLift
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Complete

/-! At a specified closed point on the étale chart, embed the arithmetic
base into the Witt ring of its own finite residue field. The fraction
field embedding reduces at exactly this point. -/
@[expose] public noncomputable section
namespace DML
open IsLocalRing

theorem etale_embedding {S R k : Type} [CommRing S] [IsDomain S] [CommRing R]
    [HenselianLocalRing R] [IsDomain R] [CharZero R] [Uncountable R]
    [Field k] (p : R →+* k) [IsLocalHom p] (hp : Function.Surjective p)
    (q : ℕ) (hq : q ≠ 0) (hk : (q : k) = 0)
    (n : ℕ) [Algebra (MvPolynomial (Fin n) ℤ) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) ℤ) S] (x : S →+* k) :
    ∃ z : S →+* R, Function.Injective z ∧ p.comp z = x := by
  let A := MvPolynomial (Fin n) ℤ
  let f := algebraMap A S
  obtain ⟨y,hi,hy⟩ := polynomial_lift p hp q hq hk n (x.comp f)
  have hs : f.Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  obtain ⟨z,hz,hf⟩ := hs.exists_lift_henselian hp hy.symm
  refine ⟨z,(RingHom.injective_iff_ker_eq_bot z).mpr ?_,hz⟩
  symm
  have : (RingHom.ker z).IsPrime := Ideal.comap_isPrime z ⊥
  apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _ bot_le
  apply le_antisymm (Ideal.comap_mono bot_le)
  intro a ha
  have ha' : z (f a) = 0 := ha
  have he : a = 0 := hi (by rw [← hf,RingHom.comp_apply,ha',map_zero])
  rw [he]
  exact zero_mem _

section
variable (k : Type) [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem witt_henselian : HenselianLocalRing (WittVector p k) := by
  have : IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)]
    infer_instance
  exact { is_henselian := fun f hf a h ha =>
    HenselianRing.is_henselian f hf a h (ha.map (Ideal.Quotient.mk _)) }

omit [Finite k] in
theorem witt_charZero : CharZero (WittVector p k) := by
  let W := WittVector p k
  have hc : ringChar W = 0 := by
    rcases CharP.char_is_prime_or_zero W (ringChar W) with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hp.out h).mp
        (CharP.dvd_of_ringHom WittVector.constantCoeff (ringChar W) p)
      exact False.elim ((WittVector.irreducible (k := k) p).ne_zero
        ((CharP.cast_eq_zero_iff W (ringChar W) p).mpr he.symm.dvd))
    · exact h
  have : CharP W 0 := hc ▸ inferInstanceAs (CharP W (ringChar W))
  exact CharP.charP_to_charZero W

omit [Finite k] [Fact p.Prime] [CharP k p] in
theorem witt_uncountable : Uncountable (WittVector p k) := by
  classical
  have : Uncountable (Set ℕ) := uncountable_iff_forall_not_surjective.mpr Function.cantor_surjective
  let φ := fun s : Set ℕ => WittVector.mk p fun n => if n ∈ s then (1:k) else 0
  have h : Function.Injective φ := by
    intro s t he
    ext n
    have h := congrArg (fun w : WittVector p k => w.coeff n) he
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp [φ,hs,ht] at h ⊢
  exact h.uncountable

theorem witt_embedding {S : Type} [CommRing S] [IsDomain S]
    (n : ℕ) [Algebra (MvPolynomial (Fin n) ℤ) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) ℤ) S] (x : S →+* k) :
    ∃ z : S →+* WittVector p k, Function.Injective z ∧ WittVector.constantCoeff.comp z = x := by
  have := witt_henselian k p
  have := witt_charZero k p
  have := witt_uncountable k p
  let π : WittVector p k →+* k := WittVector.constantCoeff
  have : IsLocalHom π := ⟨fun a ha => WittVector.isUnit_of_coeff_zero_ne_zero a ha.ne_zero⟩
  have hπ : Function.Surjective π := fun a => ⟨WittVector.mk p fun _ => a,rfl⟩
  exact etale_embedding π hπ p hp.out.ne_zero (CharP.cast_eq_zero k p) n x
end

end DML
