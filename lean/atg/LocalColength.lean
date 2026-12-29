module

public import UniformExtensions
public import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! An order bound for a flat local map in terms of the length of its closed fibre. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing Module
open scoped ENat

variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

theorem power_of_length [IsNoetherianRing R] (I : Ideal R) (n : ℕ)
    (h : length R (R ⧸ I) ≤ n) : maximalIdeal R ^ n ≤ I := by
  rw [length_quotient] at h
  induction n generalizing I with
  | zero =>
    rw [Nat.cast_zero,nonpos_iff_eq_zero,Order.coheight_eq_zero] at h
    exact le_top.trans (h le_top)
  | succ n ih =>
    let P := maximalIdeal R
    by_contra bad
    have he : I < I ⊔ P^(n+1) := lt_of_le_of_ne le_sup_left (fun e => bad (le_sup_right.trans e.ge))
    have hh := (Order.coheight_add_one_le he).trans h
    rw [Nat.cast_succ,ENat.add_le_add_iff_right (by simp)] at hh
    have hm : P^n ≤ I := by
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := P)
        (IsNoetherian.noetherian _) (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
      rw [pow_succ'] at hh
      exact ih _ hh
    exact bad ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans hm)

theorem order_under_flat [IsNoetherianRing S] (φ : R →+* S) [IsLocalHom φ]
    (hf : φ.Flat) {n m : ℕ} (hn : length S (S ⧸ (maximalIdeal R).map φ) ≤ n)
    {a : R} (ha : a ∉ maximalIdeal R ^ m) :
    φ a ∉ maximalIdeal S ^ (n*m) := by
  let _ := φ.toAlgebra
  have : Module.Flat R S := hf
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom φ)
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  intro h
  rw [pow_mul] at h
  have hh := Ideal.pow_right_mono (power_of_length _ n hn) m h
  rw [← Ideal.map_pow] at hh
  apply ha
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (maximalIdeal R ^ m)]
  exact hh

end DML.Ramification
