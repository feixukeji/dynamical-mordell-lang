module
public import BoxLength

@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing
open scoped ENat Pointwise

private theorem quotient_mul_bound {R : Type} [CommRing R] (a : R) (I : Ideal R) :
    Module.length R (R ⧸ (a • I)) ≤
      Module.length R (R ⧸ I) + Module.length R (R ⧸ Ideal.span {a}) := by
  let f := Ideal.mulQuot a I
  let g := Ideal.quotOfMul a I
  have he : g.ker = f.range := LinearMap.exact_iff.mp (Ideal.exact_mulQuot_quotOfMul I)
  rw [Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) (Ideal.quotOfMul_surjective I)
    (LinearMap.exact_subtype_ker_map g)]
  apply add_le_add_left
  rw [he]
  exact Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict

private theorem principal_bound {R : Type} [CommRing R] (a : R) (d : ℕ) :
    Module.length R (R ⧸ (Ideal.span {a})^d) ≤
      (d : ℕ∞) * Module.length R (R ⧸ Ideal.span {a}) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Ideal.smul_eq_mul]
    have hh := quotient_mul_bound a ((Ideal.span {a})^d)
    rw [Submodule.ideal_span_singleton_smul]
    calc
      _ ≤ _ := hh
      _ ≤ _ := add_le_add_left ih _
      _ = _ := by simp [Nat.cast_add, add_mul]

theorem length_truncation {R : Type} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (a : R) (d : ℕ) (h : (Ideal.span {a})^d ≤ I)
    (hm : I ⊔ Ideal.span {a} = maximalIdeal R) :
    Module.length R (R ⧸ I) ≤ (d : ℕ∞) := by
  let S := R ⧸ I
  let b := Ideal.Quotient.mk I a
  have hone : Module.length S (S ⧸ Ideal.span {b}) = 1 := by
    have hh := length_mod_sum I (Ideal.span {a})
    rw [hm, Ideal.map_span, Set.image_singleton] at hh
    have he : Module.length R (R ⧸ maximalIdeal R) = 1 :=
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
        (IsLocalRing.maximalIdeal.isMaximal R).out)
    exact hh.symm.trans he
  have hh := principal_bound b d
  rw [hone, mul_one] at hh
  have he : (Ideal.span {b})^d = ⊥ := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_pow]
    exact le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr (by
      intro r hr
      change Ideal.Quotient.mk I r = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hr)))
  rw [he] at hh
  have hs : Module.length S (S ⧸ (⊥ : Ideal S)) = Module.length R (R ⧸ I) := by
    calc
      _ = Module.length S S := (Submodule.quotEquivOfEqBot (⊥ : Submodule S S) rfl).length_eq
      _ = _ := (Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := I))).symm
  rwa [hs] at hh

end DML.Ramification
