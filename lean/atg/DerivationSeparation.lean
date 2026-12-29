module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
The adjoin induction argument follows Google DeepMind's
`PaperLib/RingTheory/Derivation/JacobianAlgebraic.lean`
(`Derivation.eq_zero_of_adjoin`), revision 7f25530861ff70bbdf0eaaf1e2710275dd63c378,
distributed under Apache License 2.0.
This version applies the induction to the composite with an endomorphism
and uses finite transcendence degree and separability to conclude.
-/

@[expose] public noncomputable section
namespace DML.Eigen
open IntermediateField

private theorem finite_trdeg_algebraic {K E F : Type} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [FinTrdeg K F] (he : Algebra.trdeg K E = Algebra.trdeg K F) :
    Algebra.IsAlgebraic E F := by
  have h₀ := trdeg_lt_aleph0 K F
  have hh := (trdeg_add_eq K E (A := F)).trans he.symm
  have h₁ := (Cardinal.add_lt_aleph0_iff.mp ((hh.trans he).trans_lt h₀)).2
  have ht := congrArg Cardinal.toNat hh
  rw [Cardinal.toNat_add (he.trans_lt h₀) h₁] at ht
  exact trdeg_eq_zero_iff.mp ((Cardinal.toNat_eq_zero.mp
    (show (Algebra.trdeg E F).toNat = 0 by omega)).resolve_right h₁.not_ge)

set_option backward.isDefEq.respectTransparency false in
theorem derivation_separation {K F : Type} [Field K] [Field F] [Algebra K F]
    [CharZero K] (φ : F →ₐ[K] F) (t : Fin 2 → F)
    (ht : IntermediateField.adjoin K {t 0,t 1} = ⊤) (D : Derivation K F F)
    (h0 : D (φ (t 0)) = 0) (h1 : D (φ (t 1)) = 0) : D = 0 := by
  classical
  have hfg : (⊤ : IntermediateField K F).FG := by
    rw [← ht]
    exact IntermediateField.fg_adjoin_of_finite (Set.toFinite _)
  have : Algebra.EssFiniteType K F := IntermediateField.fg_top_iff.mp hfg
  have : FinTrdeg K F := inferInstance
  have hφ (r : F) : D (φ r) = 0 := by
    have hr : r ∈ IntermediateField.adjoin K {t 0,t 1} := by rw [ht]; trivial
    induction hr using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases (Set.mem_insert_iff.mp hx) with rfl | hx
      · exact h0
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact h1
    | algebraMap c => rw [φ.commutes, D.map_algebraMap]
    | add x y hx hy ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
    | inv x hx ih =>
      rw [map_inv₀, D.leibniz_inv, ih, smul_zero]
    | mul x y hx hy ihx ihy =>
      rw [map_mul, D.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]
  let E := φ.fieldRange
  have he : Algebra.trdeg K E = Algebra.trdeg K F := φ.equivFieldRange.trdeg_eq.symm
  have : Algebra.IsAlgebraic E F := finite_trdeg_algebraic he
  have : CharZero F := Algebra.charZero_of_charZero K F
  have : Algebra.IsSeparable E F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hE (e : E) : D (e : F) = 0 := by
    obtain ⟨r,hr⟩ := AlgHom.mem_fieldRange.mp e.property
    rw [← hr]
    exact hφ r
  let D' : Derivation E F F :=
    { toLinearMap :=
        { toFun := D
          map_add' := D.map_add
          map_smul' := by
            intro e x
            change D ((e : F) * x) = (e : F) * D x
            rw [D.leibniz, hE, smul_zero, add_zero]
            rfl }
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext r
  have hh := D'.map_aeval (minpoly E r) r
  rw [minpoly.aeval, map_zero] at hh
  have hs : (minpoly E r).Separable := (Algebra.IsSeparable.isSeparable E r)
  have hn := hs.aeval_derivative_ne_zero (minpoly.aeval E r)
  have hr : D' r = 0 := (mul_eq_zero.mp hh.symm).resolve_left hn
  exact hr

end DML.Eigen
