module
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public noncomputable section
namespace DML.Eigen
open Polynomial

private theorem algebraic_val_le {L F : Type} [Field L] [Field F] [Algebra L F]
    (V : AddValuation F (WithTop ℤ)) (hv : ∀ c : L, c ≠ 0 → V (algebraMap L F c) = 0)
    {x : F} (hx : IsAlgebraic L x) (hx0 : x ≠ 0) : V x ≤ 0 := by
  classical
  by_contra! hpos
  have hpoly (p : Polynomial L) : 0 ≤ V (Polynomial.aeval x p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact (le_min hp hq).trans (V.map_add _ _)
    | monomial n c =>
      rw [Polynomial.aeval_monomial, V.map_mul, V.map_pow]
      apply add_nonneg _ (nsmul_nonneg hpos.le _)
      by_cases hc : c = 0
      · simp [hc]
      · rw [hv _ hc]
  let p := minpoly L x
  have hc0 : V (algebraMap L F (p.coeff 0)) = 0 :=
    hv _ (minpoly.coeff_zero_ne_zero hx.isIntegral hx0)
  have he : algebraMap L F (p.coeff 0) + x * Polynomial.aeval x p.divX = 0 := by
    have hh := congrArg (Polynomial.aeval x) (Polynomial.X_mul_divX_add p)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hh
    rw [add_comm, hh]
    exact minpoly.aeval L x
  have hlt : V (algebraMap L F (p.coeff 0)) < V (x * Polynomial.aeval x p.divX) := by
    rw [hc0, V.map_mul]
    exact hpos.trans_le (le_add_of_nonneg_right (hpoly p.divX))
  have hh := V.map_add_eq_of_lt_left hlt
  rw [he, V.map_zero, hc0] at hh
  exact (by decide : (⊤ : WithTop ℤ) ≠ 0) hh

private theorem algebraic_val_zero {L F : Type} [Field L] [Field F] [Algebra L F]
    (V : AddValuation F (WithTop ℤ)) (hv : ∀ c : L, c ≠ 0 → V (algebraMap L F c) = 0)
    {x : F} (hx : IsAlgebraic L x) (hx0 : x ≠ 0) : V x = 0 := by
  have h₁ := algebraic_val_le V hv hx hx0
  have h₂ := algebraic_val_le V hv hx.inv (inv_ne_zero hx0)
  rw [V.map_inv] at h₂
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (V.ne_top_iff.mpr hx0)
  rw [← hn] at h₁ h₂ ⊢
  have hn' : n = 0 := by
    change (↑(-n) : WithTop ℤ) ≤ ↑(0 : ℤ) at h₂
    have h₁' : n ≤ 0 := WithTop.coe_le_coe.mp h₁
    have h₂' : -n ≤ 0 := WithTop.coe_le_coe.mp h₂
    omega
  simp [hn']

set_option backward.isDefEq.respectTransparency false in
theorem algebraic_invariants {K F : Type} [Field K] [Field F] [Algebra K F]
    (L : IntermediateField K F) (φ : F →ₐ[K] F) (hφ : ∀ x ∈ L, φ x ∈ L)
    (V : AddValuation F (WithTop ℤ)) (hV : ∀ x ∈ L, x ≠ 0 → V x = 0) :
    ∃ M : IntermediateField K F,
      (∀ x : F, x ∈ M ↔ IsAlgebraic L x) ∧ L ≤ M ∧
      (∀ x ∈ M, φ x ∈ M) ∧ (∀ x ∈ M, x ≠ 0 → V x = 0) ∧
      (∀ x : F, IsAlgebraic M x → x ∈ M) := by
  classical
  let M := (algebraicClosure L F).restrictScalars K
  have hm (x : F) : x ∈ M ↔ IsAlgebraic L x := mem_algebraicClosure_iff
  have hl : L ≤ M := fun x hx => (hm x).mpr (by
    exact (isAlgebraic_algebraMap (A := F) (⟨x,hx⟩ : L)))
  let ψ : L →+* L :=
    { toFun := fun x => ⟨φ x, hφ _ x.property⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ _ _)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ _ _) }
  have hψ : (algebraMap L F).comp ψ = φ.toRingHom.comp (algebraMap L F) := by
    ext x
    rfl
  have hs : ∀ x ∈ M, φ x ∈ M := by
    intro x hx
    apply (hm _).mpr
    exact ((hm x).mp hx).ringHom_of_comp_eq ψ φ.toRingHom
      (RingHom.injective ψ) hψ
  have hv' (x : F) (hx : x ∈ M) (hx0 : x ≠ 0) : V x = 0 :=
    algebraic_val_zero (L := ↥L) V (fun (c : L) hc => hV c c.property (by simpa using hc))
      ((hm x).mp hx) hx0
  refine ⟨M, hm, hl, hs, hv', ?_⟩
  intro x hx
  apply (hm x).mpr
  let _ : Algebra L M := (IntermediateField.inclusion hl).toRingHom.toAlgebra
  have : IsScalarTower L M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic L M := ⟨fun m => by
    apply (IntermediateField.isAlgebraic_iff).mpr
    exact (hm _).mp m.property⟩
  exact hx.restrictScalars L

end DML.Eigen
