module

public import StalkCoordinates

/-! Every local germ at the chart origin has a polynomial numerator
and a polynomial denominator with nonzero constant term. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K}

namespace Axes

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
omit [CharZero K] [IsAlgClosed K] in
theorem chart_polynomial (hc : u.Centered p) (b : Γ(space K,PSpace.relChart (Sp K) u.i)) :
    let hp := (PSpace.isUnit_relX (Sp K) u.i p).mp hc.1
    ∃ P : Poly K, (space K).toFn p ((space K).germOs _ p hp b) = aeval u.coords P := by
  let S := space K
  let U := PSpace.relChart (Sp K) u.i
  let hp := (PSpace.isUnit_relX (Sp K) u.i p).mp hc.1
  let E : Poly K ≃+* Γ(S,U) := (MvPolynomial.renameEquiv K u.e).toRingEquiv.trans
    (PSpace.relChartSpecEquiv (CommRingCat.of K) u.i)
  let J := (S.toFn p).comp ((S.germOs U p hp).comp E.toRingHom)
  have hC (c : K) : J (C c) = algebraMap K S.Fn c := by
    change S.toFn p (S.germOs U p hp (PSpace.relChartSpecEquiv (CommRingCat.of K) u.i
      ((renameEquiv K u.e) (C c)))) = (base K).spFn c
    rw [renameEquiv_apply,rename_C,PSpace.relChartSpecEquiv_C]
    have he := Scheme.Hom.comp_germOs_appLE (base K)
      (show U ≤ (base K) ⁻¹ᵁ (⊤ : (Sp K).Opens) by simp) hp
    have h := DFunLike.congr_fun he (Sp.global c)
    rw [← (base K).toFn_spOs p c]
    congr 1
    convert h.symm using 1
    · rfl
    · change (base K).rawMap (Sp.raw c) p = _
      rw [Scheme.Hom.rawMap_apply,Sp.raw_eq_germ]
      rfl
  have hX (j : Fin 2) : J (X j) = u.coords j + algebraMap K S.Fn (u.c j) := by
    change S.toFn p (S.germOs U p hp (PSpace.relChartSpecEquiv (CommRingCat.of K) u.i
      ((renameEquiv K u.e) (X j)))) =
        (xGen K (u.idx j) / xGen K u.i - (base K).spFn (u.c j)) + (base K).spFn (u.c j)
    rw [renameEquiv_apply,rename_X,PSpace.relChartSpecEquiv_X,sub_add_cancel,eq_div_iff hc.gen_ne]
    have he := congrArg (S.toFn p) (PSpace.relX_mul_relRatio (Sp K) u.i (u.idx j) p hp)
    rw [map_mul,(PSpace.reg_relX (Sp K) u.i _).toFn,
      (PSpace.reg_relX (Sp K) (u.idx j) _).toFn] at he
    rw [mul_comm]
    apply mul_left_cancel₀ ((PSpace.relO1 (Sp K) (Fin 3)).coeff_ne_zero p)
    simpa only [mul_assoc] using he
  obtain ⟨Q,rfl⟩ := E.surjective b
  change ∃ P : Poly K, J Q = aeval u.coords P
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨C c,by rw [hC,aeval_C]⟩
  | add a b ha hb =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨Q,hQ⟩ := hb
    exact ⟨P+Q,by rw [map_add,hP,hQ,map_add]⟩
  | mul_X a i ha =>
    obtain ⟨P,hP⟩ := ha
    exact ⟨P*(X i + C (u.c i)),by rw [map_mul,hP,hX,map_mul,map_add,aeval_X,aeval_C]⟩

set_option backward.isDefEq.respectTransparency false in
theorem germ_polynomial_unit (hc : u.Centered p) (hcl : IsClosed {p})
    (r : (space K).Os p) (P : Poly K) (h : (space K).toFn p r = aeval u.coords P) :
    IsUnit r ↔ constantCoeff P ≠ 0 := by
  let _ := ((base K).spOs p).toAlgebra
  obtain ⟨σ,_,hσ⟩ := exists_stalk_coefficient_retraction (base K) p hcl
  obtain ⟨z,hz,hm⟩ := stalk_coordinates hc
  have h0 (i) : σ (z i) = 0 := by
    by_contra hn
    exact (mem_nonunits_iff.mp (hm i)) ((isUnit_map_iff σ _).mp (isUnit_iff_ne_zero.mpr hn))
  have he (Q : Poly K) : (space K).toFn p (aeval z Q) = aeval u.coords Q ∧
      σ (aeval z Q) = constantCoeff Q := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C,aeval_C,constantCoeff_C]
      exact ⟨(base K).toFn_spOs p c,hσ c⟩
    | add a b ha hb => simp only [map_add,ha.1,ha.2,hb.1,hb.2,and_self]
    | mul_X a i ha => simp only [map_mul,aeval_X,ha.1,ha.2,hz,h0,constantCoeff_X,and_self]
  rw [← isUnit_map_iff σ,isUnit_iff_ne_zero,(space K).toFn_injective p
    (h.trans (he P).1.symm),(he P).2]

theorem stalk_fraction (hc : u.Centered p) (hcl : IsClosed {p}) (r : (space K).Os p) :
    ∃ P Q : Poly K, constantCoeff Q ≠ 0 ∧
      (space K).toFn p r = aeval u.coords P / aeval u.coords Q ∧
      (IsUnit r ↔ constantCoeff P ≠ 0) := by
  let S := space K
  let U := PSpace.relChart (Sp K) u.i
  let hp := (PSpace.isUnit_relX (Sp K) u.i p).mp hc.1
  have hU : IsAffineOpen U := PSpace.isAffineOpen_relChart (Sp K) u.i
  let _ := (S.germOs U p hp).toAlgebra
  let I := (hU.primeIdealOf ⟨p,hp⟩).asIdeal
  have : IsLocalization.AtPrime (S.Os p) I := hU.isLocalization_stalk ⟨p,hp⟩
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj I.primeCompl r
  have hu : IsUnit (S.germOs U p hp b.val) := IsLocalization.map_units (S.Os p) b
  change r * S.germOs U p hp b.val = S.germOs U p hp a at he
  obtain ⟨P,hP⟩ := chart_polynomial hc a
  obtain ⟨Q,hQ⟩ := chart_polynomial hc b.val
  refine ⟨P,Q,(germ_polynomial_unit hc hcl _ _ hQ).mp hu,?_,?_⟩
  · rw [← hP,← hQ,eq_div_iff (hu.map (S.toFn p)).ne_zero,← map_mul,he]
  · rw [← germ_polynomial_unit hc hcl _ _ hP,← he,IsUnit.mul_iff,and_iff_left hu]

end Axes
end DML.ProjectivePlane
