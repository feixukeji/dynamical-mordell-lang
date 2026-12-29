import P1Polarization
import RelativePicard
import AffineParameter
import StandardP1Cut

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

private theorem frame_iso_all {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {L M : X.Line} {a : X.Fn} (ha : a ≠ 0)
    (h : ∀ x : X, LocalUnit x ((M/L).coeff x * a)) : L.Isomorphic M := by
  have hs : (M/L).Reg ((M/L).extendFn a) :=
    fun x => ((localUnit_iff ha).mp (h x)).1.regAt_extendFn
  have hu : IsUnit ((M/L).extendFn a) := by
    apply Pi.isUnit_iff.mpr
    intro x
    obtain ⟨u,hu⟩ := h x
    have he : (M/L).extendFn a x = u.val := X.toFn_injective x
      (((localUnit_iff ha).mp (h x)).1.toFn_extendFn.trans hu.symm)
    rw [he]
    exact u.isUnit
  exact ⟨hu.unit,principal_mul_eq_iff.mpr hs⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem cyclic_of_one_point_frame {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) (h : SmoothN π 1)
    {A : X.Line} {y : X} (hy : IsClosed {y}) {s : X.Raw} (hs : Cut (incl y) A s)
    (frame : ∀ L : X.Line, ∃ a : X.Fn, a ≠ 0 ∧
      ∀ x : X, x ≠ y → LocalUnit x (L.coeff x * a)) :
    ∀ L : X.Line, ∃ n : ℤ, (A^n).Isomorphic L := by
  classical
  have := h.smooth
  have := π.isRegularLocalRing y
  have := π.isDomain_os y
  have he := π.rdim_eq y
  rw [h.rdim, height_zero_of_closed hy, zero_add, Scheme.coheight_of_regular] at he
  have := dvr_of_embedding_dim (X.Os y) (Nat.cast_injective (R := ℕ∞) he.symm)
  have hirr : Irreducible (s y) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hs.toCuts.stalk, stalk_at_prime]
  have hs0 : X.atGen s ≠ 0 := (gen_unit_of_ne hs.toCuts.reg
    (fun he => (hs.regular y).ne_zero (congrFun he y))).ne_zero
  intro L
  obtain ⟨a,ha,hgood⟩ := frame L
  obtain ⟨n,hn⟩ := local_strip hirr (mul_ne_zero (L.coeff_ne_zero y) ha)
  let M := L / A^n
  let b := a / (X.atGen s)^n
  have hb : b ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hs0)
  have hg (x : X) : LocalUnit x (M.coeff x * b) := by
    have heq : M.coeff x * b = (L.coeff x * a) / ((A.coeff x * X.atGen s)^n) := by
      dsimp only [M,b]
      rw [coeff_div, coeff_zpow, mul_zpow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [heq]
    by_cases hx : x = y
    · subst x
      rw [← (hs.toCuts.reg y).toFn]
      exact hn
    · have hu : IsUnit (s x) := hs.toCuts.isUnit_iff.mpr (by
        rw [(incl y).mem_support_ker, locus_range, hy.closure_eq]
        exact hx)
      have hu' : LocalUnit x (A.coeff x * X.atGen s) := by
        rw [← (hs.toCuts.reg x).toFn]
        exact LocalUnit.of_unit hu
      rw [div_eq_mul_inv]
      exact (hgood x hx).mul (hu'.zpow n).inv
  have hm := frame_iso_all hb (L := 1) (M := M) (fun x => by simpa using hg x)
  have hh := hm.symm.mul (LineBundle.Isomorphic.refl (A^n))
  rw [one_mul, show M * A^n = L by simp [M]] at hh
  exact ⟨n,hh.symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem affine_closed_parameter {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} [Nonempty U] [UniqueFactorizationMonoid Γ(X,U)]
    (hU : IsAffineOpen U) (x : U) (hx : IsClosed {x.val})
    [IsDiscreteValuationRing (X.Os x)] :
    ∃ t : X.Os x, Irreducible t ∧ ∀ y : U,
      y.val ≠ x.val → LocalUnit y.val (X.toFn x t) := by
  let P := (hU.primeIdealOf x).asIdeal
  have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (DML.Picard.affine_height hU x)
  let b := Submodule.IsPrincipal.generator P
  have hP : Ideal.span {b} = P := Submodule.IsPrincipal.span_singleton_generator _
  let _ := (X.germOs U x x.property).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) P := hU.isLocalization_stalk x
  refine ⟨X.germOs U x x.property b,?_,?_⟩
  · apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    have he := IsLocalization.AtPrime.map_eq_maximalIdeal P (X.Os x)
    rw [← hP,Ideal.map_span,image_singleton] at he
    exact he.symm
  intro y hn
  rw [DML.Picard.germ_eq x b, ← DML.Picard.germ_eq y b]
  apply LocalUnit.of_unit
  let Q := (hU.primeIdealOf y).asIdeal
  let _ := (X.germOs U y y.property).toAlgebra
  have : IsLocalization.AtPrime (X.Os y) Q := hU.isLocalization_stalk y
  apply (IsLocalization.AtPrime.isUnit_to_map_iff (X.Os y) Q b).mpr
  intro hb
  have hle : P ≤ Q := by rw [← hP,Ideal.span_singleton_le_iff_mem]; exact hb
  have he : hU.primeIdealOf x ⤳ hU.primeIdealOf y :=
    (PrimeSpectrum.le_iff_specializes ..).mp hle
  have hs := he.map hU.fromSpec.continuous
  rw [hU.fromSpec_primeIdealOf,hU.fromSpec_primeIdealOf] at hs
  exact hn (mem_singleton_iff.mp (hx.closure_eq ▸ specializes_iff_mem_closure.mp hs))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem affine_curve_frame {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (h : SmoothN π 1) (dim : topologicalKrullDim X = 1)
    {U : X.Opens} [Nonempty U] [UniqueFactorizationMonoid Γ(X,U)]
    (hU : IsAffineOpen U) (L : X.Line) :
    ∃ a : X.Fn, a ≠ 0 ∧ ∀ x : X, x ∈ U → LocalUnit x (L.coeff x * a) := by
  classical
  have := h.smooth
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  let W : Set X := {x | L.Regular x 1 ∧ (L⁻¹).Regular x 1}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun _ hx =>
    hx.1.eventually.and hx.2.eventually
  have hg : genericPoint X ∈ W :=
    ⟨regular_genericPoint L 1, regular_genericPoint L⁻¹ 1⟩
  have hf := OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve dim
    hW.isClosed_compl (show Wᶜ ≠ univ from fun he => (he.ge (mem_univ _)) hg)
  have hgood (x : X) (hx : x ∉ Wᶜ) : LocalUnit x (L.coeff x * 1) :=
    (localUnit_iff one_ne_zero).mpr (by
      have hh : x ∈ W := not_not.mp hx
      simpa only [W, mem_ofPred_eq, inv_one] using hh)
  have aux (T : Finset X) : (∀ x ∈ T, x ∈ U ∧ IsClosed {x}) →
      ∀ (M : X.Line) (b : X.Fn), b ≠ 0 →
      (∀ x : X, x ∈ U → x ∉ T → LocalUnit x (M.coeff x * b)) →
      ∃ a : X.Fn, a ≠ 0 ∧ ∀ x : X, x ∈ U → LocalUnit x (M.coeff x * a) := by
    induction T using Finset.induction_on with
    | empty => exact fun _ M b hb hg => ⟨b,hb,fun x hx => hg x hx (by simp)⟩
    | @insert x T hx ih =>
      intro ht M b hb hg'
      obtain ⟨hxu,hxc⟩ := ht x (Finset.mem_insert_self ..)
      have := π.isRegularLocalRing x
      have := π.isDomain_os x
      have he := π.rdim_eq x
      rw [h.rdim, height_zero_of_closed hxc, zero_add, Scheme.coheight_of_regular] at he
      have := dvr_of_embedding_dim (X.Os x) (Nat.cast_injective (R := ℕ∞) he.symm)
      obtain ⟨t,hir,htu⟩ := affine_closed_parameter hU ⟨x,hxu⟩ hxc
      have ht0 : X.toFn x t ≠ 0 := (map_ne_zero_iff _ (X.toFn_injective x)).mpr hir.ne_zero
      obtain ⟨n,hn⟩ := local_strip hir (mul_ne_zero (M.coeff_ne_zero x) hb)
      refine ih (fun y hy => ht y (Finset.mem_insert_of_mem hy)) M
        (b / (X.toFn x t)^n) (div_ne_zero hb (zpow_ne_zero _ ht0)) ?_
      intro y hy hyT
      rw [← mul_div_assoc]
      by_cases hyx : y = x
      · subst y; exact hn
      rw [div_eq_mul_inv]
      exact (hg' y hy (by simp [hyx,hyT])).mul ((htu ⟨y,hy⟩ hyx).zpow n).inv
  obtain ⟨a,ha,hg'⟩ := aux (hf.1.toFinset.filter (· ∈ U)) (by
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    exact ⟨h2,hf.2 (hf.1.mem_toFinset.mp h1)⟩) L 1 one_ne_zero (by
      intro x hx hxt
      apply hgood x
      intro hw
      exact hxt (Finset.mem_filter.mpr ⟨hf.1.mem_toFinset.mpr hw,hx⟩))
  exact ⟨a,ha,hg'⟩

end DML.Ramification

namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem p1_cyclic (K : Type) [Field K] :
    ∀ L : (source K).Line, ∃ n : ℤ, ((PSpace.relO1 (Sp K) (Fin 2))^n).Isomorphic L := by
  classical
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstance
  let y : source K := ProjectiveLine.center (Sp K) 1 (IsLocalRing.closedPoint K)
  let U : (source K).Opens := PSpace.relChart (Sp K) 0
  have hr : range (⇑(ProjectiveLine.center (Sp K) 1)) = (U : Set (source K))ᶜ :=
    ProjectiveLine.range_center (Sp K) (one_ne_zero : (1 : Fin 2) ≠ 0)
  have hr' : range (⇑(ProjectiveLine.center (Sp K) 1)) = {y} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_singleton_iff.mpr (congrArg (ProjectiveLine.center (Sp K) 1)
        (Subsingleton.elim z (IsLocalRing.closedPoint K)))
    · intro hx
      exact ⟨IsLocalRing.closedPoint K, (mem_singleton_iff.mp hx).symm⟩
  have hy : IsClosed {y} := by
    have hc : IsClosed (range (⇑(ProjectiveLine.center (Sp K) 1))) := by
      rw [hr]
      exact U.isOpen.isClosed_compl
    rwa [hr'] at hc
  have hU (x : source K) : x ∈ U ↔ x ≠ y := by
    have hh : (U : Set (source K))ᶜ = {y} := hr.symm.trans hr'
    have hh' : (U : Set (source K)) = ({y} : Set (source K))ᶜ := by
      simpa using congrArg (fun s : Set (source K) => sᶜ) hh
    change x ∈ (U : Set (source K)) ↔ _
    rw [hh']
    rfl
  have hg : genericPoint (source K) ≠ y := by
    intro he
    have hh := Scheme.dim_eq_height (x := genericPoint (source K)) (fun w => genericPoint_specializes w)
    rw [Line.source_dim, he, height_zero_of_closed hy] at hh
    exact one_ne_zero (WithBot.coe_eq_coe.mp hh)
  have : Nonempty U := ⟨⟨genericPoint _, (hU _).mpr hg⟩⟩
  have hUaff : IsAffineOpen U := PSpace.isAffineOpen_relChart _ _
  have e : Γ(Sp K, ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have : UniqueFactorizationMonoid Γ(Sp K, ⊤) :=
    e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : UniqueFactorizationMonoid Γ(source K, U) :=
    (PSpace.relChartEquiv (Sp K) (0 : Fin 2)).toMulEquiv.uniqueFactorizationMonoid inferInstance
  intro L
  apply cyclic_of_one_point_frame (lineBase K) (Line.source_smooth K) hy (standard_p1_cut K)
  intro M
  obtain ⟨a,ha,hg⟩ := affine_curve_frame (lineBase K) (Line.source_smooth K)
    (Line.source_dim K) hUaff M
  exact ⟨a,ha,fun x hx => hg x ((hU x).mpr hx)⟩

end DML.ProjectivePlane
