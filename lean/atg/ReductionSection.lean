module

public import LiftedCycle

/-! Realize the selected place on the arithmetic model and specialize
actual iterates as morphisms, including equality as residue-field points. -/
@[expose] public noncomputable section
namespace DML.OrbitModel
open Set Filter AlgebraicGeometry CategoryTheory IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData

variable {t : ArithmeticCandidate} (M : OrbitModel t)

theorem point_eq_on_fiber {k : Type} [Field k] (β : Sp k ⟶ M.V.toScheme)
    {y : M.V.toScheme} (hβ : ∀ z, β z = y) {m n : ℕ} (he : M.point m y = M.point n y) :
    β ≫ M.point m = β ≫ M.point n := by
  have hm : M.point m ≫ M.w = 𝟙 _ := (M.orbit m).1
  have hn : M.point n ≫ M.w = 𝟙 _ := (M.orbit n).1
  have : IsClosedImmersion (M.point n ≫ M.w) := by rw [hn]; infer_instance
  have := IsClosedImmersion.of_comp (M.point n) M.w
  have hk : (M.point n).ker ≤ (β ≫ M.point m).ker := by
    rw [← Scheme.IdealSheafData.map_bot (β ≫ M.point m),← Scheme.nilradical_eq_bot,← vanishingIdeal_top,
      map_vanishingIdeal,← le_support_iff_le_vanishingIdeal]
    apply TopologicalSpace.Closeds.closure_le.mpr
    rw [Scheme.Hom.support_ker]
    rintro _ ⟨z,_,rfl⟩
    rw [Scheme.Hom.comp_apply,hβ,he]
    exact subset_closure (mem_range_self _)
  let b := IsClosedImmersion.lift _ _ hk
  have hb : b ≫ M.point n = β ≫ M.point m := IsClosedImmersion.lift_fac ..
  have eq := congrArg (fun g => g ≫ M.w) hb
  simp only [Category.assoc,hm,hn,Category.comp_id] at eq
  exact hb.symm.trans (by rw [eq])

theorem specialize {y : M.V.toScheme} [Fact (M.prime y).Prime] [Finite (M.residue y)]
    (lift : M.LiftsAt y) :
    let W := WittVector (M.prime y) (M.residue y)
    ∃ (b : Sp W ⟶ M.V.toScheme) (j : t.K →+* FractionRing W),
      (∀ z, (Sp.map WittVector.constantCoeff ≫ b) z = y) ∧
      (∀ n, Sp.map (algebraMap W (FractionRing W)) ≫ b ≫ M.point n =
        Sp.map j ≫ t.r.u.val ≫ morphismIterate t.r.c.f n ≫ M.r) ∧
      ∀ m n, M.point m y = M.point n y →
        Sp.map WittVector.constantCoeff ≫ b ≫ M.point m =
        Sp.map WittVector.constantCoeff ≫ b ≫ M.point n := by
  let k := M.residue y
  let W := WittVector (M.prime y) k
  have : CharP k (M.prime y) := ringChar.charP k
  have : IsDiscreteValuationRing W := WittVector.isDiscreteValuationRing
  let π : W →+* k := WittVector.constantCoeff
  obtain ⟨i,j,_,hi,hj⟩ := lift
  have hr (z : Sp k) : (Sp.map π ≫ Sp.map i) z = M.V.ι y := by
    rw [← Sp.map_comp, show π.comp i = _ from hi]
    let x : PrimeSpectrum M.A := M.V.ι y
    apply PrimeSpectrum.ext
    ext a
    change algebraMap M.A x.asIdeal.ResidueField a ∈ (show PrimeSpectrum k from z).asIdeal ↔ a ∈ x.asIdeal
    rw [(show PrimeSpectrum k from z).asIdeal.eq_bot_of_prime,Ideal.mem_bot,
      Ideal.algebraMap_residueField_eq_zero]
  have hs : range (Sp.map i) ⊆ range M.V.ι := by
    rintro _ ⟨z,rfl⟩
    have h : Sp.map π (closedPoint k) = closedPoint W := by
      apply PrimeSpectrum.ext
      ext a
      change π a ∈ maximalIdeal k ↔ a ∈ maximalIdeal W
      rw [Ideal.eq_bot_of_prime (maximalIdeal k),Ideal.mem_bot]
      apply not_iff_not.mp
      rw [notMem_maximalIdeal]
      exact ⟨WittVector.isUnit_of_coeff_zero_ne_zero a,fun ha => (ha.map π).ne_zero⟩
    have hy := hr (closedPoint k)
    change Sp.map i (Sp.map π (closedPoint k)) = M.V.ι y at hy
    rw [h] at hy
    exact ((specializes_closedPoint z).map (Sp.map i).continuous).mem_open
      M.V.ι.isOpenMap.isOpen_range (hy.symm ▸ mem_range_self y)
  let b := IsOpenImmersion.lift M.V.ι (Sp.map i) hs
  have hb : b ≫ M.V.ι = Sp.map i := IsOpenImmersion.lift_fac ..
  have hβ (z : Sp k) : (Sp.map π ≫ b) z = y := by
    apply M.V.ι.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,Category.assoc,hb,hr]
  have hg : Sp.map (algebraMap W (FractionRing W)) ≫ b = Sp.map j ≫ M.e := by
    rw [← cancel_mono M.V.ι,Category.assoc,hb,Category.assoc,M.generic,
      ← Sp.map_comp,← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun a => (hj a).symm)
  refine ⟨b,j,hβ,fun n => ?_,fun m n h => ?_⟩
  · rw [← Category.assoc,hg,Category.assoc]
    exact congrArg (Sp.map j ≫ ·) (M.orbit n).2
  · rw [← Category.assoc,← Category.assoc]
    exact M.point_eq_on_fiber _ hβ h

end DML.OrbitModel
