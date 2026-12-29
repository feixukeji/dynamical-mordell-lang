module

public import PrimeBoundary
public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria

/-! Compare the scheme-theoretic birational condition with coordinate
fractions, as in PaperLib/RingTheory/Jacobian/Birational.lean,
isBirationalPolyMap_iff_exists_mul_eq. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Vojta.Geometry

variable {A : Type} [CommRing A] [IsDomain A]

theorem affine_fraction (x : (Sp A).Fn) :
    let j := Scheme.Hom.spFn (𝟙 (Sp A))
    ∃ a b : A, b ≠ 0 ∧ j a / j b = x := by
  let j := Scheme.Hom.spFn (𝟙 (Sp A))
  let j' : A →+* (Sp A).Fn :=
    (StructureSheaf.toStalk A (genericPoint (Sp A))).hom
  have he : j = j' := by
    have hm : Sp.map j = Sp.map j' := by
      unfold j
      rw [← Scheme.Hom.ptFn_comp_sp,Category.comp_id]
      exact Spec.fromSpecStalk_eq' (.of A) _
    simpa only [Sp.pre_map] using congrArg Sp.pre hm
  obtain ⟨a,b,hb,hab⟩ := @IsFractionRing.div_surjective A _
    (Sp A).Fn _ j'.toAlgebra (functionField_isFractionRing_of_affine (.of A)) x
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,by change j a / j b = x; rw [he]; exact hab⟩

theorem affine_map_field (σ : A →+* A) [IsDominant (Sp.map σ)] (a : A) :
    (Sp.map σ).mapFn (Scheme.Hom.spFn (𝟙 (Sp A)) a) = Scheme.Hom.spFn (𝟙 (Sp A)) (σ a) := by
  rw [← Scheme.Hom.spFn_comp,← Scheme.Hom.spFn_comp_map,Category.id_comp,Category.comp_id]

variable {K ι : Type} [Field K]

def CoordinateInverse (σ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) : Prop :=
  ∀ i : ι, ∃ a b, σ b ≠ 0 ∧ σ b * X i = σ a

theorem birat_iff_coordinates (σ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K)
    [IsDominant (Sp.map σ.toRingHom)] [LocallyOfFiniteType (Sp.map σ.toRingHom)]
    [IsSeparated (Sp.map σ.toRingHom)] :
    Birat (Sp.map σ.toRingHom) ↔ CoordinateInverse σ := by
  let R := MvPolynomial ι K
  let j := Scheme.Hom.spFn (𝟙 (Sp R))
  let f := (Sp.map σ.toRingHom).mapFn
  have hj : Function.Injective j := spFn_injective _
  have he (a) : f (j a) = j (σ a) := affine_map_field _ _
  rw [birat_iff_bijective_mapFn]
  constructor
  · intro h i
    obtain ⟨z,hz⟩ := h.2 (j (X i))
    obtain ⟨a,b,hb,ha⟩ := affine_fraction z
    have hn : j (σ b) ≠ 0 := by
      rw [← he]
      exact (map_ne_zero _).mpr ((map_ne_zero_iff _ hj).mpr hb)
    change j a / j b = z at ha
    change f z = j (X i) at hz
    rw [← ha,map_div₀,he,he] at hz
    exact ⟨a,b,(map_ne_zero_iff _ hj).mp hn,hj (by
      rw [map_mul,mul_comm]; exact ((div_eq_iff hn).mp hz).symm)⟩
  · intro h
    have gen (i) : j (X i) ∈ f.fieldRange := by
      obtain ⟨a,b,hb,eq⟩ := h i
      refine ⟨j a / j b,?_⟩
      rw [map_div₀,he,he,← eq,map_mul,mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hj).mpr hb)]
    have all (a : MvPolynomial ι K) : j a ∈ f.fieldRange := by
      induction a using MvPolynomial.induction_on with
      | C c => exact ⟨j (C c),by rw [he]; exact congrArg j (σ.commutes c)⟩
      | add a b ha hb => rw [map_add]; exact f.fieldRange.add_mem ha hb
      | mul_X a i ha => rw [map_mul]; exact f.fieldRange.mul_mem ha (gen i)
    refine ⟨f.injective,fun z => ?_⟩
    obtain ⟨a,b,_,hz⟩ := affine_fraction z
    exact RingHom.mem_fieldRange.mp (hz ▸ f.fieldRange.div_mem (all a) (all b))

end DML
