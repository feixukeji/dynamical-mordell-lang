module

public import BiratDescent
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-! The dimension bound in Theorem 1.1 survives arbitrary field
extensions, including transcendental extensions. No irreducibility
hypothesis is needed for Noether normalization on affine charts. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order TopologicalSpace

variable {K L : Type} [Field K] [Field L] {X W : Scheme.{0}}

theorem dim_of_finite_surjective (π : X ⟶ Sp K) [LocallyOfFiniteType π]
    (g : W ⟶ X) [IsFinite g] (hg : Function.Surjective g) :
    topologicalKrullDim W = topologicalKrullDim X := by
  apply le_antisymm (IntegralFibers.dim_le g)
  rw [Scheme.topologicalKrullDim_eq X,krullDim_eq_iSup_height]
  apply iSup_le
  intro x
  obtain ⟨z,rfl⟩ := hg x
  exact (WithBot.coe_mono (π.height_apply_le g z)).trans (Scheme.height_le_dim z)

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem dim_affine {A : Type} [CommRing A] [Nontrivial A]
    (π : Sp A ⟶ Sp K) [LocallyOfFiniteType π] (e : Sp L ⟶ Sp K)
    (j : W ⟶ Sp A) (q : W ⟶ Sp L) (sq : IsPullback j q π e) :
    topologicalKrullDim W ≤ topologicalKrullDim (Sp A) := by
  let _ := (Sp.pre π).toAlgebra
  let _ := (Sp.pre e).toAlgebra
  have he : Sp.map (algebraMap K L) = e := Sp.map_pre e
  have ha : Sp.map (algebraMap K A) = π := Sp.map_pre π
  have : LocallyOfFiniteType (Sp.map (algebraMap K A)) := ha.symm ▸ inferInstanceAs
    (LocallyOfFiniteType π)
  have : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Sp.map (algebraMap K A))))
  obtain ⟨n,g,hinj,hg⟩ := exists_finite_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin n) K
  let B := MvPolynomial (Fin n) L
  let a := Sp.map g.toRingHom
  let p := Sp.map (algebraMap K R)
  let r := Sp.map (algebraMap L B)
  let b := Sp.map (algebraMap R B)
  have hbase : IsPullback b r p e := by
    rw [← he]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout K L R B)).flip
  have hp : a ≫ p = π := by
    unfold a p
    rw [← Sp.map_comp,show g.toRingHom.comp (algebraMap K R) = algebraMap K A from
      RingHom.ext g.commutes,ha]
  let u := hbase.lift (j ≫ a) q (by rw [Category.assoc,hp,sq.w])
  have hu : u ≫ b = j ≫ a := hbase.lift_fst ..
  have hr : u ≫ r = q := hbase.lift_snd ..
  have pb : IsPullback j u a b := IsPullback.of_bot (by rw [hp,hr]; exact sq) hu.symm hbase
  have : IsFinite a := (IsFinite.SpecMap_iff _).mpr hg
  have : IsFinite u := MorphismProperty.of_isPullback pb (inferInstance : IsFinite a)
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K R))
  have hsur : Function.Surjective a :=
    (show g.toRingHom.Finite from hg).to_isIntegral.comap_surjective hinj
  rw [dim_of_finite_surjective p a hsur]
  apply (IntegralFibers.dim_le u).trans
  rw [topologicalKrullDim_sp,topologicalKrullDim_sp]
  unfold R B
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]


theorem dimension (π : X ⟶ Sp K) [LocallyOfFiniteType π] (e : Sp L ⟶ Sp K)
    (j : W ⟶ X) (q : W ⟶ Sp L) (sq : IsPullback j q π e) :
    topologicalKrullDim W = topologicalKrullDim X := by
  have : LocallyOfFiniteType q :=
    MorphismProperty.of_isPullback sq (inferInstance : LocallyOfFiniteType π)
  have : Flat e := by
    let _ := (Sp.pre e).toAlgebra
    have he : Flat (Sp.map (algebraMap K L)) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    rwa [show Sp.map (algebraMap K L) = e from Sp.map_pre _] at he
  have : AlgebraicGeometry.Surjective e := ⟨Function.surjective_to_subsingleton _⟩
  have : Flat j := MorphismProperty.of_isPullback sq.flip (inferInstance : Flat e)
  have : AlgebraicGeometry.Surjective j :=
    MorphismProperty.of_isPullback sq.flip (inferInstance : AlgebraicGeometry.Surjective e)
  refine le_antisymm ?_ (dim_le_flat_surjective j)
  rw [Scheme.topologicalKrullDim_eq W,krullDim_eq_iSup_height]
  apply iSup_le
  intro w
  obtain ⟨U,hU,hw,_⟩ := exists_isAffineOpen_mem_and_subset
    (show j w ∈ (⊤ : X.Opens) from trivial)
  let i := hU.fromSpec
  obtain ⟨z,hz⟩ := (show j w ∈ range i by rw [hU.range_fromSpec]; exact hw)
  let b := pullback.snd i j
  have pb := IsPullback.of_hasPullback i j
  obtain ⟨y,_,rfl⟩ := Scheme.exists_preimage_of_isPullback pb z w hz
  have : Nontrivial Γ(X,U) := ⟨0,1,fun h => z.isPrime.one_notMem (h ▸ z.asIdeal.zero_mem)⟩
  rw [q.height_eq_of_isOpenImmersion b y]
  exact (Scheme.height_le_dim y).trans
    ((dim_affine (i ≫ π) e (pullback.fst i j) (b ≫ q) (pb.paste_vert sq)).trans
      i.isEmbedding.isInducing.topologicalKrullDim_le)

end DML.Extension
