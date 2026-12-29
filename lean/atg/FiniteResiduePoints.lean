module

public import SmoothCycle
public import SurfaceStatement

/-! A finite-type model over ℤ has only finitely many maps from
the spectrum of a given finite field. The residue cycle must repeat
as a field-valued point, not just on the underlying space. -/
@[expose] public noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Function

variable (k : Type) [Field k] [Finite k]

theorem finite_maps (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    Finite (R →+* k) := by
  obtain ⟨n,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType ℤ R)
  apply Finite.of_injective
    (fun f : R →+* k => fun i : n => f (g (MvPolynomial.X i)))
  intro a b h
  have e : a.toIntAlgHom.comp g = b.toIntAlgHom.comp g :=
    MvPolynomial.algHom_ext (congrFun h)
  ext r
  obtain ⟨i,rfl⟩ := hg r
  exact DFunLike.congr_fun e i

theorem finite_affine {R : Type} [CommRing R] (p : Sp R ⟶ Sp ℤ)
    [LocallyOfFiniteType p] : Finite (Sp k ⟶ Sp R) := by
  have hp : Sp.map (algebraMap ℤ R) = p := by
    rw [Subsingleton.elim (algebraMap ℤ R) (Sp.pre p),Sp.map_pre]
  have : LocallyOfFiniteType (Sp.map (algebraMap ℤ R)) := by rw [hp]; infer_instance
  have : Algebra.FiniteType ℤ R := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Sp.map (algebraMap ℤ R))))
  have := finite_maps k R
  exact Finite.of_injective Sp.pre (LeftInverse.injective (g := Sp.map) Sp.map_pre)

theorem finite_points {X : Scheme.{0}} (p : X ⟶ Sp ℤ)
    [LocallyOfFiniteType p] [QuasiCompact p] : Finite (Sp k ⟶ X) := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  let U := X.affineCover.finiteSubcover
  have (i : U.I₀) : Finite (Sp k ⟶ U.X i) := by
    have : IsAffine (U.X i) :=
      inferInstanceAs (IsAffine (X.affineCover.X (X.affineCover.idx i.val)))
    let j := (U.X i).isoSpec
    have : Finite (Sp k ⟶ Spec Γ(U.X i,⊤)) := finite_affine (R := Γ(U.X i,⊤)) k (j.inv ≫ U.f i ≫ p)
    exact Finite.of_injective (fun a : Sp k ⟶ U.X i => a ≫ j.hom)
      (fun _ _ e => (cancel_mono j.hom).mp e)
  apply Finite.of_surjective
    (fun v : Σ i : U.I₀, (Sp k ⟶ U.X i) => v.2 ≫ U.f v.1)
  intro b
  let z : Sp k := Classical.ofNonempty
  let i := U.idx (b z)
  have hr : range b ⊆ range (U.f i) := by
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z]
    exact U.covers _
  exact ⟨⟨i,IsOpenImmersion.lift (U.f i) b hr⟩,IsOpenImmersion.lift_fac ..⟩

end DML.Reduction
