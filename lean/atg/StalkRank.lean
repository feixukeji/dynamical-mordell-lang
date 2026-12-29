module

public import MaximalFibre
public import Mathlib.RingTheory.LocalRing.Length
public import StalkCoefficients

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing

private theorem stalk_length_algebra {K A : Type} [Field K] [CommRing A] [IsLocalRing A]
    [Algebra K A] (σ : A →+* K) (hσ : ∀ c : K, σ (algebraMap K A c) = c)
    (I : Ideal A) (h : Module.length A (A ⧸ I) ≠ ⊤) :
    FiniteDimensional K (A ⧸ I) ∧
      (Module.finrank K (A ⧸ I) : ℕ∞) = Module.length A (A ⧸ I) := by
  have hs : Function.Surjective ((residue A).comp (algebraMap K A)) := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    refine ⟨σ a, ?_⟩
    change residue A (algebraMap K A (σ a)) = residue A a
    apply sub_eq_zero.mp
    rw [← map_sub]
    by_contra hn
    have hu := (residue_ne_zero_iff_isUnit _).mp hn
    have hu' := hu.map σ
    rw [map_sub, hσ, sub_self] at hu'
    exact not_isUnit_zero hu'
  have hs' : Function.Surjective (algebraMap (ResidueField K) (ResidueField A)) := by
    intro y
    obtain ⟨c, hc⟩ := hs y
    refine ⟨residue K c, ?_⟩
    change (ResidueField.map (algebraMap K A)) (residue K c) = y
    rw [← RingHom.comp_apply, ResidueField.map_comp_residue]
    exact hc
  have hlen : Module.length K (A ⧸ I) = Module.length A (A ⧸ I) := by
    rw [IsLocalRing.length_restrictScalars K A (A ⧸ I),
      Module.length_eq_of_surjective (M := ResidueField A) hs', Module.length_eq_finrank, Module.finrank_self, Nat.cast_one, mul_one]
  have hfin := (Module.length_ne_top_iff (R := K) (M := A ⧸ I)).mp (hlen ▸ h)
  have : IsNoetherian K (A ⧸ I) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  have : FiniteDimensional K (A ⧸ I) := inferInstance
  exact ⟨inferInstance, (Module.length_eq_finrank K (A ⧸ I)).symm.trans hlen⟩

set_option backward.isDefEq.respectTransparency false in
theorem stalk_length_rank {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (z : X) (hz : IsClosed {z}) (I : Ideal (X.Os z))
    (h : Module.length (X.Os z) (X.Os z ⧸ I) ≠ ⊤) :
    let := (π.spOs z).toAlgebra
    FiniteDimensional K (X.Os z ⧸ I) ∧
      (Module.finrank K (X.Os z ⧸ I) : ℕ∞) = Module.length (X.Os z) (X.Os z ⧸ I) := by
  let := (π.spOs z).toAlgebra
  obtain ⟨σ,_,hσ⟩ := exists_stalk_coefficient_retraction π z hz
  exact stalk_length_algebra σ hσ I h

end DML.Ramification
