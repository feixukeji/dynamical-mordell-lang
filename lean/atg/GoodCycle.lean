module

public import OrbitReduction
public import Mathlib.Data.Nat.Factorial.Basic

/-! Reduction cycles in any specified good open, above any prescribed
residue-characteristic threshold. Applies over all finite-type arithmetic
bases with the given field as their fraction field. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set Filter Function

theorem closed_prime {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    (x : PrimeSpectrum A) (hx : IsClosed {x}) :
    Nat.Prime (ringChar x.asIdeal.ResidueField) := by
  have := jacobson_int
  let f := Sp.map (algebraMap ℤ A)
  have hf : LocallyOfFiniteType f := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have h : IsClosed {PrimeSpectrum.comap (algebraMap ℤ A) x} :=
    f.closePoints_subset_preimage_closedPoints (show x ∈ closedPoints (Sp A) from hx)
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h
  have hn := Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField
  rcases CharP.char_is_prime_or_zero x.asIdeal.ResidueField (ringChar x.asIdeal.ResidueField)
    with hp|h0
  · exact hp
  · have : CharP x.asIdeal.ResidueField 0 := h0 ▸ inferInstanceAs
      (CharP x.asIdeal.ResidueField (ringChar x.asIdeal.ResidueField))
    have := CharP.charP_to_charZero x.asIdeal.ResidueField
    exfalso
    apply hn
    apply le_bot_iff.mp
    intro n hmem
    have hz : algebraMap A x.asIdeal.ResidueField (algebraMap ℤ A n) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr hmem
    change n = 0
    simpa using hz

namespace OrbitModel
variable {t : ArithmeticCandidate} (M : OrbitModel t)

def prime (y : M.V.toScheme) : ℕ :=
  ringChar (show PrimeSpectrum M.A from M.V.ι y).asIdeal.ResidueField

theorem large_prime_open (B : ℕ) :
    ∃ U : M.V.toScheme.Opens, M.e t.r.z ∈ U ∧
      ∀ y ∈ closedPoints M.V.toScheme, y ∈ U → (M.prime y).Prime ∧ B < M.prime y := by
  let d := (B.factorial : M.A)
  let D : (Sp M.A).Opens := PrimeSpectrum.basicOpen d
  refine ⟨M.V.ι ⁻¹ᵁ D,?_,?_⟩
  · change M.V.ι (M.e t.r.z) ∈ D
    rw [← Scheme.Hom.comp_apply,M.generic]
    change algebraMap M.A t.K d ∉ (show PrimeSpectrum t.K from t.r.z).asIdeal
    have hunit : IsUnit (algebraMap M.A t.K d) := by
      unfold d
      rw [map_natCast]
      exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr B.factorial_ne_zero)
    intro h
    exact (show PrimeSpectrum t.K from t.r.z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)
  · intro y hy hu
    have := jacobson_int
    have : IsJacobsonRing M.A := isJacobsonRing_of_finiteType (A := ℤ)
    let x : PrimeSpectrum M.A := M.V.ι y
    have hp := closed_prime x (M.V.ι.closePoints_subset_preimage_closedPoints hy)
    refine ⟨hp,lt_of_not_ge fun hle => ?_⟩
    have hd : d ∉ x.asIdeal := hu
    apply hd
    rw [← Ideal.algebraMap_residueField_eq_zero]
    unfold d
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff _ _ _).mpr (Nat.dvd_factorial hp.pos hle)

theorem generic_avoids {T : Set t.r.c.X} (hT : IsClosed T) (hn : T ≠ univ)
    (hf : MapsTo t.r.c.f T T) (n : ℕ) : M.point n (M.e t.r.z) ∉ closure (M.r '' T) := by
  have hη : IsPreimmersion (M.e ≫ M.V.ι) := by
    rw [M.generic]
    exact IsPreimmersion.of_isLocalization (nonZeroDivisors M.A)
  have hpre := IsPreimmersion.of_comp M.e M.V.ι
  have hr : IsPreimmersion M.r := MorphismProperty.of_isPullback M.square.flip hpre
  have he : M.r ⁻¹' closure (M.r '' T) = T :=
    (M.r.isEmbedding.isInducing.closure_eq_preimage_closure_image T).symm.trans hT.closure_eq
  rw [point_generic]
  intro h
  have ht : (⇑t.r.c.f)^[n] t.r.c.x ∈ T := he.le h
  apply hn
  apply eq_univ_of_univ_subset
  rw [← t.r.c.full,← t.r.c.dense 1 n Nat.zero_lt_one]
  exact hull_subset hT fun j => hf.iterate j ht

theorem invariant_closure {T : Set t.r.c.X} (hf : MapsTo t.r.c.f T T) :
    MapsTo M.F (closure (M.r '' T)) (closure (M.r '' T)) := by
  apply MapsTo.closure _ M.F.continuous
  rintro _ ⟨x,hx,rfl⟩
  rw [← Scheme.Hom.comp_apply,M.compatible,Scheme.Hom.comp_apply]
  exact mem_image_of_mem _ (hf hx)

/-- The good-reduction cycle of §12.3. This works for the prescribed
infinite subsequence P of visits to a layer, on any nonempty open of
the model base, with arbitrarily large residue characteristic. -/
theorem avoiding_cycle (l : ℕ) (P : ℕ → Prop)
    (hP : ∃ᶠ n in atTop, P n ∧ (⇑t.r.c.f)^[n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier)
    {T : Set t.r.c.X} (hT : IsClosed T) (hn : T ≠ univ) (hf : MapsTo t.r.c.f T T)
    (B : M.V.toScheme.Opens) (hB : (B : Set M.V.toScheme).Nonempty) (bound : ℕ) :
    ∃ y ∈ closedPoints M.V.toScheme, y ∈ B ∧ (M.prime y).Prime ∧ bound < M.prime y ∧
      ∃ m a : ℕ, P m ∧ (⇑t.r.c.f)^[m] t.r.c.x ∈ (t.r.c.chain.layer l).carrier ∧
        0 < a ∧ ∀ j ≥ m, M.point (j+a) y = M.point j y ∧ M.point j y ∉ closure (M.r '' T) := by
  obtain ⟨τ,N,ht,hit,col⟩ := M.collisions l P hP
  obtain ⟨U,hu,hchar⟩ := M.large_prime_open bound
  let D := closure (M.r '' T)
  let O : M.V.toScheme.Opens := ⟨⋂ i : Fin N, M.point (τ i.val) ⁻¹' Dᶜ,
    isOpen_iInter_of_finite fun i =>
      isClosed_closure.isOpen_compl.preimage (M.point (τ i.val)).continuous⟩
  have ho : M.e t.r.z ∈ O := mem_iInter.mpr fun i =>
    M.generic_avoids hT hn hf (τ i.val)
  obtain ⟨n,y,hy,⟨hyB,hyU,hyO⟩,j,hj,hjt,he⟩ :=
    (col (B ⊓ (U ⊓ O)) ⟨M.e t.r.z,M.generic_mem B hB,hu,ho⟩).exists
  obtain ⟨hprime,hbound⟩ := hchar y hy hyU
  refine ⟨y,hy,hyB,hprime,hbound,τ j,τ n-τ j,(hit _).1,(hit _).2,
    Nat.sub_pos_of_lt hjt,?_⟩
  have next (b : ℕ) : M.point (b+1) y = M.F (M.point b y) := by
    rw [point_apply,point_apply,iterate_succ_apply']
  exact periodic_avoidance M.F (fun b => M.point b y) next hjt he
    (M.invariant_closure hf) (mem_iInter.mp hyO ⟨j,hj⟩)

end OrbitModel
end DML
