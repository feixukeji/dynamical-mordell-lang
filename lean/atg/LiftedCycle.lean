module

public import WittLift

/-! A simultaneous place for the actual orbit and its prescribed collision.
The map on the model ring reduces to the chosen closed point, and the
map on the field agrees with it on every integral element of that ring. -/
@[expose] public noncomputable section
namespace DML.OrbitModel
open Set Filter AlgebraicGeometry CategoryTheory

variable {t : ArithmeticCandidate} (M : OrbitModel t)

abbrev residue (y : M.V.toScheme) :=
  (show PrimeSpectrum M.A from M.V.ι y).asIdeal.ResidueField

def LiftsAt (y : M.V.toScheme) [Fact (M.prime y).Prime] : Prop :=
  ∃ (i : M.A →+* WittVector (M.prime y) (M.residue y))
    (j : t.K →+* FractionRing (WittVector (M.prime y) (M.residue y))),
    Function.Injective i ∧
    WittVector.constantCoeff.comp i = algebraMap M.A (M.residue y) ∧
    ∀ a : M.A, j (algebraMap M.A t.K a) = algebraMap _ _ (i a)

theorem lift_open :
    ∃ O : M.V.toScheme.Opens, M.e t.r.z ∈ O ∧
      ∀ y ∈ closedPoints M.V.toScheme, y ∈ O → Finite (M.residue y) ∧
        ∀ hp : Fact (M.prime y).Prime, @LiftsAt t M y hp := by
  have := Function.Injective.isDomain _ (IsFractionRing.injective M.A t.K)
  obtain ⟨f,hf,n,a,h⟩ := generic_chart (A := M.A) t.fg
  let D : (Sp M.A).Opens := PrimeSpectrum.basicOpen f
  refine ⟨M.V.ι ⁻¹ᵁ D,?_,?_⟩
  · change M.V.ι (M.e t.r.z) ∈ D
    rw [← Scheme.Hom.comp_apply,M.generic]
    change algebraMap M.A t.K f ∉ (show PrimeSpectrum t.K from t.r.z).asIdeal
    have hu := isUnit_iff_ne_zero.mpr ((injective_iff_map_eq_zero (algebraMap M.A t.K)).mp
      (IsFractionRing.injective M.A t.K) f |>.mt hf)
    intro hm
    exact (show PrimeSpectrum t.K from t.r.z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
  intro y hy hD
  have := jacobson_int
  have : IsJacobsonRing M.A := isJacobsonRing_of_finiteType (A := ℤ)
  let x : PrimeSpectrum M.A := M.V.ι y
  have hfin : Finite (M.residue y) := closed_finite x
    (M.V.ι.closePoints_subset_preimage_closedPoints hy)
  refine ⟨hfin,fun hp => ?_⟩
  let k := M.residue y
  let S := Localization.Away f
  have : IsDomain S := IsLocalization.Away.isDomain S hf
  have hu : IsUnit (algebraMap M.A k f) := isUnit_iff_ne_zero.mpr fun he =>
    (show f ∉ x.asIdeal from hD) (Ideal.algebraMap_residueField_eq_zero.mp he)
  let g : S →+* k := IsLocalization.Away.lift f hu
  obtain ⟨z,hz,hred⟩ := witt_embedding k (M.prime y) n g
  let W := WittVector (M.prime y) k
  let i := z.comp (algebraMap M.A S)
  have hi : Function.Injective i := hz.comp (IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf))
  have : CharP k (M.prime y) := ringChar.charP k
  have : IsDiscreteValuationRing W := WittVector.isDiscreteValuationRing
  have : IsDomain W := inferInstance
  let w := algebraMap W (FractionRing W)
  have hw : Function.Injective (w.comp i) := (IsFractionRing.injective W _).comp hi
  let j : t.K →+* FractionRing W := IsFractionRing.lift (K := t.K) (L := FractionRing W) (g := w.comp i) hw
  have hj (b : M.A) : j (algebraMap M.A t.K b) = w (i b) := by
    exact IsFractionRing.lift_algebraMap (K := t.K) (L := FractionRing W) (g := w.comp i) hw b
  refine ⟨i,j,hi,?_,hj⟩
  unfold i
  rw [← RingHom.comp_assoc,hred]
  exact RingHom.ext (fun b => IsLocalization.Away.lift_eq (S := S) f hu b)

theorem lifted_cycle (l : ℕ) (P : ℕ → Prop)
    (hP : ∃ᶠ n in atTop, P n ∧ (⇑t.r.c.f)^[n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier)
    {T : Set t.r.c.X} (hT : IsClosed T) (hn : T ≠ univ) (hf : MapsTo t.r.c.f T T)
    (B : M.V.toScheme.Opens) (hB : (B : Set M.V.toScheme).Nonempty) (bound : ℕ) :
    ∃ y ∈ closedPoints M.V.toScheme, y ∈ B ∧ bound < M.prime y ∧ Finite (M.residue y) ∧
      ∃ hp : Fact (M.prime y).Prime, @LiftsAt t M y hp ∧
      ∃ m a : ℕ, P m ∧ (⇑t.r.c.f)^[m] t.r.c.x ∈ (t.r.c.chain.layer l).carrier ∧
        0 < a ∧ ∀ j ≥ m, M.point (j+a) y = M.point j y ∧ M.point j y ∉ closure (M.r '' T) := by
  obtain ⟨O,ho,lifts⟩ := M.lift_open
  obtain ⟨y,hy,⟨hb,hyO⟩,hp,hbnd,hcy⟩ :=
    M.avoiding_cycle l P hP hT hn hf (B ⊓ O) ⟨_,M.generic_mem B hB,ho⟩ bound
  obtain ⟨fin,lift⟩ := lifts y hy hyO
  exact ⟨y,hy,hb,hbnd,fin,⟨hp⟩,lift ⟨hp⟩,hcy⟩

end DML.OrbitModel
