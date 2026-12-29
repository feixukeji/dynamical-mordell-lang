import ReductionSection
import OAI.NumberTheory.PadicHodge.PeriodInvariants.FiniteEtaleWittLift
import Mathlib.RingTheory.WittVector.Compare

/-! The target field of the lifted cycle is finite over ℚ_p. On integers
the extension of W(𝔽_p) ≃ ℤ_p is finite étale. -/
noncomputable section
namespace DML
open OAI.NumberTheory.PadicHodge.PeriodInvariants

theorem finite_fraction_extension (A S Q L : Type) [CommRing A] [CommRing S]
    [Field Q] [Field L] [IsDomain A] [IsDomain S] [Algebra A S]
    [Algebra A Q] [IsFractionRing A Q] [Algebra S L] [IsFractionRing S L]
    [Module.Finite A S] (hinj : Function.Injective (algebraMap A S)) :
    ∃ _ : Algebra Q L, Module.Finite Q L ∧ ∀ b : A,
      algebraMap Q L (algebraMap A Q b) = algebraMap S L (algebraMap A S b) := by
  let f := (algebraMap S L).comp (algebraMap A S)
  have hi : Function.Injective f := (IsFractionRing.injective S L).comp hinj
  let _ := f.toAlgebra
  let j : Q →+* L := IsFractionRing.lift (g := f) hi
  let _ := j.toAlgebra
  have hs : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h (b : A) : algebraMap Q L (algebraMap A Q b) = f b :=
    IsFractionRing.lift_algebraMap (g := f) hi b
  have hq : IsScalarTower A Q L := IsScalarTower.of_algebraMap_eq fun b => (h b).symm
  refine ⟨inferInstance,⟨?_⟩,h⟩
  obtain ⟨s,hs₁,hs₂⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := A) (M := S))
  refine Submodule.fg_def.mpr ⟨_,hs₁.image (algebraMap S L),?_⟩
  have ht := IsFractionRing.ideal_span_singleton_map_subset A (S := S) (L := L) (K := Q)
    (a := 1) (b := s) hi (by rw [hs₂]; exact Set.subset_univ _)
  rw [map_one,Ideal.span_singleton_one] at ht
  exact top_unique (fun x _ => ht (show x ∈ (⊤ : Ideal L) from trivial))

theorem witt_local_field (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] :
    ∃ (_ : Algebra (WittVector p (ZMod p)) (WittVector p k))
      (_ : Algebra ℚ_[p] (FractionRing (WittVector p k))),
      Module.Finite (WittVector p (ZMod p)) (WittVector p k) ∧
      Algebra.Etale (WittVector p (ZMod p)) (WittVector p k) ∧
      Module.Finite ℚ_[p] (FractionRing (WittVector p k)) ∧
      ∀ b : WittVector p (ZMod p),
        algebraMap ℚ_[p] (FractionRing (WittVector p k)) (WittVector.equiv p b : ℤ_[p]) =
          algebraMap (WittVector p k) _ (algebraMap _ _ b) := by
  let _ := ZMod.algebra k p
  have : Module.Finite (ZMod p) k := Module.Finite.of_finite
  have : Algebra.Etale (ZMod p) k := ⟨Algebra.FormallyEtale.of_isSeparable _ _,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let _ := WittAlgebraFunctor.wittAlgebra p (ZMod p) (T := k)
  have hm := FiniteEtaleWittModule.finite p (ZMod p) k
  have hf := FiniteEtaleWittModule.free p (ZMod p) k
  have he := FiniteEtaleWittLift.etale p (ZMod p) k
  let _ := ((algebraMap ℤ_[p] ℚ_[p]).comp (WittVector.equiv p).toRingHom).toAlgebra
  have : IsFractionRing (WittVector p (ZMod p)) ℚ_[p] :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv ℚ_[p]
      (WittVector.equiv p).symm).mp inferInstance
  obtain ⟨a,fin,comm⟩ := finite_fraction_extension (WittVector p (ZMod p))
    (WittVector p k) ℚ_[p] (FractionRing (WittVector p k))
    (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨_,a,hm,he,fin,comm⟩

namespace OrbitModel
open Set Filter AlgebraicGeometry CategoryTheory

/-- Section 12.3 for the orbit of an arithmetic candidate. The model
is chosen before the visit constraint, open, excluded set and prime bound.
The cycle identity holds for actual residue-field-valued morphisms. -/
theorem good_reduction {t : ArithmeticCandidate} (M : OrbitModel t)
    (l : ℕ) (P : ℕ → Prop)
    (hP : ∃ᶠ n in atTop, P n ∧ (⇑t.r.c.f)^[n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier)
    {T : Set t.r.c.X} (hT : IsClosed T) (hn : T ≠ univ) (hf : MapsTo t.r.c.f T T)
    (B : M.V.toScheme.Opens) (hB : (B : Set M.V.toScheme).Nonempty) (bound : ℕ) :
    ∃ y ∈ closedPoints M.V.toScheme, y ∈ B ∧ bound < M.prime y ∧
      ∃ (_ : Fact (M.prime y).Prime) (_ : Finite (M.residue y)),
      let W := WittVector (M.prime y) (M.residue y)
      let L := FractionRing W
      ∃ (_ : Algebra ℚ_[M.prime y] L) (b : Sp W ⟶ M.V.toScheme) (j : t.K →+* L),
        Module.Finite ℚ_[M.prime y] L ∧ Function.Injective j ∧
        (∀ z, (Sp.map WittVector.constantCoeff ≫ b) z = y) ∧
        (∀ n, Sp.map (algebraMap W L) ≫ b ≫ M.point n =
          Sp.map j ≫ t.r.u.val ≫ morphismIterate t.r.c.f n ≫ M.r) ∧
        ∃ m a : ℕ, P m ∧ (⇑t.r.c.f)^[m] t.r.c.x ∈ (t.r.c.chain.layer l).carrier ∧
          0 < a ∧ ∀ n ≥ m,
            (Sp.map WittVector.constantCoeff ≫ b ≫ M.point (n+a) =
              Sp.map WittVector.constantCoeff ≫ b ≫ M.point n) ∧
            M.point n y ∉ closure (M.r '' T) := by
  obtain ⟨y,hy,hb,hbnd,fin,hp,lift,m,a,hm,hit,ha,cy⟩ := M.lifted_cycle l P hP hT hn hf B hB bound
  have : CharP (M.residue y) (M.prime y) := ringChar.charP _
  have : IsDiscreteValuationRing (WittVector (M.prime y) (M.residue y)) :=
    WittVector.isDiscreteValuationRing
  obtain ⟨_,alg,_,_,hfin,_⟩ := witt_local_field (M.prime y) (M.residue y)
  obtain ⟨b,j,red,gen,eq⟩ := M.specialize lift
  exact ⟨y,hy,hb,hbnd,hp,fin,alg,b,j,hfin,j.injective,red,gen,m,a,hm,hit,ha,
    fun n h => ⟨eq _ _ (cy n h).1,(cy n h).2⟩⟩

end OrbitModel
end DML
