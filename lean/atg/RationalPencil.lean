module

public import InvariantRatio
public import AlgebraicInvariants
public import DivisorRestriction
public import SimpleInvariant
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The field of ratios injects into the rational function field of
the exceptional line. Its relative algebraic closure still does, and
Lüroth yields a generator stable under pullback up to a rational map. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
open IntermediateField

structure RationalPencil (K : Type) [Field K] [Algebra K F] (φ : F →ₐ[K] F)
    (V : AddValuation F (WithTop ℤ)) where
  r : F
  nonconstant : r ∉ (⊥ : IntermediateField K F)
  closed : ∀ x : F, IsAlgebraic (IntermediateField.adjoin K {r}) x →
    x ∈ IntermediateField.adjoin K {r}
  trivial : ∀ x ∈ IntermediateField.adjoin K {r}, x ≠ 0 → V x = 0
  num : Polynomial K
  den : Polynomial K
  denom_ne : Polynomial.aeval r den ≠ 0
  commutes : φ r = Polynomial.aeval r num / Polynomial.aeval r den

theorem pencil_generator (L : IntermediateField K F) (hne : L ≠ ⊥)
    (φ : F →ₐ[K] F) (hφ : ∀ a ∈ L, φ a ∈ L)
    (hV : ∀ a ∈ L, a ≠ 0 → V a = 0) {x y : F} (E : DivisorChart K V x y) :
    ∃ B : RationalPencil K φ V, L ≤ IntermediateField.adjoin K {B.r} := by
  obtain ⟨M,_,hle,hm,hv,hc⟩ := algebraic_invariants L φ hφ V hV
  obtain ⟨j⟩ := divisor_restriction E M hv
  have hne' : M ≠ ⊥ := fun e => hne (le_bot_iff.mp (hle.trans e.le))
  obtain ⟨r,_,hr,eq,he⟩ := simple_invariant M hne' j φ hm
  obtain ⟨P,Q,heq⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp he
  have hq : Polynomial.aeval r Q ≠ 0 := by
    intro hz
    rw [hz,div_zero] at heq
    have h := φ.injective (heq.trans (map_zero φ).symm)
    exact hr (h.symm ▸ (⊥ : IntermediateField K F).zero_mem)
  rw [eq] at hle hv hc
  exact ⟨⟨r,hr,hc,hv,P,Q,hq,heq⟩,hle⟩

theorem RationalPencil.transcendental [IsAlgClosed K] {φ : F →ₐ[K] F}
    (B : RationalPencil K φ V) : Transcendental K B.r := by
  rintro ⟨P,hp,he⟩
  have hroot : B.r ∈ (P.map (algebraMap K F)).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hp)).mpr
      ((Polynomial.eval_map _ _).trans ((Polynomial.aeval_def B.r P).symm.trans he))
  rw [(IsAlgClosed.splits P).roots_map] at hroot
  obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp hroot
  exact B.nonconstant (IntermediateField.mem_bot.mpr ⟨c,hc⟩)

variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)
    {φ : F →ₐ[K] F} {d : ℕ} (hd : 1 < d)
    (he : ∀ q, V (φ q) = d • V q)
    (g : PlaneExpression ![a,b] V φ d)

include E S hd he g in
theorem pencil_of_slope [CharZero K] {s : ℝ} (hs : 0 < s) (hsq : s^2 = β)
    (bound : SlopeBound K ![a,b] V s) :
    ∃ (n : ℕ) (B : RationalPencil K φ V), 0 < n ∧ s = n ∧
      ratioField ![a,b] n E.trivial ≤ IntermediateField.adjoin K {B.r} := by
  obtain ⟨n,hn,hns,hne,ht,hφ⟩ := invariant_ratio_field E S hd he g hs hsq bound
  obtain ⟨B,hB⟩ := pencil_generator _ hne φ hφ ht E
  exact ⟨n,B,hn,hns,hB⟩

end DML.Eigen
