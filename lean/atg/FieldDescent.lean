module

public import RationalCandidate
public import Spread
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Descend the whole return problem to one finitely generated field.
The orbit point need not be separately descended: take its image in the
model. The closed target descends as an ideal, so incidence is exact. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory Order Set Filter TopologicalSpace
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

theorem dim_le_flat_surjective {X Y : Scheme.{0}} (p : X ⟶ Y) [Flat p]
    [AlgebraicGeometry.Surjective p] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [Scheme.topologicalKrullDim_eq,Scheme.topologicalKrullDim_eq,krullDim_eq_iSup_coheight]
  refine iSup_le fun y => ?_
  obtain ⟨x,rfl⟩ := p.surjective y
  refine le_trans (WithBot.coe_mono ?_) (coheight_le_krullDim x)
  refine coheight_le_iff'.mpr fun l hl => ?_
  induction l using RelSeries.inductionOn generalizing x with
  | singleton y => simp
  | cons l y hy ih =>
    simp only [RelSeries.head_cons] at hl
    have h : p x < l.head := hl ▸ hy
    obtain ⟨z,hz,he⟩ := Flat.generalizingMap p (show l.head ⤳ p x from h.le)
    have hxz : x < z := by
      refine lt_iff_le_not_ge.mpr ⟨hz,fun hzx => h.not_ge ?_⟩
      rw [← he]
      exact Specializes.map hzx p.continuous
    rw [RelSeries.cons_length,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (ih z he.symm) 1).trans (coheight_add_one_le hxz)

theorem descend_system {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X : Scheme.{0}} [IsLocallyNoetherian X]
    (π : X ⟶ S.obj ⊤) [IsFP π] [IsQuasiProjective π]
    (f : X ⟶ X) (hf : f ≫ π = π) {Y : Set X} (hy : IsClosed Y) :
    ∀ᶠ i in stages I, ∃ (Z : Scheme.{0}) (q : Z ⟶ S.obj i) (j : X ⟶ Z)
      (g : Z ⟶ Z) (B : Set Z), IsQuasiProjective q ∧ IsPullback j π q (S.map le_top) ∧
      g ≫ q = q ∧ j ≫ g = f ≫ j ∧ IsClosed B ∧ j ⁻¹' B = Y := by
  obtain ⟨i,hi,he⟩ := (Tower.descendsWith_of_spreads (X := S) @IsQuasiProjective
    (f := π) (inferInstance : IsQuasiProjective π)).family.exists_stage
  obtain ⟨Z,q,hcart,hfp,hqp,e,eq⟩ := he hi
  cases e
  cases eq
  have := hcart.good hfp
  have hend := hcart.descends (fun a => (hfp a).toLocallyOfFinitePresentation)
    hcart.natural f hf
  let D := Scheme.IdealSheafData.vanishingIdeal (X := Z.obj ⊤) ⟨Y,hy⟩
  have hsub := Tower.descends_ideal (X := Z) D.fg
  apply (Tower.eventually_after hi).mpr
  filter_upwards [hend,hsub] with a hg hb
  obtain ⟨g,hg,heq⟩ := hg
  obtain ⟨E,_,hE⟩ := hb
  refine ⟨Z.obj a,q a,Z.map le_top,g,E.support,hqp a,hcart le_top,hg,heq,E.support.isClosed,?_⟩
  have hh := E.support_comap (Z.map (i := a) le_top)
  rw [hE] at hh
  exact (congrArg (fun C : Closeds (Z.obj ⊤) => (C : Set (Z.obj ⊤))) hh.symm).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

theorem qp_of_finitely_generated
    (h : ∀ (F : Type) [Field F] [CharZero F],
      (⊤ : IntermediateField ℚ F).FG → QuasiProjectiveDML F)
    (K : Type) [Field K] [CharZero K] : QuasiProjectiveDML K := by
  classical
  intro X π _ hd f hf x Y hy
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have : QuasiCompact π := IsQuasiProjective.quasiCompact
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let S := (RingTower.alg ℚ K).spec
  have : IsFP (show X ⟶ S.obj ⊤ from π) := (⟨⟩ : IsFP π)
  have : IsQuasiProjective (show X ⟶ S.obj ⊤ from π) := inferInstanceAs (IsQuasiProjective π)
  obtain ⟨i,hi,stage⟩ := (descend_system S π f hf hy).exists_stage
  lift i to Finset K using hi
  let F := IntermediateField.adjoin ℚ (i : Set K)
  let a := Sp.map (algebraMap F K)
  obtain ⟨Z,q,j,g,B,hq,sq,hg,he,hB,hY⟩ :
      ∃ (Z : Scheme.{0}) (q : Z ⟶ Sp F) (j : X ⟶ Z) (g : Z ⟶ Z) (B : Set Z),
        IsQuasiProjective q ∧ IsPullback j π q a ∧
        g ≫ q = q ∧ j ≫ g = f ≫ j ∧ IsClosed B ∧ j ⁻¹' B = Y := stage
  have : Flat a := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : Flat j := MorphismProperty.of_isPullback sq.flip (inferInstance : Flat a)
  have : AlgebraicGeometry.Surjective j :=
    MorphismProperty.of_isPullback sq.flip (inferInstance : AlgebraicGeometry.Surjective a)
  have hfg : (⊤ : IntermediateField ℚ F).FG :=
    IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_finset i))
  rw [← hY]
  exact (lift_visits j he.symm x B).mpr
    (h F hfg q ((dim_le_flat_surjective j).trans hd) g hg (j x) B hB)

/-- The remaining arithmetic object has a finitely generated ground
field *and* a rational starting point over this very field. -/
structure ArithmeticCandidate where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  fg : (⊤ : IntermediateField ℚ K).FG
  r : RationalCandidate K

attribute [instance] ArithmeticCandidate.field ArithmeticCandidate.charZero

theorem fg_of_finite_base {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (hK : (⊤ : IntermediateField ℚ K).FG) (a : Sp L ⟶ Sp K) [IsFinite a] :
    (⊤ : IntermediateField ℚ L).FG := by
  let _ := (Sp.pre a).toAlgebra
  have ha : IsFinite (Sp.map (algebraMap K L)) := by
    rw [show Sp.map (algebraMap K L) = a from Sp.map_pre _]
    infer_instance
  have : Module.Finite K L :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mp ha)
  have := IntermediateField.fg_top_iff.mp hK
  have := Algebra.EssFiniteType.of_finiteType K L
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp ℚ K L)

def AllQuasiProjectiveDML : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], QuasiProjectiveDML K

/-- Equivalence, not the assertion that the arithmetic obstruction has
already been excluded. -/
theorem all_iff_no_arithmetic_candidate :
    AllQuasiProjectiveDML ↔ IsEmpty ArithmeticCandidate := by
  constructor
  · intro hall
    exact ⟨fun c => c.r.c.refutes (hall c.K)⟩
  · intro he K _ _ X π _ hd f hf
    refine qp_of_finitely_generated ?_ K π hd f hf
    intro F _ _ hF
    apply qp_iff_no_rational_candidate.mpr
    intro L _ _ a _
    exact ⟨fun r => he.false ⟨L,fg_of_finite_base hF a,r⟩⟩

end DML
