module

public import BiratReduction

/-! Descend a birational chart together with the dynamics and target.
Only the two open immersions need spreading. Faithful flatness at
the chosen field stage identifies their composite. -/
@[expose] public noncomputable section
namespace DML.BiratReduction
open AlgebraicGeometry CategoryTheory Set Filter TopologicalSpace
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

variable {I : Type} [Preorder I] [OrderTop I] [Stages I]

theorem descend_chart {Z S : Tower I} [Z.Good]
    {q : ∀ a, Z.obj a ⟶ S.obj a} (hc : Z.Cartesian S q)
    (hl : ∀ a, LocallyOfFinitePresentation (q a))
    (f : Z.obj ⊤ ⟶ Z.obj ⊤) (hf : f ≫ q ⊤ = q ⊤)
    {U : Scheme.{0}} (i : U ⟶ Z.obj ⊤) [IsFP i] [IsOpenImmersion i] [IsDominant i]
    [IsOpenImmersion (i ≫ f)] [IsDominant (i ≫ f)] :
    ∀ᶠ a in stages I, ∀ g : Z.obj a ⟶ Z.obj a,
      Flat (Z.map (i := a) le_top) → AlgebraicGeometry.Surjective (Z.map (i := a) le_top) →
      Z.map le_top ≫ g = f ≫ Z.map le_top → Birat g := by
  obtain ⟨a,ha,he⟩ := (Tower.descendsWith_of_spreads (X := Z) @IsOpenImmersion
    (f := i) (inferInstance : IsOpenImmersion i)).family.exists_stage
  obtain ⟨W,j,hj,hfp,ho,e,eq⟩ := he ha
  cases e
  cases eq
  have := hj.good hfp
  have hca := hc.after ha
  have hla (a' : Tower.After ha) : LocallyOfFinitePresentation (q a'.val) := hl _
  have hlj (a' : Tower.After ha) :
      LocallyOfFinitePresentation (j a' ≫ q a'.val) := by have := hfp a'; infer_instance
  have hv := hca.descends_with hla (hj.comp hca) hlj (j ⊤ ≫ f)
    (by rw [Category.assoc]; exact congrArg (j ⊤ ≫ ·) hf) @IsOpenImmersion inferInstance
  apply (Tower.eventually_after ha).mpr
  filter_upwards [hv] with b hb
  obtain ⟨v,_,pb,hov⟩ := hb
  intro g hflat hsur hg
  have hjb := hj (le_top (a := b))
  have : Flat (W.map (i := b) le_top) := MorphismProperty.of_isPullback hjb.flip hflat
  have : AlgebraicGeometry.Surjective (W.map (i := b) le_top) :=
    MorphismProperty.of_isPullback hjb.flip hsur
  have := Flat.epi_of_flat_of_surjective (W.map (i := b) le_top)
  have heq : j b ≫ g = v := by
    rw [← cancel_epi (W.map (i := b) le_top),← Category.assoc,hjb.w,pb.w,Category.assoc]
    exact congrArg (j ⊤ ≫ ·) hg
  have : IsDominant ((Z.after ha).map (i := b) le_top) := ⟨(Z.map (i := b.val) le_top).surjective.denseRange⟩
  have : IsDominant (W.map (i := b) le_top ≫ j b) := by rw [hjb.w]; infer_instance
  have : IsDominant (W.map (i := b) le_top ≫ v) := by rw [pb.w]; infer_instance
  refine ⟨_,j b,ho b,IsDominant.of_comp (W.map (i := b) le_top) _,?_⟩
  rw [heq]
  exact ⟨hov,IsDominant.of_comp (W.map (i := b) le_top) _⟩

theorem descend_birat
    (S : Tower I) [S.Good] {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (π : X ⟶ S.obj ⊤) [IsFP π] [IsQuasiProjective π]
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) {Y : Set X} (hy : IsClosed Y) :
    ∀ᶠ i in stages I, ∃ (Z : Scheme.{0}) (q : Z ⟶ S.obj i) (j : X ⟶ Z)
      (g : Z ⟶ Z) (B : Set Z), IsQuasiProjective q ∧ IsPullback j π q (S.map le_top) ∧
      g ≫ q = q ∧ j ≫ g = f ≫ j ∧ IsClosed B ∧ j ⁻¹' B = Y ∧
      (IsProjective π → IsProjective q) ∧
      (Flat j → AlgebraicGeometry.Surjective j → Birat g) := by
  obtain ⟨i,hi,he⟩ := (Tower.descendsWith_of_spreads (X := S) @IsQuasiProjective
    (f := π) (inferInstance : IsQuasiProjective π)).family.exists_stage
  obtain ⟨Z,q,hcart,hfp,hqp,e,eq⟩ := he hi
  cases e
  cases eq
  have := hcart.good hfp
  obtain ⟨U,i',_,_,_,_⟩ := hb
  have : AlgebraicGeometry.IsNoetherian (Z.obj ⊤) := inferInstance
  have : QuasiCompact i' := inferInstance
  have : IsFP i' := ⟨⟩
  have hl (a) := (hfp a).toLocallyOfFinitePresentation
  have hchart := descend_chart hcart hl f hf i'
  have hproj : ∀ᶠ a in stages _, IsProjective (q ⊤) → IsProjective (q a) := by
    by_cases hp : IsProjective (q ⊤)
    · exact (hcart.spread @IsProjective hl hp).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hp h).elim
  have hend := hcart.descends (fun a => (hfp a).toLocallyOfFinitePresentation)
    hcart.natural f hf
  let D := Scheme.IdealSheafData.vanishingIdeal (X := Z.obj ⊤) ⟨Y,hy⟩
  have hsub := Tower.descends_ideal (X := Z) D.fg
  apply (Tower.eventually_after hi).mpr
  filter_upwards [hend,hsub,hchart,hproj] with a hg hb hc hp
  obtain ⟨g,hg,heq⟩ := hg
  obtain ⟨E,_,hE⟩ := hb
  refine ⟨Z.obj a,q a,Z.map le_top,g,E.support,hqp a,hcart le_top,hg,heq,E.support.isClosed,?_,hp,
    fun h1 h2 => hc g h1 h2 heq⟩
  have hh := E.support_comap (Z.map (i := a) le_top)
  rw [hE] at hh
  exact (congrArg (fun C : Closeds (Z.obj ⊤) => (C : Set (Z.obj ⊤))) hh.symm).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)


theorem quasi_finite_descend {X Z : Scheme.{0}} (j : X ⟶ Z)
    [AlgebraicGeometry.Surjective j] (f : X ⟶ X) [QuasiCompact f] [LocallyQuasiFinite f]
    (g : Z ⟶ Z) [LocallyOfFiniteType g] (sq : IsPullback j f g j) : LocallyQuasiFinite g := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  obtain ⟨w,rfl⟩ := j.surjective y
  have e := Scheme.image_preimage_eq_of_isPullback sq.flip ({w} : Set X)
  rw [image_singleton] at e
  rw [← e]
  exact (f.finite_preimage_singleton w).image _

theorem from_birat {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f)
    (x : X) (Y : Set X) (hy : IsClosed Y) (bad : ¬ Visits f x Y) :
    ∃ t : ArithmeticCandidate,
      Retains (IsProjective π) (LocallyQuasiFinite f) t.r.c.X t.r.c.π t.r.c.f := by
  classical
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have : QuasiCompact π := IsQuasiProjective.quasiCompact
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let S := (RingTower.alg ℚ K).spec
  have : IsFP (show X ⟶ S.obj ⊤ from π) := (⟨⟩ : IsFP π)
  have : IsQuasiProjective (show X ⟶ S.obj ⊤ from π) := inferInstanceAs (IsQuasiProjective π)
  obtain ⟨i,hi,stage⟩ := (descend_birat S π f hf hb hy).exists_stage
  lift i to Finset K using hi
  let F := IntermediateField.adjoin ℚ (i : Set K)
  let a := Sp.map (algebraMap F K)
  obtain ⟨Z,q,j,g,B,hq,sq,hg,he,hB,hY,hproj,hbir⟩ :
      ∃ (Z : Scheme.{0}) (q : Z ⟶ Sp F) (j : X ⟶ Z) (g : Z ⟶ Z) (B : Set Z),
        IsQuasiProjective q ∧ IsPullback j π q a ∧
        g ≫ q = q ∧ j ≫ g = f ≫ j ∧ IsClosed B ∧ j ⁻¹' B = Y ∧
        (IsProjective π → IsProjective q) ∧
        (Flat j → AlgebraicGeometry.Surjective j → Birat g) := stage
  have : Flat a := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : Flat j := MorphismProperty.of_isPullback sq.flip (inferInstance : Flat a)
  have : AlgebraicGeometry.Surjective j :=
    MorphismProperty.of_isPullback sq.flip (inferInstance : AlgebraicGeometry.Surjective a)
  have hfg : (⊤ : IntermediateField ℚ F).FG :=
    IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_finset i))

  have := qp_noetherian q
  have := IsQuasiProjective.locallyOfFiniteType q
  have : LocallyOfFinitePresentation q :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (g ≫ q) := by rw [hg]; infer_instance
  have := IsFP.lfp_of_comp g q
  have sq' : IsPullback j f g j := IsPullback.of_bot (by rw [hg,hf]; exact sq) he sq
  have hret : Retains (IsProjective π) (LocallyQuasiFinite f) Z q g :=
    ⟨hbir inferInstance inferInstance,hproj,fun _ => quasi_finite_descend j f g sq'⟩
  apply from_fg hfg q ((dim_le_flat_surjective j).trans hd) g hg (j x) B hB _ hret
  intro h
  exact bad (hY ▸ (lift_visits j he.symm x B).mpr h)

end DML.BiratReduction
