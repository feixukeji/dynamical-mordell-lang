module

public import SingularMarks

/-! Collision on an integral model of the original, possibly singular
quasi-projective curve. No extensions of sections to a resolution are
required. The threshold is independent of the arithmetic model. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MixedTate

variable {K A : Type} [Field K] [CommRing A] [Algebra A K]
    {C V Y : Scheme.{0}} {π : C ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {q : V ⟶ Sp A} {i : C ⟶ V}

theorem chart_iso (sq : IsPullback i π q (Sp.map (algebraMap A K)))
    (j : C ⟶ Y) [IsOpenImmersion j] (hj : j ≫ ρ = π) (U : V.Opens)
    {D : Set Y} (hD : IsClosed D) (he : range ((i ⁻¹ᵁ U).ι ≫ j) = Dᶜ) (z : Sp K) :
    ∃ e : pullback (U.ι ≫ q) (Sp.map (algebraMap A K)) ≅
        pullback ((complement hD).ι ≫ ρ) (Sp.map (algebraMap K K)),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ s : sectionsOf (U.ι ≫ q), ∃ x : C,
        sectionValue ρ hD _ e z s = j x ∧
        U.ι (s.val (Sp.map (algebraMap A K) z)) = i x := by
  let W := complement hD
  let t := (i ⁻¹ᵁ U).ι
  have eq : range (t ≫ j) = range W.ι := by rw [W.range_ι]; exact he
  let b := IsOpenImmersion.isoOfRangeEq (t ≫ j) W.ι eq
  have fac : b.hom ≫ W.ι = t ≫ j := IsOpenImmersion.isoOfRangeEq_hom_fac ..
  have left := (isPullback_morphismRestrict i U).paste_vert sq
  have right : IsPullback b.hom (t ≫ π) (W.ι ≫ ρ) (Sp.map (algebraMap K K)) := by
    rw [show Sp.map (algebraMap K K) = 𝟙 _ from Sp.map_id]
    exact IsPullback.of_horiz_isIso_mono ⟨by
      rw [← Category.assoc,fac,Category.assoc,hj,Category.comp_id]⟩
  let e := left.isoPullback.symm ≪≫ right.isoPullback
  have snd : e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    rw [show e.hom = left.isoPullback.inv ≫ right.isoPullback.hom from rfl,
      Category.assoc,right.isoPullback_hom_snd,left.isoPullback_inv_snd]
  refine ⟨e,snd,fun s => ?_⟩
  let a := sectionBC s (Sp.map (algebraMap A K)) ≫ left.isoPullback.inv ≫ t
  refine ⟨a z,?_,?_⟩
  · change (sectionBC s _ ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) z = j (a z)
    rw [← Scheme.Hom.comp_apply a j]
    apply congrArg (fun f : Sp K ⟶ Y => f z)
    unfold a
    simp only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      right.isoPullback_hom_fst_assoc,fac]
  · have e1 : a ≫ i = (Sp.map (algebraMap A K) ≫ s.val) ≫ U.ι := by
      have hi : t ≫ i = (i ∣_ U) ≫ U.ι := (isPullback_morphismRestrict i U).w.symm
      unfold a
      rw [Category.assoc,Category.assoc,hi,left.isoPullback_inv_fst_assoc,
        ← Category.assoc,sectionBC,pullback.lift_fst]
    exact (congrArg (fun u : Sp K ⟶ V => u z) e1).symm

variable [CharZero K]

/-- If the chosen points have integral lifts on the given model then
late visits collide on a closed fiber with one of a fixed finite prefix. -/
theorem chart_collisions (c : Candidate K) (fg : (⊤ : IntermediateField ℚ K).FG)
    (π : C ⟶ Sp K) [IsQuasiProjective π] [GeometricallyIntegral π]
    (hc : topologicalKrullDim C = 1) (down : C → c.X) (z : Sp K)
    (τ : ℕ → ℕ) (ht : StrictMono τ) (s : ℕ → sectionsOf π)
    (hit : ∀ n, down ((s n).val z) = (⇑c.f)^[τ n] c.x) :
    ∃ N : ℕ, ∀ {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]
      [Algebra R K] [IsFractionRing R K]
      {B : Scheme.{0}} (m : B ⟶ Sp R) [IsSFT m] (k : C ⟶ B)
      (_ : IsPullback k π m (Sp.map (algebraMap R K)))
      (a : ℕ → sectionsOf m),
      (∀ n, (a n).val (Sp.map (algebraMap R K) z) = k ((s n).val z)) →
      ∀ᶠ n in atTop, ∃ y ∈ closedPoints (Sp R), ∃ l : Fin N, (a l.val).val y = (a n).val y := by
  classical
  obtain ⟨Z,p,j,hp,hg,hj,_,hjπ,hd⟩ := projective_closure π
  have hdZ := hd.trans hc
  obtain ⟨N,hN⟩ := singular_marks p hdZ
  refine ⟨N,?_⟩
  intro R _ _ _ _ B m _ k sq a he
  let marks := fun l : Fin N => (s l.val).val z
  let early := fun l : Fin N => a l.val
  let U := puncture early
  let T := k ⁻¹ᵁ U
  have hT : (T : Set C) = (range marks)ᶜ :=
    marks_preimage sq z early (fun l => s l.val) (fun l => he l.val)
  let D := (range (T.ι ≫ j))ᶜ
  have hD : IsClosed D := (T.ι ≫ j).isOpenEmbedding.isOpen_range.isClosed_compl
  have im : range (T.ι ≫ j) = j '' (range marks)ᶜ := by
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,range_comp,T.range_ι,hT]
  have hinj : Function.Injective (fun n => (s n).val z) :=
    fun n m h => ht.injective (c.distinct ((hit n).symm.trans ((congrArg down h).trans (hit m))))
  have hne : D ≠ univ := by
    intro h
    have hmem := h.ge (Set.mem_univ (j ((s N).val z)))
    change j ((s N).val z) ∉ range (T.ι ≫ j) at hmem
    rw [im] at hmem
    apply hmem
    refine ⟨_,?_,rfl⟩
    rintro ⟨l,hl⟩
    exact l.isLt.ne (hinj hl)
  have := IsProjective.isProper p
  have := GeometricallyIntegral.isIntegral_of_subsingleton p
  have := LocallyOfFiniteType.jacobsonSpace p
  have := qp_noetherian π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType p
  have hfin := (finite_closed_curve hdZ hD hne).1
  have hcard : N ≤ D.ncard := by
    have inj : Function.Injective (j ∘ marks) :=
      j.isEmbedding.injective.comp (hinj.comp Fin.val_injective)
    have sub : range (j ∘ marks) ⊆ D := by
      rintro _ ⟨l,rfl⟩
      change j (marks l) ∉ range (T.ι ≫ j)
      rw [im]
      rintro ⟨w,hw,hew⟩
      exact hw ⟨l,(j.isEmbedding.injective hew).symm⟩
    simpa only [Set.ncard_range_of_injective inj,Nat.card_fin] using Set.ncard_le_ncard sub hfin
  obtain ⟨e,ee,ev⟩ := chart_iso sq j hjπ U hD (compl_compl _).symm z
  have : Nonempty C := ⟨(s 0).val z⟩
  let F := down ∘ Function.invFun k
  let G := down ∘ Function.invFun j
  have fk (x : C) : F (k x) = down x := congrArg down
    (Function.leftInverse_invFun (model_injective sq) x)
  have gj (x : C) : G (j x) = down x := congrArg down
    (Function.leftInverse_invFun j.isEmbedding.injective x)
  have comp (w : sectionsOf (U.ι ≫ m)) :
      F (U.ι (w.val (Sp.map (algebraMap R K) z))) =
        G (sectionValue p hD _ e z w) := by
    obtain ⟨x,hx,hx'⟩ := ev w
    rw [hx,hx',fk,gj]
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType m
  have col := c.collisions p hD _ fg (IntermediateField.fg_top K K) hdZ hne (hN D hD hne hcard)
    e ee z G m U.ι rfl early (marked_cover early) F comp
  filter_upwards [ht.tendsto_atTop.eventually col] with n hn
  apply hn (a n)
  rw [he,fk,hit]

end DML
