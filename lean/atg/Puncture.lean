module

public import Collision
public import FieldDescent

/-! Puncturing the integral model along the chosen early sections commutes
with taking its generic fibre. This constructs the comparison isomorphism
and the compatibility of section values used by the collision argument. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {K A : Type} [Field K] [CommRing A] [Algebra A K] [IsFractionRing A K]
  {C V : Scheme.{0}} {π : C ⟶ Sp K} {q : V ⟶ Sp A} [IsSeparated q]
  {i : C ⟶ V} {I : Type*} [Finite I]

def puncture (early : I → sectionsOf q) : V.Opens :=
  ⟨(⋃ j, range (early j).val)ᶜ, (isClosed_iUnion_of_finite (fun j => by
    have : IsClosedImmersion ((early j).val ≫ q) := by rw [(early j).property]; infer_instance
    have := IsClosedImmersion.of_comp (early j).val q
    exact (early j).val.isClosedMap.isClosed_range)).isOpen_compl⟩

theorem marked_cover (early : I → sectionsOf q) (w : V)
    (hw : w ∉ range (puncture early).ι) : ∃ j, (early j).val (q w) = w := by
  rw [Scheme.Opens.range_ι] at hw
  obtain ⟨j,y,rfl⟩ := Set.mem_iUnion.mp
    (not_not.mp (show ¬ w ∉ ⋃ j, range (early j).val from hw))
  have hy : q ((early j).val y) = y := by
    rw [← Scheme.Hom.comp_apply (early j).val q, (early j).property]; rfl
  exact ⟨j,congrArg (early j).val hy⟩

omit [IsSeparated q] in
theorem model_injective (sq : IsPullback i π q (Sp.map (algebraMap A K))) :
    Function.Injective i := by
  have : IsPreimmersion (Sp.map (algebraMap A K)) := .of_isLocalization A⁰
  have : IsPreimmersion i := MorphismProperty.of_isPullback sq.flip this
  exact i.isEmbedding.injective

theorem marks_preimage (sq : IsPullback i π q (Sp.map (algebraMap A K))) (z : Sp K)
    (a : I → sectionsOf q) (s : I → sectionsOf π)
    (he : ∀ j, (a j).val (Sp.map (algebraMap A K) z) = i ((s j).val z)) :
    i ⁻¹' (puncture a : Set V) = (range fun j => (s j).val z)ᶜ := by
  ext x
  apply not_congr
  constructor
  · intro h
    obtain ⟨j,y,hy⟩ := mem_iUnion.mp h
    have ey : y = Sp.map (algebraMap A K) z := calc
      y = q ((a j).val y) := by rw [← Scheme.Hom.comp_apply,(a j).property]; rfl
      _ = q (i x) := congrArg q hy
      _ = Sp.map (algebraMap A K) z := by
        rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,Subsingleton.elim (π x) z]
    exact ⟨j,model_injective sq ((he j).symm.trans ((congrArg _ ey.symm).trans hy))⟩
  · rintro ⟨j,rfl⟩
    exact mem_iUnion.mpr ⟨j,_,he j⟩

omit [IsSeparated q] [IsFractionRing A K] in
theorem puncture_iso (sq : IsPullback i π q (Sp.map (algebraMap A K)))
    {D : Set C} (hD : IsClosed D) (U : V.Opens) (hu : i ⁻¹' (U : Set V) = Dᶜ) (z : Sp K) :
    ∃ e : pullback (U.ι ≫ q) (Sp.map (algebraMap A K)) ≅
        pullback ((complement hD).ι ≫ π) (Sp.map (algebraMap K K)),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ s : sectionsOf (U.ι ≫ q), i (sectionValue π hD _ e z s) =
        U.ι (s.val (Sp.map (algebraMap A K) z)) := by
  let W := complement hD
  have hsub : range (W.ι ≫ i) ⊆ range U.ι := by
    rw [U.range_ι,Scheme.Hom.comp_base,TopCat.coe_comp,range_comp,W.range_ι]
    apply image_subset_iff.mpr
    rw [hu]
    exact Subset.rfl
  let t := IsOpenImmersion.lift U.ι (W.ι ≫ i) hsub
  have ht : t ≫ U.ι = W.ι ≫ i := IsOpenImmersion.lift_fac ..
  have pb := IsOpenImmersion.isPullback t W.ι U.ι i ht.symm (by
    ext1
    rw [Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange, U.range_ι,
      Scheme.Hom.coe_opensRange, W.range_ι]
    exact hu)
  have left := pb.paste_vert sq
  have right : IsPullback (𝟙 W.toScheme) (W.ι ≫ π) (W.ι ≫ π) (Sp.map (algebraMap K K)) := by
    rw [show Sp.map (algebraMap K K) = 𝟙 _ from Sp.map_id]
    exact .of_id_fst
  let e := left.isoPullback.symm ≪≫ right.isoPullback
  have snd : e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    rw [show e.hom = left.isoPullback.inv ≫ right.isoPullback.hom from rfl,
      Category.assoc,right.isoPullback_hom_snd,left.isoPullback_inv_snd]
  refine ⟨e,snd,fun s => ?_⟩
  have fst : e.hom ≫ pullback.fst _ _ ≫ W.ι ≫ i = pullback.fst _ _ ≫ U.ι := by
    rw [show e.hom = left.isoPullback.inv ≫ right.isoPullback.hom from rfl,
      Category.assoc,right.isoPullback_hom_fst_assoc,Category.id_comp,← ht,
      left.isoPullback_inv_fst_assoc]
  have hs : (sectionBC s (Sp.map (algebraMap A K)) ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ≫ i =
      (Sp.map (algebraMap A K) ≫ s.val) ≫ U.ι := by
    simp only [Category.assoc,fst,sectionBC,pullback.lift_fst_assoc]
  exact congrArg (fun f : Sp K ⟶ V => f z) hs

variable [CharZero K] [Algebra.FiniteType ℤ A]
  [LocallyOfFiniteType q] [QuasiCompact q] [IsProjective π] [GeometricallyIntegral π]
  [SmoothOfRelativeDimension 1 π]

/-- Apply the puncture construction to a given infinite set of visits.
Neither a model of the complement nor a compatibility map on its sections
is an input here. Only lifts of the visits to the unpunctured model are used. -/
theorem collisions_on_model (c : Candidate K) (fg : (⊤ : IntermediateField ℚ K).FG)
    (sq : IsPullback i π q (Sp.map (algebraMap A K))) (z : Sp K)
    (τ : ℕ → ℕ) (ht : StrictMono τ) (s : ℕ → sectionsOf π) (down : C → c.X)
    (hit : ∀ n, down ((s n).val z) = (⇑c.f)^[τ n] c.x)
    (N : ℕ) (hD : IsClosed (range fun j : Fin N => (s j.val).val z))
    (hne : (range fun j : Fin N => (s j.val).val z) ≠ univ)
    (hg : GeomLogGeneral π (range fun j : Fin N => (s j.val).val z))
    (a : ℕ → sectionsOf q)
    (he : ∀ n, (a n).val (Sp.map (algebraMap A K) z) = i ((s n).val z)) :
    ∀ᶠ n in atTop, ∃ y ∈ closedPoints (Sp A), ∃ j : Fin N, (a j.val).val y = (a n).val y := by
  let b := fun j : Fin N => a j.val
  let U := puncture b
  have hu := marks_preimage sq z b (fun j => s j.val) (fun j => he j.val)
  obtain ⟨e,ee,ev⟩ := puncture_iso sq hD U hu z
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have hd : topologicalKrullDim C = 1 := by
    obtain ⟨_,h⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
      (inferInstance : SmoothOfRelativeDimension 1 π)
    simpa using Numerical.Pure.dim (show Numerical.Pure π 1 from h)
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  let F := down ∘ Function.invFun i
  have hf (w : C) : F (i w) = down w :=
    congrArg down (Function.leftInverse_invFun (model_injective sq) w)
  have comp (w : sectionsOf (U.ι ≫ q)) :
      F (U.ι (w.val (Sp.map (algebraMap A K) z))) =
        down (sectionValue π hD _ e z w) := by rw [← ev w,hf]
  have collision := c.collisions π hD _ fg (IntermediateField.fg_top K K) hd hne hg
    e ee z down q U.ι rfl b (marked_cover b) F comp
  filter_upwards [ht.tendsto_atTop.eventually collision] with n hn
  apply hn (a n)
  rw [he,hf,hit]

/-- Every layer has a smooth projective model and a sequence of actual
rational lifts with a *fixed* finite initial set of marks. For every
arithmetic model supporting sections through those lifts, almost every
lift specializes to an earlier mark at some closed point. The closed
point can depend on n, and the model need not be proper. -/
theorem ArithmeticCandidate.marked_collisions (t : ArithmeticCandidate) (l : ℕ) :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp t.K) (down : Y → t.r.c.X),
      IsProjective ρ ∧ GeometricallyIntegral ρ ∧ SmoothOfRelativeDimension 1 ρ ∧
      ¬ GeomLogGeneral ρ ∅ ∧
      ∃ (τ : ℕ → ℕ) (s : ℕ → sectionsOf ρ) (N : ℕ),
        StrictMono τ ∧ Function.Injective (fun n => (s n).val t.r.z) ∧
        (∀ n, down ((s n).val t.r.z) = (⇑t.r.c.f)^[τ n] t.r.c.x ∧
          (⇑t.r.c.f)^[τ n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) ∧
        ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] [Algebra R t.K] [IsFractionRing R t.K]
          (W : Scheme.{0}) (w : W ⟶ Sp R) [IsSeparated w] [LocallyOfFiniteType w] [QuasiCompact w]
          (r : Y ⟶ W) (_ : IsPullback r ρ w (Sp.map (algebraMap R t.K)))
          (a : ℕ → sectionsOf w),
          (∀ n, (a n).val (Sp.map (algebraMap R t.K) t.r.z) = r ((s n).val t.r.z)) →
          ∀ᶠ n in atTop, ∃ y ∈ closedPoints (Sp R), ∃ j < N, j < n ∧ (a j).val y = (a n).val y := by
  obtain ⟨Y,ρ,down,hp,hi,hs,τ,s,N,ht,hinj,hit,hD,hne,hg⟩ :=
    t.r.c.marked_model t.r.u t.r.z t.r.point l
  refine ⟨Y,ρ,down,hp,hi,hs,not_general_of_visits t.fg ρ s t.r.z hinj,τ,s,N,ht,hinj,hit,?_⟩
  intro R _ _ _ _ W w _ _ _ r sq a ha
  have col := collisions_on_model t.r.c t.fg sq t.r.z τ ht s down
    (fun n => (hit n).1) N hD hne hg a ha
  filter_upwards [col,eventually_ge_atTop N] with n hn hN
  obtain ⟨y,hy,j,he⟩ := hn
  exact ⟨y,hy,j.val,j.isLt,j.isLt.trans_le hN,he⟩

end DML
