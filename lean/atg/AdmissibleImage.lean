module

public import Vertical
public import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralLifts

/-! Transfer the upstream integral finiteness theorem to admissible
images of sections. The exceptional set is fixed on the projective
target even when the arithmetic model varies with the source curve. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {K : Type} [Field K] [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
    {Y : Scheme.{0}} (ρ : Y ⟶ Sp K) [IsProjective ρ] [GeometricallyIntegral ρ]
    {D : Set Y} (hD : IsClosed D) (hne : D ≠ univ) (hg : GeomLogGeneral ρ D)
include fg hD hne hg

theorem finite_model_values {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    [Algebra R K] [IsFractionRing R K] {M : Scheme.{0}} {m : M ⟶ Sp R}
    [IsSFT m] {r : Y ⟶ M} (sq : IsPullback r ρ m (Sp.map (algebraMap R K)))
    (W : M.Opens) (hw : r ⁻¹' (W : Set M) = Dᶜ)
    (z : Sp K) :
    {x : Y | x ∉ exceptional ρ D ∧ ∃ a : sectionsOf (W.ι ≫ m),
      W.ι (a.val (Sp.map (algebraMap R K) z)) = r x}.Finite := by
  have he : range ((r ⁻¹ᵁ W).ι ≫ 𝟙 Y) = Dᶜ := by
    rw [Category.comp_id,Scheme.Opens.range_ι]
    exact hw
  obtain ⟨e,hπ,hv⟩ := chart_iso sq (𝟙 Y) (Category.id_comp _) W hD he z
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType m
  have fin := (integralFiniteness fg ρ D hD hne hg
    (IntermediateField.fg_top (F := K) (E := K))).2 (W.ι ≫ m) e hπ
  apply (fin.image (sectionValue ρ hD _ e z)).subset
  rintro x ⟨hx,a,ha⟩
  obtain ⟨v,he,hval⟩ := hv a
  have h : sectionValue ρ hD _ e z a = x :=
    he.trans (model_injective sq (hval.symm.trans ha))
  refine ⟨a,?_,h⟩
  rintro _ ⟨w,rfl⟩
  rw [Subsingleton.elim w z]
  change sectionValue ρ hD _ e z a ∉ exceptional ρ D
  rwa [h]

theorem finite_admissible_values {P : Set (Sp K ⟶ Y)}
    (hp : Lang.Admissible ρ D P) (z : Sp K) :
    {y : Y | y ∉ exceptional ρ D ∧ ∃ x ∈ P, x z = y}.Finite := by
  have := IsProjective.isProper ρ
  have : IsSFT ρ := ⟨⟩
  by_cases hd : D = ∅
  · have fin := (integralFiniteness fg ρ D hD hne hg
      (IntermediateField.fg_top (F := K) (E := K))).1 hd
    apply (fin.image (fun x => x z)).subset
    rintro _ ⟨ho,x,hx,rfl⟩
    refine ⟨x,⟨(hp.rational x hx).trans Sp.map_id.symm,?_⟩,rfl⟩
    rintro _ ⟨w,rfl⟩
    rwa [Subsingleton.elim w z]
  obtain ⟨A,_,_,_,_,M,m,_,r,sq⟩ := arithmetic_model fg ρ
  let η := Sp.map (algebraMap A K)
  have := Function.Injective.isDomain _ (IsFractionRing.injective A K)
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  have : IsPreimmersion η := .of_isLocalization A⁰
  have : IsDominant η := dominant_Sp _ (IsFractionRing.injective A K)
  have hi := IsGenericInclusion.of_isDominant η
  have : IsPreimmersion r := MorphismProperty.of_isPullback sq.flip hi.isPreimmersion
  let B := closure (r '' D)
  have eq : r ⁻¹' B = D :=
    (r.isEmbedding.isInducing.closure_eq_preimage_closure_image D).symm.trans hD.closure_eq
  obtain ⟨U,i,hi',lift⟩ := hp.exists_lifts hd hi m r sq.w isClosed_closure eq.le
  have hu : η z ∈ U := by rw [← hi']; exact (i z).property
  obtain ⟨R,_,_,_,_,b,_,hb,hr⟩ := principal_arithmetic_open U z hu
  let a := IsOpenImmersion.lift U.ι b (by rw [U.range_ι]; exact hr)
  have ha : a ≫ U.ι = b := IsOpenImmersion.lift_fac ..
  let θ := Sp.map (algebraMap R K)
  have hai : θ ≫ a = i := by rw [← cancel_mono U.ι,Category.assoc,ha,hi']; exact hb
  let p := pullback.snd m b
  let q := pullback.fst m b
  have : IsSFT p := inferInstanceAs (IsSFT (pullback.snd m b))
  let j := pullback.lift r (ρ ≫ θ) (show r ≫ m = (ρ ≫ θ) ≫ b by
    rw [Category.assoc,hb,sq.w])
  have hj : j ≫ q = r := pullback.lift_fst ..
  have hj' : j ≫ p = ρ ≫ θ := pullback.lift_snd ..
  have pb : IsPullback j ρ p θ := IsPullback.of_right
    (by rw [hj,hb]; exact sq) hj' (.of_hasPullback m b)
  let W : (pullback m b).Opens := ⟨q ⁻¹' Bᶜ,isClosed_closure.isOpen_compl.preimage q.continuous⟩
  have hw : j ⁻¹' (W : Set ↥(pullback m b)) = Dᶜ := by
    ext y
    change q (j y) ∉ B ↔ y ∉ D
    rw [← Scheme.Hom.comp_apply,hj,← mem_preimage,eq]
  apply (finite_model_values fg ρ hD hne hg pb W hw z).subset
  rintro _ ⟨ho,x,hx,rfl⟩
  obtain ⟨s,hs,he,havoid⟩ := lift x hx
  let t := pullback.lift (a ≫ s) (𝟙 (Sp R)) (show (a ≫ s) ≫ m = 𝟙 _ ≫ b by
    rw [Category.assoc,hs,ha,Category.id_comp])
  have ht : t ≫ q = a ≫ s := pullback.lift_fst ..
  have ht' : t ≫ p = 𝟙 _ := pullback.lift_snd ..
  have hsub : range t ⊆ range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨w,rfl⟩
    change q (t w) ∉ B
    rw [← Scheme.Hom.comp_apply,ht,Scheme.Hom.comp_apply]
    exact havoid _
  let u := IsOpenImmersion.lift W.ι t hsub
  have htu : u ≫ W.ι = t := IsOpenImmersion.lift_fac ..
  have e : θ ≫ t = x ≫ j := by
    apply pullback.hom_ext
    · change (θ ≫ t) ≫ q = (x ≫ j) ≫ q
      rw [Category.assoc,ht,← Category.assoc,hai,he,Category.assoc,hj]
    · change (θ ≫ t) ≫ p = (x ≫ j) ≫ p
      rw [Category.assoc,ht',Category.comp_id,Category.assoc,hj',← Category.assoc,
        hp.rational x hx,Category.id_comp]
  refine ⟨ho,⟨u,by rw [← Category.assoc,htu,ht']⟩,?_⟩
  change W.ι (u (θ z)) = j (x z)
  rw [← Scheme.Hom.comp_apply,htu,← Scheme.Hom.comp_apply,e,Scheme.Hom.comp_apply]

end DML
