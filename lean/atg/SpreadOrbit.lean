module

public import Spread
public import Remaining
public import OAI.NumberTheory.Vojta.Geometry.Lang.SpreadingMorphisms
public import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-! One arithmetic open on which the initial point and the full orbit
spread. The open is chosen before iterating. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {K : Type} [Field K] {X M S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
  [IsLocallyNoetherian S] {η : Sp K ⟶ S} {j : X ⟶ M} {π : X ⟶ Sp K}
  {m : M ⟶ S} [IsSFT m]

/-- The endomorphism and starting point are defined over a single
nonempty open of the arithmetic base, preserving the generic diagram. -/
theorem spread_pair (hη : IsGenericInclusion η) (sq : IsPullback j π m η)
    (f : X ⟶ X) (hf : f ≫ π = π) (x : Sp K ⟶ X) (hx : x ≫ π = 𝟙 _) :
    ∃ (V : S.Opens) (_ : genericPoint S ∈ V)
      (e : Sp K ⟶ V.toScheme) (r : X ⟶ (m ⁻¹ᵁ V).toScheme)
      (F : (m ⁻¹ᵁ V).toScheme ⟶ (m ⁻¹ᵁ V).toScheme)
      (s : V.toScheme ⟶ (m ⁻¹ᵁ V).toScheme),
      e ≫ V.ι = η ∧ r ≫ (m ⁻¹ᵁ V).ι = j ∧ r ≫ F = f ≫ r ∧
      F ≫ (m ∣_ V) = m ∣_ V ∧ e ≫ s = x ≫ r ∧ s ≫ (m ∣_ V) = 𝟙 _ ∧
      IsPullback r π (m ∣_ V) e := by
  have : LocallyOfFinitePresentation m :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨U,_,hU,r₀,b,hr₀,hrb,hb⟩ := Lang.spreadHom hη sq m m (f ≫ j)
    (by rw [Category.assoc,sq.w,← Category.assoc,hf]) (U₀ := ⊤) trivial
  have idpb : IsPullback η (𝟙 _) (𝟙 _) η := .of_id_snd
  obtain ⟨V,hle,hV,e₀,t,he₀,het,ht⟩ := Lang.spreadHom hη idpb m (𝟙 _) (x ≫ j)
    (by rw [Category.assoc,sq.w,← Category.assoc,hx,Category.id_comp,Category.comp_id]) hU
  have hv : range η ⊆ range V.ι := by
    rw [hη.range_eq,V.range_ι]
    exact singleton_subset_iff.mpr hV
  let e := IsOpenImmersion.lift V.ι η hv
  have he : e ≫ V.ι = η := IsOpenImmersion.lift_fac ..
  have htv : t ≫ m = (𝟙 S ⁻¹ᵁ V).ι := ht.trans (Category.comp_id _)
  have inc : range V.ι ⊆ range (𝟙 S ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, Scheme.Hom.id_preimage]
  let l := IsOpenImmersion.lift (𝟙 S ⁻¹ᵁ V).ι V.ι inc
  have hl : l ≫ (𝟙 S ⁻¹ᵁ V).ι = V.ι := IsOpenImmersion.lift_fac ..
  have hel : e ≫ l = e₀ := by
    rw [← cancel_mono (𝟙 S ⁻¹ᵁ V).ι,Category.assoc,hl,he,he₀]
  let L := M.homOfLE (show m ⁻¹ᵁ V ≤ m ⁻¹ᵁ U from fun _ hy => hle hy)
  have hL : L ≫ (m ⁻¹ᵁ U).ι = (m ⁻¹ᵁ V).ι := M.homOfLE_ι _
  have pb := (isPullback_morphismRestrict m V).flip
  have base : j ≫ m = π ≫ e ≫ V.ι := by rw [he,sq.w]
  let r := pb.lift j (π ≫ e) (by rw [Category.assoc]; exact base)
  have hr : r ≫ (m ⁻¹ᵁ V).ι = j := pb.lift_fst ..
  have hr' : r ≫ (m ∣_ V) = π ≫ e := pb.lift_snd ..
  have hrL : r ≫ L = r₀ := by
    rw [← cancel_mono (m ⁻¹ᵁ U).ι,Category.assoc,hL,hr,hr₀]
  have hb' : (L ≫ b) ≫ m = (m ∣_ V) ≫ V.ι := by
    rw [Category.assoc,hb,← Category.assoc,hL,pb.w]
  let F := pb.lift _ _ hb'
  have hF : F ≫ (m ⁻¹ᵁ V).ι = L ≫ b := pb.lift_fst ..
  have ht' : (l ≫ t) ≫ m = (𝟙 _) ≫ V.ι := by
    rw [Category.assoc,htv,hl,Category.id_comp]
  let s := pb.lift _ _ ht'
  have hs : s ≫ (m ⁻¹ᵁ V).ι = l ≫ t := pb.lift_fst ..
  refine ⟨V,hV,e,r,F,s,he,hr,?_,pb.lift_snd ..,?_,pb.lift_snd ..,?_⟩
  · rw [← cancel_mono (m ⁻¹ᵁ V).ι,Category.assoc,hF,← Category.assoc,hrL,hrb,
      Category.assoc,hr]
  · rw [← cancel_mono (m ⁻¹ᵁ V).ι,Category.assoc,hs,← Category.assoc,hel,het,
      Category.assoc,hr]
  · exact IsPullback.of_right (by rwa [hr,he]) hr' pb

/-- Data genuinely lifted from the candidate, indexed by a single base
open. The function at time n is the nth iterate of the same model map. -/
theorem Candidate.orbit_model [CharZero K] (c : Candidate K)
    (hK : (⊤ : IntermediateField ℚ K).FG) (u : sectionsOf c.π) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra.FiniteType ℤ A)
      (_ : Algebra A K) (_ : IsFractionRing A K)
      (V : (Sp A).Opens) (_ : (V : Set (Sp A)).Nonempty)
      (e : Sp K ⟶ V.toScheme) (W : Scheme.{0}) (w : W ⟶ V.toScheme)
      (_ : IsSFT w) (r : c.X ⟶ W) (F : W ⟶ W) (s : V.toScheme ⟶ W),
      e ≫ V.ι = Sp.map (algebraMap A K) ∧ IsPullback r c.π w e ∧
      F ≫ w = w ∧ s ≫ w = 𝟙 _ ∧ r ≫ F = c.f ≫ r ∧
      ∀ n : ℕ, (s ≫ morphismIterate F n) ≫ w = 𝟙 _ ∧
        e ≫ s ≫ morphismIterate F n = u.val ≫ morphismIterate c.f n ≫ r := by
  have := IsQuasiProjective.isSeparated c.π
  have := IsQuasiProjective.locallyOfFiniteType c.π
  have : QuasiCompact c.π := IsQuasiProjective.quasiCompact
  have : IsSFT c.π := ⟨⟩
  obtain ⟨A,inst,ft,alg,frac,M,m,hm,j,sq⟩ := arithmetic_model hK c.π
  have := Function.Injective.isDomain _ (IsFractionRing.injective A K)
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  let η := Sp.map (algebraMap A K)
  have : IsDominant η := dominant_Sp _ (IsFractionRing.injective A K)
  have : IsPreimmersion η := IsPreimmersion.of_isLocalization A⁰
  obtain ⟨V,hV,e,r,F,s,he,_,hr,hF,hs,hs',pb⟩ :=
    spread_pair (IsGenericInclusion.of_isDominant η) sq c.f c.over u.val u.property
  have hmod : IsSFT (m ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict m V).flip hm
  refine ⟨A,inst,ft,alg,frac,V,⟨_,hV⟩,e,_,_,hmod,r,F,s,he,pb,hF,hs',hr,fun n => ⟨?_,?_⟩⟩
  · rw [Category.assoc,iterate_over F _ hF,hs']
  · induction n with
    | zero => simpa only [morphismIterate,Category.comp_id,Category.id_comp] using hs
    | succ n ih =>
      rw [morphismIterate,morphismIterate,← Category.assoc s,← Category.assoc e,ih]
      simp only [Category.assoc,hr]

end DML
