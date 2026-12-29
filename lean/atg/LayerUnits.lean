module

public import LogSurface

/-! A single finite-type subring of the ground field realizes every
evaluation of an affine observable on a layer. In particular every
unit on the target evaluates to a unit of that same subring. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {K A B : Type} [Field K] [CommRing A] [Algebra.FiniteType ℤ A]
  [Algebra A K] [IsFractionRing A K] [CommRing B] [Algebra.FiniteType ℤ B]

theorem common_ring {C M : Scheme.{0}} {π : C ⟶ Sp K} {m : M ⟶ Sp A}
    [LocallyOfFiniteType m] [QuasiCompact m] {r : C ⟶ M}
    (sq : IsPullback r π m (Sp.map (algebraMap A K))) (v : C ⟶ Sp B) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R K) (_ : IsFractionRing R K),
      ∀ (s : sectionsOf m) (x : Sp K ⟶ C),
        Sp.map (algebraMap A K) ≫ s.val = x ≫ r →
        ∃ φ : B →+* R, Sp.pre (x ≫ v) = (algebraMap R K).comp φ := by
  let η := Sp.map (algebraMap A K)
  have := Function.Injective.isDomain _ (IsFractionRing.injective A K)
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  have : IsPreimmersion η := .of_isLocalization A⁰
  have : IsDominant η := dominant_Sp _ (IsFractionRing.injective A K)
  have hi := IsGenericInclusion.of_isDominant η
  let y := Sp.map (algebraMap ℤ B)
  have : LocallyOfFiniteType y := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFinitePresentation y :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨U,_,hu,j,g,hj,hg,_⟩ := Lang.spreadHom hi sq y (m ≫ Sp.map (algebraMap ℤ A)) v
    (specZIsTerminal.hom_ext _ _) (U₀ := ⊤) trivial
  let z := IsLocalRing.closedPoint K
  obtain ⟨R,hR,ft,alg,frac,b,_,hb,hr⟩ := principal_arithmetic_open U z
    (show η z ∈ U from (hi.apply_eq z).symm ▸ hu)
  let θ := Sp.map (algebraMap R K)
  refine ⟨R,hR,ft,alg,frac,fun s x hx => ?_⟩
  have hsub : range (b ≫ s.val) ⊆ range (m ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w,rfl⟩
    change m ((b ≫ s.val) w) ∈ U
    rw [← Scheme.Hom.comp_apply,Category.assoc,s.property,Category.comp_id]
    exact hr (mem_range_self w)
  let l := IsOpenImmersion.lift (m ⁻¹ᵁ U).ι _ hsub
  have hl : l ≫ (m ⁻¹ᵁ U).ι = b ≫ s.val := IsOpenImmersion.lift_fac ..
  have he : θ ≫ l = x ≫ j := by
    rw [← cancel_mono (m ⁻¹ᵁ U).ι,Category.assoc,hl,Category.assoc,hj,
      ← Category.assoc,show θ ≫ b = _ from hb,hx]
  refine ⟨Sp.pre (l ≫ g),?_⟩
  have e : Sp.map ((algebraMap R K).comp (Sp.pre (l ≫ g))) = x ≫ v := by
    rw [Sp.map_comp,Sp.map_pre,← Category.assoc,he,Category.assoc,hg]
  rw [← e,Sp.pre_map]

theorem ArithmeticCandidate.layer_units (t : ArithmeticCandidate)
    {U : t.r.c.X.Opens} (v : U.toScheme ⟶ Sp B)
    (i : ℕ) (sub : (t.r.c.chain.layer i).carrier ⊆ U) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R t.K) (_ : IsFractionRing R t.K),
      ∀ n : ℕ, t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier →
        ∃ (w : Sp t.K ⟶ U.toScheme) (φ : B →+* R),
          w ≫ U.ι = t.r.u.val ≫ morphismIterate t.r.c.f n ∧
          Sp.pre (w ≫ v) = (algebraMap R t.K).comp φ ∧
          ∀ a : Bˣ, ∃ u : Rˣ, Sp.pre (w ≫ v) a = algebraMap R t.K u := by
  let c := t.r.c
  obtain ⟨C,k,hk,hr,_,_,_,_,hlift⟩ := c.visit_curve t.r.u t.r.z t.r.point i
  let d := IsOpenImmersion.lift U.ι k (by rw [U.range_ι,hr]; exact sub)
  have hd : d ≫ U.ι = k := IsOpenImmersion.lift_fac ..
  obtain ⟨M⟩ := t.has_model
  obtain ⟨A,_,_,_,_,b,_,hb,_,_⟩ := shrink_arithmetic_open M.e M.generic t.r.z ⊤ trivial
  obtain ⟨j,a,sq,ha,_⟩ := M.restrict b hb
  let m := pullback.snd M.w b
  have : IsSFT m := inferInstanceAs (IsSFT (pullback.snd M.w b))
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType m
  obtain ⟨R,inst,ft,alg,frac,lift⟩ := common_ring (curve_model sq k) (d ≫ v)
  refine ⟨R,inst,ft,alg,frac,fun n hn => ?_⟩
  obtain ⟨x,hx⟩ := hlift n hn
  have he : x.val ≫ k = t.r.u.val ≫ morphismIterate c.f n := by
    refine equal_on_sections c.π _ _ ?_ ?_ t.r.z ?_
    · rw [Category.assoc]; exact x.property
    · rw [Category.assoc,iterate_over c.f _ c.over]; exact t.r.u.property
    · rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,iterate_apply,t.r.point,hx]
  obtain ⟨s,_,hs⟩ := visiting_section k (a n) x.val (r := j)
    (by rw [ha,← Category.assoc x.val,he,Category.assoc])
  obtain ⟨φ,hφ⟩ := lift s x.val hs
  refine ⟨x.val ≫ d,φ,by rw [Category.assoc,hd,he],by rw [Category.assoc,hφ],fun u => ?_⟩
  rw [Category.assoc,hφ]
  exact ⟨Units.map φ.toMonoidHom u,rfl⟩

end DML
