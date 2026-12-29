module

public import ChartCollision
public import SpreadOrbit
public import OAI.NumberTheory.Vojta.Geometry.Lang.Nondensity

/-! A collision of the actual orbit on the surface model. Work with the
schematic closure of the visited curve, including its singularities.
The generic equality forces every visiting section into that closure. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {K A : Type} [Field K] [CommRing A] [Algebra A K] [IsFractionRing A K]
    {X C W : Scheme.{0}} {π : X ⟶ Sp K} {q : W ⟶ Sp A} {r : X ⟶ W}

/-- The closed curve has the expected generic fibre in the schematic image.
This uses flatness of the inclusion of the arithmetic generic point. -/
theorem curve_model [IsSFT q] (sq : IsPullback r π q (Sp.map (algebraMap A K)))
    (k : C ⟶ X) [IsClosedImmersion k] :
    IsPullback (k ≫ r).toImage (k ≫ π) ((k ≫ r).imageι ≫ q)
      (Sp.map (algebraMap A K)) := by
  let η := Sp.map (algebraMap A K)
  have : IsPreimmersion η := .of_isLocalization A⁰
  have : Flat η := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ A⁰))
  have : QuasiCompact η := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have : QuasiCompact r := MorphismProperty.of_isPullback sq.flip (inferInstance : QuasiCompact η)
  have e : (k ≫ r) ≫ q = (k ≫ π) ≫ η := by rw [Category.assoc,sq.w,Category.assoc]
  apply (k ≫ r).isPullback_toImage_of_lift_closed (k ≫ π) q η e
  have h : pullback.lift (k ≫ r) (k ≫ π) e = k ≫ sq.isoPullback.hom := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans ((Category.assoc k _ _).trans
        (congrArg (fun f => k ≫ f) sq.isoPullback_hom_fst)).symm
    · exact (pullback.lift_snd ..).trans ((Category.assoc k _ _).trans
        (congrArg (fun f => k ≫ f) sq.isoPullback_hom_snd)).symm
  rw [h]
  infer_instance

/-- No normality of the arithmetic base is required for the closure step. -/
theorem visiting_section (k : C ⟶ X) (a : sectionsOf q) (s : Sp K ⟶ C)
    (he : Sp.map (algebraMap A K) ≫ a.val = s ≫ k ≫ r) :
    ∃ b : sectionsOf ((k ≫ r).imageι ≫ q), b.val ≫ (k ≫ r).imageι = a.val ∧
      Sp.map (algebraMap A K) ≫ b.val = s ≫ (k ≫ r).toImage := by
  let η := Sp.map (algebraMap A K)
  have := Function.Injective.isDomain _ (IsFractionRing.injective A K)
  have : IsDominant η := dominant_Sp _ (IsFractionRing.injective A K)
  have := IsSchemeTheoreticallyDominant.of_isDominant η
  have hle : (k ≫ r).imageι.ker ≤ a.val.ker := by
    rw [Scheme.Hom.ker_imageι]
    have h := Scheme.Hom.le_ker_comp s (k ≫ r)
    rw [← he,Scheme.Hom.ker_comp (Sp.map (algebraMap A K)) a.val,show (Sp.map (algebraMap A K)).ker = ⊥ from η.ker_eq_bot,
      Scheme.IdealSheafData.map_bot] at h
    exact h
  let b := IsClosedImmersion.lift _ _ hle
  have hb : b ≫ (k ≫ r).imageι = a.val := IsClosedImmersion.lift_fac ..
  refine ⟨⟨b,by rw [← Category.assoc,hb,a.property]⟩,hb,?_⟩
  change η ≫ b = _
  rw [← cancel_mono (k ≫ r).imageι,Category.assoc,hb,Category.assoc,
    Scheme.Hom.toImage_imageι]
  exact he

/-- For each layer fix the times and a prefix before choosing the model.
The sections only have to give the surface orbit generically. -/
theorem ArithmeticCandidate.surface_collisions (t : ArithmeticCandidate) (l : ℕ)
    (P : ℕ → Prop) (hP : ∃ᶠ n in atTop, P n ∧
      (⇑t.r.c.f)^[n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) :
    ∃ (τ : ℕ → ℕ) (N : ℕ), StrictMono τ ∧
      (∀ n, P (τ n) ∧ (⇑t.r.c.f)^[τ n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) ∧
      ∀ {R : Type} [CommRing R] [Algebra.FiniteType ℤ R] [Algebra R t.K] [IsFractionRing R t.K]
        {M : Scheme.{0}} (m : M ⟶ Sp R) [IsSFT m] (j : t.r.c.X ⟶ M)
        (_ : IsPullback j t.r.c.π m (Sp.map (algebraMap R t.K)))
        (a : ℕ → sectionsOf m),
        (∀ n, Sp.map (algebraMap R t.K) ≫ (a n).val =
          t.r.u.val ≫ morphismIterate t.r.c.f n ≫ j) →
        ∀ᶠ n in atTop, ∃ y ∈ closedPoints (Sp R), ∃ b < N,
          τ b < τ n ∧ (a (τ b)).val y = (a (τ n)).val y := by
  let c := t.r.c
  let L := c.chain.layer l
  obtain ⟨C,k,hk,hr,_,hqp,hgeo,hd,hlift⟩ := c.visit_curve t.r.u t.r.z t.r.point l
  obtain ⟨τ,ht,hvis⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => P n ∧ (⇑c.f)^[n] c.x ∈ L.carrier)
    (fun n => frequently_atTop.mp hP (n+1))
  choose s hs using fun n => hlift (τ n) (hvis n).2
  obtain ⟨N,col⟩ := chart_collisions c t.fg (k ≫ c.π) hd k t.r.z τ ht s hs
  refine ⟨τ,N,ht,hvis,?_⟩
  intro R _ _ _ _ M m hM j sq a ha
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType m
  have pb := curve_model sq k
  have hseq (n) : (s n).val ≫ k = t.r.u.val ≫ morphismIterate c.f (τ n) := by
    apply Lang.val_inj c.π
    · rw [Category.assoc]; exact (s n).property
    · rw [Category.assoc,iterate_over c.f _ c.over]; exact t.r.u.property
    · unfold Lang.val
      rw [Subsingleton.elim (IsLocalRing.closedPoint t.K) t.r.z,
        Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,iterate_apply,t.r.point,hs]
  have hcomp (n) : Sp.map (algebraMap R t.K) ≫ (a (τ n)).val =
      (s n).val ≫ k ≫ j := by
    rw [ha,← Category.assoc (s n).val,hseq,Category.assoc]
  choose b hb using fun n => visiting_section k (a (τ n)) (s n).val (hcomp n)
  have : IsSFT ((k ≫ j).imageι ≫ m) := ⟨⟩
  have hcol := col _ _ pb b (fun n => congrArg (fun f : Sp t.K ⟶ (k ≫ j).image => f t.r.z)
    (hb n).2)
  filter_upwards [hcol,eventually_ge_atTop N] with n hn hN
  obtain ⟨y,hy,i,hi⟩ := hn
  refine ⟨y,hy,i.val,i.isLt,ht (i.isLt.trans_le hN),?_⟩
  rw [← (hb i.val).1,← (hb n).1,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hi]

end DML
