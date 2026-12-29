import NegativeSectionDegree
import FibrationFibreDegree
import FibrationDegreeProduct
import VerticalCut

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
private theorem section_cut {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (s : B ⟶ X) [IsClosedImmersion s] {x : X} (hx : Order.height x = 1)
    (hr : range (⇑s) = closure {x}) :
    ∃ t : X.Raw, Cut s (primeLine x) t := by
  have := IsProjective.of_isClosedImmersion s
  obtain ⟨u,hu,he⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have sq : IsPullback u s (incl x) (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hk : s.ker = (incl x).ker := by
    simpa using ker_of_closed_pullback sq.flip
  let t := primeEquation x
  have h := cuts_cartier (prime_cartier (rank_two π dim) x hx)
  refine ⟨t, ⟨⟨h.reg, ?_⟩, ?_⟩⟩
  · intro z
    rw [hk]
    exact h.stalk z
  · exact fun z => IsRegular.of_ne_zero (prime_equation_ne (rank_two π dim) hx z)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem section_fibre_degree {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B) (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (i : Sp K ⟶ B) [IsClosedImmersion i]
    [AlgebraicGeometry.IsIntegral (pullback p i : Scheme)]
    [IsProjective (pullback.snd p i)]
    (hdim : topologicalKrullDim (pullback p i : Scheme) = 1) :
    degree ((pullback.fst p i).lineMap (primeLine x)) = 1 := by
  classical
  obtain ⟨t,ht⟩ := section_cut π dim s hx hr
  let j := pullback.fst p i
  let q := pullback.snd p i
  let k : Sp K ⟶ (pullback p i : Scheme) :=
    pullback.lift (i ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hk : k ≫ j = i ≫ s := pullback.lift_fst ..
  have hk' : k ≫ q = 𝟙 _ := pullback.lift_snd ..
  have sq : IsPullback k i j s := by
    refine .mk' hk ?_ ?_
    · intro Z a b _ h
      exact (cancel_mono i).mp h
    · intro Z a b hab
      have hai : (a ≫ q) ≫ i = b := by
        calc
          _ = (a ≫ j) ≫ p := by rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          _ = _ := by rw [hab, Category.assoc, hs, Category.comp_id]
      have hak : (a ≫ q) ≫ k = a := by
        apply pullback.hom_ext
        · change ((a ≫ q) ≫ k) ≫ j = a ≫ j
          rw [Category.assoc, hk, ← Category.assoc, hai, hab]
        · change ((a ≫ q) ≫ k) ≫ q = a ≫ q
          rw [Category.assoc, hk', Category.comp_id]
      exact ⟨a ≫ q, hak, hai⟩
  have : IsClosedImmersion k := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsClosedImmersion s)
  have hcut := ht.toCuts.comap j
  rw [← ker_of_closed_pullback sq] at hcut
  have hrj := hcut.reg
  let r := j.rawMap t
  let v : (pullback p i : Scheme) := k (IsLocalRing.closedPoint K)
  have hr0 : r ≠ 0 := by
    intro he
    have hu : genericPoint (pullback p i : Scheme) ∉ range (⇑k) := by
      rintro ⟨a,ha⟩
      have : a = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rw [this] at ha
      have hc : IsClosed {v} := by
        simpa only [v, image_singleton] using k.isClosedMap _
          (isClosed_singleton : IsClosed {(IsLocalRing.closedPoint K : Sp K)})
      have : Order.height (genericPoint (pullback p i : Scheme)) = 1 :=
        WithBot.coe_eq_coe.mp
          ((Scheme.dim_eq_height (x := genericPoint (pullback p i : Scheme))
            (fun w => genericPoint_specializes w)).symm.trans hdim)
      have heq : v = genericPoint (pullback p i : Scheme) := ha
      rw [heq] at hc
      rw [height_zero_of_closed hc] at this
      exact zero_ne_one this
    have hh := (hcut.isUnit_iff).mpr (show genericPoint (pullback p i : Scheme) ∉
      (Scheme.Hom.ker k).support from by
        rw [k.mem_support_ker]
        exact hu)
    change IsUnit (r _) at hh
    rw [he] at hh
    exact not_isUnit_zero hh
  have hz0 (z : (pullback p i : Scheme)) (hz : z ≠ v) : (vanishing r z).toNat = 0 := by
    have hu : IsUnit (r z) := hcut.isUnit_iff.mpr (by
      rw [k.mem_support_ker]
      rintro ⟨a,ha⟩
      apply hz
      exact ha.symm.trans (congrArg k (Subsingleton.elim a _)))
    rw [(vanishing_eq_zero z).mpr hu]
    rfl
  have hv : vanishing r v = 1 := by
    change Module.length _ (_ ⧸ Ideal.span {r v}) = 1
    rw [← hcut.stalk v, length_at_point k (IsLocalRing.closedPoint K),
      Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
    exact (maximalIdeal.isMaximal _).out
  have hz : zeros r = 1 := by
    change (∑ᶠ z, (vanishing r z).toNat) = 1
    rw [finsum_eq_single _ v hz0, hv]
    rfl
  have hh := degree_eq_zeros (pullback.snd p i) hdim hrj hr0
  exact hh.trans (by rw [hz]; norm_num)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem section_fibre_map_degree {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B) (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g]
    (hfg : f ≫ p = p ≫ g) {n : ℕ}
    (hn : (f.lineMap (primeLine x)).Isomorphic ((primeLine x)^n))
    (i : Sp K ⟶ B) [IsClosedImmersion i] [IsClosedImmersion (i ≫ g)]
    [AlgebraicGeometry.IsIntegral (pullback p g : Scheme)]
    [AlgebraicGeometry.IsIntegral (pullback p i : Scheme)]
    [AlgebraicGeometry.IsIntegral (pullback p (i ≫ g) : Scheme)]
    [IsProjective (pullback.snd p i)] [IsProjective (pullback.snd p (i ≫ g))]
    (hdi : topologicalKrullDim (pullback p i : Scheme) = 1)
    (hdj : topologicalKrullDim (pullback p (i ≫ g) : Scheme) = 1)
    [IsDominant (fibrationFibreMap p f g hfg i)]
    [Flat (fibrationFibreMap p f g hfg i)] :
    coverDegree (fibrationFibreMap p f g hfg i) = n := by
  have := section_fibre_degree π dim p s hs hx hr i hdi
  have := section_fibre_degree π dim p s hs hx hr (i ≫ g) hdj
  let u := fibrationFibreMap p f g hfg i
  have : IsFinite (fibrationLift p f g hfg) := fibrationLift_finite ..
  have : IsFinite (overFibreMap p (pullback.snd p g) (fibrationLift p f g hfg)
      (fibrationLift_snd ..) i) :=
    MorphismProperty.of_isPullback (overFibreMap_square p (pullback.snd p g)
      (fibrationLift p f g hfg) (fibrationLift_snd ..) i) inferInstance
  have : IsFinite u := by dsimp [u, fibrationFibreMap]; infer_instance
  have he : u ≫ pullback.fst p (i ≫ g) = pullback.fst p i ≫ f := fibrationFibreMap_fst ..
  have he' : u ≫ pullback.snd p (i ≫ g) = pullback.snd p i := fibrationFibreMap_snd ..
  have hpol : (u.lineMap ((pullback.fst p (i ≫ g)).lineMap (primeLine x))).Isomorphic
      (((pullback.fst p i).lineMap (primeLine x))^n) := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, he, Scheme.Hom.comp_lineMap]
    simpa only [MonoidHom.comp_apply, map_pow] using hn.pull (pullback.fst p i)
  have hh := flat_projection (pullback.snd p (i ≫ g)) hdj
    (pullback.snd p i) hdi u he'
    ((pullback.fst p (i ≫ g)).lineMap (primeLine x))
  rw [degree_congr (pullback.snd p i) hdi hpol,
    Numeric.power_degree (pullback.snd p i) hdi] at hh
  rw [section_fibre_degree π dim p s hs hx hr i hdi,
    section_fibre_degree π dim p s hs hx hr (i ≫ g) hdj] at hh
  change coverDegree u = n
  exact_mod_cast (show (coverDegree u : ℤ) = n by simpa using hh.symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem fibre_degree_eq_lift_degree {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g]
    (hf : f ≫ p = p ≫ g) {S : Scheme.{0}} (i : S ⟶ B)
    [AlgebraicGeometry.IsIntegral (pullback p g : Scheme)]
    [AlgebraicGeometry.IsIntegral (pullback p i : Scheme)]
    [AlgebraicGeometry.IsIntegral (pullback p (i ≫ g) : Scheme)]
    [Flat (fibrationLift p f g hf)] [IsDominant (fibrationLift p f g hf)]
    [LocallyOfFinitePresentation (fibrationLift p f g hf)]
    [IsDominant (fibrationFibreMap p f g hf i)]
    [Flat (fibrationFibreMap p f g hf i)]
    [LocallyOfFinitePresentation (fibrationFibreMap p f g hf i)] :
    coverDegree (fibrationFibreMap p f g hf i) = coverDegree (fibrationLift p f g hf) := by
  classical
  let w := fibrationLift p f g hf
  let v := overFibreMap p (pullback.snd p g) w (fibrationLift_snd ..) i
  let e := (pullbackLeftPullbackSndIso p g i).hom
  have : IsFinite w := fibrationLift_finite ..
  have sq : IsPullback (pullback.fst p i) v w (pullback.fst (pullback.snd p g) i) :=
    overFibreMap_square ..
  have : IsFinite v := MorphismProperty.of_isPullback sq inferInstance
  have : Flat v := MorphismProperty.of_isPullback sq inferInstance
  have : IsIso e := inferInstanceAs (IsIso (pullbackLeftPullbackSndIso p g i).hom)
  have hv (y : (pullback (pullback.snd p g) i : Scheme)) :
      v.finrank y = coverDegree w := by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ sq, rank_eq_degree]
  let u := fibrationFibreMap p f g hf i
  have : IsFinite u := by
    have he : v ≫ e = u := rfl
    rw [← he]
    infer_instance
  let z := genericPoint (pullback p i : Scheme)
  have hh := Scheme.Hom.finrank_comp v e (u z) (fun y _ => hv y)
  have he : v ≫ e = u := rfl
  rw [he, rank_eq_degree, Scheme.Hom.finrank_eq_one_of_isIso, Pi.one_apply, one_mul] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem section_degree_product {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) (f : X ⟶ X) [IsFinite f] [Flat f] [IsDominant f]
    [LocallyOfFinitePresentation f]
    (g : B ⟶ B) [IsFinite g] [Flat g] [IsDominant g] [LocallyOfFinitePresentation g]
    (hf : f ≫ p = p ≫ g)
    [AlgebraicGeometry.IsIntegral (pullback p g : Scheme)]
    [Flat (fibrationLift p f g hf)] [IsDominant (fibrationLift p f g hf)]
    [LocallyOfFinitePresentation (fibrationLift p f g hf)]
    {S : Scheme.{0}} (i : S ⟶ B)
    [AlgebraicGeometry.IsIntegral (pullback p i : Scheme)]
    [AlgebraicGeometry.IsIntegral (pullback p (i ≫ g) : Scheme)]
    [IsDominant (fibrationFibreMap p f g hf i)] [Flat (fibrationFibreMap p f g hf i)]
    [LocallyOfFinitePresentation (fibrationFibreMap p f g hf i)]
    {n : ℕ} (hg : coverDegree g = n) (hu : coverDegree (fibrationFibreMap p f g hf i) = n) :
    coverDegree (fibrationLift p f g hf) = n ∧ coverDegree f = n^2 := by
  have hh := (fibre_degree_eq_lift_degree p f g hf i).symm.trans hu
  refine ⟨hh, ?_⟩
  rw [fibration_degree_mul p f g hf, hh, hg, pow_two]

end DML.Picard
