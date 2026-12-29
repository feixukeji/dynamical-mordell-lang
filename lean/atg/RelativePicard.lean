import VerticalCut
import NegativeFibreDegree
import BranchStalkFacts
import CartierCurve
import SurfaceIntersectionPairing

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Order IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem smooth_curve_point_cartier {K : Type} [Field K] {B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] (ρ : B ⟶ Sp K) (h : SmoothN ρ 1)
    (y : B) (hy : IsClosed {y}) : (incl y).ker.IsCartier := by
  classical
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  refine ⟨(incl y).ker.fg,fun z => ?_⟩
  by_cases hz : z ∈ range (incl y)
  · obtain ⟨w,rfl⟩ := hz
    have : Subsingleton (locus y) := ⟨fun a b => (incl y).isEmbedding.injective (by
      have ha : incl y a ∈ ({y} : Set B) := hy.closure_eq ▸ (locus_range y).le (mem_range_self a)
      have hb : incl y b ∈ ({y} : Set B) := hy.closure_eq ▸ (locus_range y).le (mem_range_self b)
      exact (mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)⟩
    have hw : Order.coheight w = 0 := Order.coheight_eq_zero.mpr (fun _ _ => le_of_eq (Subsingleton.elim _ _))
    have hz0 : Order.height (incl y w) = 0 := by
      rw [show incl y w = y from mem_singleton_iff.mp
        (hy.closure_eq ▸ (locus_range y).le (mem_range_self w))]
      exact height_zero_of_closed hy
    have := ρ.isRegularLocalRing (incl y w)
    have e := ρ.rdim_eq (incl y w)
    rw [h.rdim, hz0, zero_add] at e
    rw [(incl y).stalk_ker]
    apply principal_kernel ((incl y).mapOs w) (SurjectiveOnStalks.stalkMap_surjective (incl y) w) 0 (by decide)
    · change ringKrullDim ↑(B.presheaf.stalk (incl y w)) = _
      rw [ringKrullDim_stalk_eq_coheight, ← e]
      rfl
    · change ringKrullDim ↑((locus y).presheaf.stalk w) = _
      rw [ringKrullDim_stalk_eq_coheight, hw]
      rfl
  · have he := not_ne_iff.mp (mt ((mem_support_iff_stalk_ne_top (incl y).ker).mpr)
      (mt ((incl y).mem_support_ker z).mp hz))
    rw [he]
    exact PrincipalCartier.top

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem closed_point_cut {K : Type} [Field K] {B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] (ρ : B ⟶ Sp K) (h : SmoothN ρ 1)
    (dim : topologicalKrullDim B = 1) (y : B) (hy : IsClosed {y}) :
    Cut (incl y) (cartierLine (incl y).ker) (cartierSection (incl y).ker) := by
  classical
  have hc := cuts_cartier (smooth_curve_point_cartier ρ h y hy)
  have hg : genericPoint B ≠ y := by
    intro he
    have hh := Scheme.dim_eq_height (x := genericPoint B) (fun w => genericPoint_specializes w)
    rw [dim, he, height_zero_of_closed hy] at hh
    exact one_ne_zero (WithBot.coe_eq_coe.mp hh)
  have hu : IsUnit (cartierSection (incl y).ker (genericPoint B)) := hc.isUnit_iff.mpr (by
    rw [(incl y).mem_support_ker, locus_range, hy.closure_eq]
    exact hg)
  have hs : cartierSection (incl y).ker ≠ 0 := fun he =>
    hu.ne_zero (congrFun he _)
  exact ⟨hc, fun z => IsRegular.of_ne_zero ((reg_ne_zero_iff hc.reg z).mp hs)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem vertical_prime_iso {K : Type} [Field K] {X B Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : B ⟶ Sp K) (hb : SmoothN ρ 1)
    (db : topologicalKrullDim B = 1) (hx : SmoothN π 2)
    (_dx : topologicalKrullDim X = 2) (p : X ⟶ B) [IsDominant p]
    (y : B) (hy : IsClosed {y}) (j : Y ⟶ X) (q : Y ⟶ locus y)
    (sq : IsPullback j q p (incl y)) (dy : topologicalKrullDim Y = 1)
    {x : X} (hxx : Order.height x = 1) (hxr : x ∈ range j) :
    (p.lineMap (cartierLine (incl y).ker)).Isomorphic (primeLine x) := by
  classical
  have hc := vertical_cut_of_pullback π p (incl y) j q sq
    (closed_point_cut ρ hb db y hy) dy hxx hxr
  have ht := cuts_cartier (prime_cartier hx x hxx)
  exact hc.toCuts.isomorphic ht (prime_cartier hx x hxx)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem closed_point_degree {K : Type} [Field K] [IsAlgClosed K] {B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] (ρ : B ⟶ Sp K) [IsProjective ρ]
    (h : SmoothN ρ 1) (dim : topologicalKrullDim B = 1)
    (y : B) (hy : IsClosed {y}) : degree (cartierLine (incl y).ker) = 1 := by
  classical
  let s := cartierSection (incl y).ker
  have hc := closed_point_cut ρ h dim y hy
  have hs : s ≠ 0 := fun he => (hc.regular (genericPoint B)).ne_zero (congrFun he _)
  have hz (z : B) (hz : z ≠ y) : vanishing s z = 0 := by
    apply (vanishing_eq_zero z).mpr
    apply hc.toCuts.isUnit_iff.mpr
    rw [(incl y).mem_support_ker, locus_range, hy.closure_eq]
    exact hz
  have he : vanishing s y = 1 := by
    change Module.length _ (_ ⧸ Ideal.span {s y}) = 1
    rw [← hc.toCuts.stalk y, stalk_at_prime, Module.length_eq_one_iff,
      isSimpleModule_iff_isCoatom]
    exact (maximalIdeal.isMaximal _).out
  have hz' : zeros s = 1 := by
    change (∑ᶠ z, (vanishing s z).toNat) = 1
    rw [finsum_eq_single _ y (fun z hz' => by rw [hz z hz']; rfl), he]
    rfl
  rw [degree_eq_zeros ρ dim hc.toCuts.reg hs, hz']
  rfl

theorem vertical_weight_zero {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ]
    (p : X ⟶ B) {x : X} (hx : Order.height x = 1) (y : B)
    (h : ∀ z : locus x, p (incl x z) = y) (L : B.Line) :
    weight (p.lineMap L) x = 0 := by
  exact weight_contracted π hx ρ p L (fun z w => (h z).trans (h w).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem section_weight_pull {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ]
    (db : topologicalKrullDim B = 1) (p : X ⟶ B) (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {z : X} (hz : Order.height z = 1) (hr : range (⇑s) = closure {z})
    (L : B.Line) : weight (p.lineMap L) z = degree L := by
  classical
  obtain ⟨u,hu,he⟩ := presentation_iso (hr.trans (locus_range z).symm)
  have := hu
  let v := incl z ≫ p
  have hv : u ≫ v = 𝟙 B := by dsimp [v]; rw [← Category.assoc, he, hs]
  have : IsIso (u ≫ v) := hv.symm ▸ inferInstance
  have : IsIso v := IsIso.of_isIso_comp_left u v
  have hvp : v ≫ ρ = incl z ≫ π := by dsimp [v]; rw [Category.assoc, hp]
  have hdeg : coverDegree v = 1 := by
    rw [← rank_eq_degree v (genericPoint B), v.finrank_eq_one_of_isIso]
    rfl
  have := IsProjective.of_isClosedImmersion (incl z)
  have := IsProjective.comp (incl z) π
  have hh := flat_projection ρ db (incl z ≫ π) (locus_dim z hz) v hvp L
  rw [hdeg, Nat.cast_one, one_mul] at hh
  simpa only [weight, v, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] using hh

set_option backward.isDefEq.respectTransparency false in
theorem fibre_section_intersection {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dx : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hb : SmoothN ρ 1) (db : topologicalKrullDim B = 1)
    (p : X ⟶ B) (hp : p ≫ ρ = π) (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {z : X} (hz : Order.height z = 1) (hr : range (⇑s) = closure {z})
    (y : B) (hy : IsClosed {y}) :
    intersection π dx (primeLine z) (p.lineMap (cartierLine (incl y).ker)) = 1 := by
  rw [intersection_prime π dx hz, section_weight_pull π ρ db p hp s hs hz hr,
    closed_point_degree ρ hb db y hy]

theorem fibre_fibre_intersection {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dx : topologicalKrullDim X = 2) (ρ : B ⟶ Sp K) [IsProjective ρ]
    (p : X ⟶ B) {x : X} (hx : Order.height x = 1) (y : B)
    (h : ∀ z : locus x, p (incl x z) = y) (L : B.Line) :
    intersection π dx (primeLine x) (p.lineMap L) = 0 := by
  rw [intersection_prime π dx hx, vertical_weight_zero π ρ p hx y h]

set_option backward.isDefEq.respectTransparency false in
theorem vertical_product_iso {X B : Scheme.{0}} {ι : Type} (p : X ⟶ B)
    (F : Finset ι) (L : ι → X.Line) (M : ι → B.Line) (a : ι → ℤ)
    (h : ∀ i ∈ F, (p.lineMap (M i)).Isomorphic (L i)) :
    (p.lineMap (∏ i ∈ F, (M i)^(a i))).Isomorphic (∏ i ∈ F, (L i)^(a i)) := by
  classical
  rw [map_prod]
  simp only [map_zpow]
  induction F using Finset.induction_on with
  | empty => simpa using (LineBundle.Isomorphic.refl (1 : X.Line))
  | @insert i F hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ((h i (Finset.mem_insert_self ..)).zpow _).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

set_option backward.isDefEq.respectTransparency false in
theorem presentation_vertical_split {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (_dx : topologicalKrullDim X = 2) (p : X ⟶ B) (L : X.Line)
    (P : PrimePresentation L) (V : X → Prop) [DecidablePred V]
    (M : X → B.Line)
    (h : ∀ x ∈ P.F, V x → (p.lineMap (M x)).Isomorphic (primeLine x)) :
    ((p.lineMap (∏ x ∈ P.F.filter V, (M x)^(P.a x))) *
      (∏ x ∈ P.F.filter (fun x => ¬ V x), (primeLine x)^(P.a x))).Isomorphic L := by
  classical
  have hv := vertical_product_iso p (P.F.filter V) primeLine M P.a
    (fun x hx => h x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  have hh := hv.mul (LineBundle.Isomorphic.refl
    (∏ x ∈ P.F.filter (fun x => ¬ V x), (primeLine x)^(P.a x)))
  rw [Finset.prod_filter_mul_prod_filter_not] at hh
  exact hh.trans P.iso

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem vertical_prime_over_point {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) (ρ : B ⟶ Sp K) (hb : SmoothN ρ 1)
    (db : topologicalKrullDim B = 1) (hx : SmoothN π 2) (dx : topologicalKrullDim X = 2)
    (p : X ⟶ B) [IsDominant p] (y : B) (hy : IsClosed {y})
    [AlgebraicGeometry.IsIntegral (Limits.pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (Limits.pullback p (incl y) : Scheme) = 1)
    {x : X} (hxx : Order.height x = 1) (hxy : p x = y) :
    (p.lineMap (cartierLine (incl y).ker)).Isomorphic (primeLine x) := by
  have hxr : x ∈ range (⇑(Limits.pullback.fst p (incl y))) := by
    rw [Scheme.Pullback.range_fst, locus_range, hy.closure_eq]
    exact hxy
  exact vertical_prime_iso π ρ hb db hx dx p y hy
    (Limits.pullback.fst p (incl y)) (Limits.pullback.snd p (incl y))
    (.of_hasPullback ..) dy hxx hxr

theorem intersection_iso_left {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dx : topologicalKrullDim X = 2) {L M : X.Line} (h : L.Isomorphic M) (N : X.Line) :
    intersection π dx L N = intersection π dx M N := by
  rw [intersection_comm π dx L N, intersection_comm π dx M N]
  exact intersection_numeric π dx L M N (fun x hx => weight_congr_prime π hx h)

theorem vertical_constant {X B : Scheme.{0}} (p : X ⟶ B) {x : X}
    {y : B} (hy : IsClosed {y}) (hxy : p x = y) :
    ∀ z : locus x, p (incl x z) = y := by
  intro z
  have hz : incl x z ∈ closure {x} := (locus_range x).le (mem_range_self z)
  have hh := (specializes_iff_mem_closure.mpr hz).map p.continuous
  rw [hxy] at hh
  exact mem_singleton_iff.mp (hy.closure_eq ▸ specializes_iff_mem_closure.mp hh)

set_option backward.isDefEq.respectTransparency false in
theorem pulled_fibres_intersection {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dx : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hb : SmoothN ρ 1) (db : topologicalKrullDim B = 1)
    (hx : SmoothN π 2) (p : X ⟶ B) [IsDominant p]
    (y y' : B) (hy : IsClosed {y})
    [AlgebraicGeometry.IsIntegral (Limits.pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (Limits.pullback p (incl y) : Scheme) = 1)
    {x : X} (hxx : Order.height x = 1) (hxy : p x = y) :
    intersection π dx (p.lineMap (cartierLine (incl y).ker))
      (p.lineMap (cartierLine (incl y').ker)) = 0 := by
  rw [intersection_iso_left π dx (vertical_prime_over_point π ρ hb db hx dx p y hy dy hxx hxy)]
  exact fibre_fibre_intersection π dx ρ p hxx y (vertical_constant p hy hxy) _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem relative_picard_split {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dx : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hb : SmoothN ρ 1) (db : topologicalKrullDim B = 1)
    (hx : SmoothN π 2) (p : X ⟶ B) [IsDominant p]
    (hf : ∀ y : B, IsClosed {y} →
      AlgebraicGeometry.IsIntegral (Limits.pullback p (incl y) : Scheme))
    (hd : ∀ y : B, IsClosed {y} →
      topologicalKrullDim (Limits.pullback p (incl y) : Scheme) = 1)
    (L : X.Line) (P : PrimePresentation L)
    (V : X → Prop) [DecidablePred V] (hv : ∀ x, V x → IsClosed {p x}) :
    ∃ M : B.Line, ((p.lineMap M) *
      (∏ x ∈ P.F.filter (fun x => ¬ V x), (primeLine x)^(P.a x))).Isomorphic L := by
  classical
  let M : X → B.Line := fun x => cartierLine (incl (p x)).ker
  refine ⟨∏ x ∈ P.F.filter V, (M x)^(P.a x), ?_⟩
  apply presentation_vertical_split π dx p L P V M
  intro x hxp hV
  have hc := hv x hV
  have := hf (p x) hc
  exact vertical_prime_over_point π ρ hb db hx dx p (p x) hc
    (hd (p x) hc) (P.prime x hxp) rfl

end DML.Ramification
