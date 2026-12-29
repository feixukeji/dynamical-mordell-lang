module

public import PolarizedDML

/-! Transfer the small critical divisor along an isomorphism of
geometric fibres. Multiplicity is tested using powers of maximal
ideals, and self-intersection by degrees on the prime curve. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsIso j]

theorem prime_iso (y : Y) :
    ∃ u : locus y ⟶ locus (j y), IsIso u ∧ u ≫ incl (j y) = incl y ≫ j := by
  apply presentation_iso
  have h := (genericPoint_spec (locus y)).image (incl y ≫ j).continuous
  rw [image_univ,(incl y ≫ j).isClosedMap.isClosed_range.closure_eq,
    Scheme.Hom.comp_apply,locus_generic] at h
  exact (locus_range _).trans h |>.symm

theorem prime_ker (y : Y) : (incl y).ker = (incl (j y)).ker.comap j := by
  obtain ⟨u,_,he⟩ := prime_iso j y
  have h : IsPullback u (incl y) (incl (j y)) j := .of_horiz_isIso ⟨he⟩
  exact Scheme.IdealSheafData.ker_of_closed_pullback h.flip

theorem multiplicity_iff {K : Type} [Field K] [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} (h : SmoothN π 2) (f : X ⟶ X) {x : X} (hx : Order.height x = 1)
    (k M : ℕ) : MultiplicityBound x f k M ↔
    ∀ z : X, IsClosed {z} →
      ¬ ((incl x).ker.comap (morphismIterate f k)).stalk z ≤
        IsLocalRing.maximalIdeal (X.Os z) ^ (M+1) := by
  unfold MultiplicityBound
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  rw [((cuts_cartier (prime_cartier h x hx)).comap (morphismIterate f k)).stalk,
    Ideal.span_singleton_le_iff_mem]

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Sp K} [IsProjective π] {q : Y ⟶ Sp L}
    (a : SmoothN π 2) (b : SmoothN q 2)
omit [IsAlgClosed L] in
include a b in
theorem self_intersection_iso (y : Y) (hy : Order.height y = 1) :
    weight (primeLine (j y)) (j y) = weight (primeLine y) y := by
  have hx := (j.height_of_isClosedImmersion y).trans hy
  have hc := prime_cartier a (j y) hx
  have hc' : ((incl (j y)).ker.comap j).IsCartier := by
    rw [← prime_ker]
    exact prime_cartier b _ hy
  have iso : (primeLine y).Isomorphic (j.lineMap (primeLine (j y))) := by
    unfold primeLine
    rw [prime_ker j y]
    exact cartierLine_comap j hc hc'
  obtain ⟨u,_,he⟩ := prime_iso j y
  let p := incl (j y) ≫ π
  have := IsProjective.of_isClosedImmersion (incl (j y))
  have : IsProjective p := IsProjective.comp _ _
  have := IsProjective.of_isClosedImmersion u
  have := IsProjective.comp u p
  have e := flat_projection p (locus_dim _ hx) (u ≫ p) (locus_dim _ hy) u rfl
    ((incl (j y)).lineMap (primeLine (j y)))
  have h1 : coverDegree u = 1 := by
    rw [← rank_eq_degree u (genericPoint _),u.finrank_eq_one_of_isIso]; rfl
  rw [h1,Nat.cast_one,one_mul] at e
  unfold weight
  rw [degree_congr (u ≫ p) (locus_dim _ hy) (iso.pull (incl y))]
  change degree _ = degree (((incl y).lineMap.comp j.lineMap) (primeLine (j y)))
  rw [← Scheme.Hom.comp_lineMap,← he,Scheme.Hom.comp_lineMap]
  exact e.symm

omit [IsAlgClosed L] in
include a b in
theorem SmallBranch.conjugate {g : Y ⟶ Y} {f : X ⟶ X} (he : g ≫ j = j ≫ f)
    {d : ℕ} (hs : SmallBranch g d) : SmallBranch f d := by
  obtain ⟨y,hy,hi,hself,M,hm,hsmall⟩ := hs
  have hx := (j.height_of_isClosedImmersion y).trans hy.1
  refine ⟨j y,⟨hx,?_⟩,?_,by rw [self_intersection_iso j a b _ hy.1]; exact hself,
    M,?_,hsmall⟩
  · intro h
    apply hy.2
    apply Scheme.Hom.EtaleAt.of_comp (g := j) _ (j.etaleAt _)
    rw [he]
    exact (j.etaleAt y).comp h
  · have sc : Semiconj j g f := fun z => by
      rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply]
    intro i k e
    apply hi
    exact j.isEmbedding.injective (((sc.iterate_right i y).trans e).trans
      (sc.iterate_right k y).symm)
  · intro k
    apply (multiplicity_iff a _ hx _ _).mpr
    intro x hc hl
    obtain ⟨z,rfl⟩ := j.surjective x
    have h := Ideal.map_mono (f := j.mapOs z) hl
    rw [← Scheme.IdealSheafData.stalk_comap,← Scheme.IdealSheafData.comap_comp,
      ← iterate_compatible j he,Scheme.IdealSheafData.comap_comp,← prime_ker,
      Ideal.map_pow] at h
    have hz : IsClosed {z} := by
      have eq : j ⁻¹' {j z} = {z} := by ext x; exact j.isEmbedding.injective.eq_iff
      rw [← eq]
      exact hc.preimage j.continuous
    exact (multiplicity_iff b _ hy.1 _ _).mp (hm k) z hz
      (h.trans (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le _) _))

end DML.Ramification
