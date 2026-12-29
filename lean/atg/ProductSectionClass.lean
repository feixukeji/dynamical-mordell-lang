import ThreeSectionsTrivialization

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

def productSection {K : Type} [Field K] {D : Scheme.{0}}
    (δ : D ⟶ Sp K) : D ⟶ (pullback δ (lineBase K) : Scheme) :=
  pullback.lift (𝟙 _) (δ ≫ ProjectiveLine.center (Sp K) 1)
    (by rw [Category.id_comp, Category.assoc]
        change δ = δ ≫ ProjectiveLine.center (Sp K) 1 ≫ ProjectiveLine.π _
        rw [ProjectiveLine.center_π, Category.comp_id])

@[simp] theorem productSection_fst {K : Type} [Field K] {D : Scheme.{0}}
    (δ : D ⟶ Sp K) : productSection δ ≫ pullback.fst δ (lineBase K) = 𝟙 D :=
  pullback.lift_fst ..

@[simp] theorem productSection_snd {K : Type} [Field K] {D : Scheme.{0}}
    (δ : D ⟶ Sp K) : productSection δ ≫ pullback.snd δ (lineBase K) =
      δ ≫ ProjectiveLine.center (Sp K) 1 :=
  pullback.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem product_section_class {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (δ : D ⟶ Sp K) [IsProjective δ] (hδ : SmoothN δ 1)
    (π : (pullback δ (lineBase K) : Scheme) ⟶ Sp K)
    [IsProjective π] [Smooth π] [AlgebraicGeometry.IsIntegral (pullback δ (lineBase K) : Scheme)]
    (dim : topologicalKrullDim (pullback δ (lineBase K) : Scheme) = 2) :
    let s := productSection δ
    let x := s (genericPoint D)
    ( (pullback.snd δ (lineBase K)).lineMap (lineBundle K)).Isomorphic (primeLine x) := by
  classical
  let s := productSection δ
  let t := pullback.snd δ (lineBase K)
  let p := pullback.fst δ (lineBase K)
  have hs : s ≫ p = 𝟙 _ := productSection_fst δ
  have ht : s ≫ t = δ ≫ ProjectiveLine.center (Sp K) 1 := productSection_snd δ
  have : IsProjective p := IsProjective.of_isPullback
    (IsPullback.of_hasPullback δ (lineBase K)).flip (inferInstanceAs (IsProjective (lineBase K)))
  have : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s p
  obtain ⟨hx,hr⟩ := section_prime_data δ hδ s
  let k := ProjectiveLine.center (Sp K) 1
  let y := k (IsLocalRing.closedPoint K)
  have hy : IsClosed {y} := squareP1_center_closed K 1
  have hk : k ≫ lineBase K = 𝟙 _ := ProjectiveLine.center_π _ _
  have : IsClosedImmersion k := isClosedImmersion_of_comp_eq_id _ _ hk
  have hkr : range (⇑k) = range (⇑(incl y)) := by
    rw [locus_range, hy.closure_eq]
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact congrArg k (Subsingleton.elim w (IsLocalRing.closedPoint K))
    · intro hz
      exact ⟨IsLocalRing.closedPoint K,(mem_singleton_iff.mp hz).symm⟩
  obtain ⟨v,hv,hv'⟩ := presentation_iso hkr
  have := hv
  have sqk : IsPullback v k (incl y) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using hv'⟩
  have hkk : k.ker = (incl y).ker := by simpa using ker_of_closed_pullback sqk.flip
  have hcut : Cuts k.ker (lineBundle K) (PSpace.relX (Sp K) 0) := by
    rw [hkk]
    exact (standard_p1_cut K).toCuts
  have sq : IsPullback s δ t k := by
    refine .mk' ht ?_ ?_
    · intro W a b ha _
      simpa only [Category.assoc, hs, Category.comp_id] using congrArg (fun f => f ≫ p) ha
    · intro W a b hab
      have h₁ : (a ≫ p) ≫ δ = b := by
        calc
          _ = (a ≫ t) ≫ lineBase K := by rw [Category.assoc, pullback.condition, ← Category.assoc]
          _ = _ := by rw [hab, Category.assoc, hk, Category.comp_id]
      refine ⟨a ≫ p,?_,h₁⟩
      apply pullback.hom_ext
      · rw [Category.assoc, hs, Category.comp_id]
      · rw [Category.assoc, ht, ← Category.assoc, h₁, hab]
  have hc := hcut.comap t
  rw [← ker_of_closed_pullback sq] at hc
  obtain ⟨u,hu,hu'⟩ := presentation_iso (hr.trans (locus_range _).symm)
  have := hu
  have sq' : IsPullback u s (incl (s (genericPoint D))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using hu'⟩
  have hs' : s.ker = (incl (s (genericPoint D))).ker := by
    simpa using ker_of_closed_pullback sq'.flip
  rw [hs'] at hc
  exact hc.isomorphic (cuts_cartier (prime_cartier (rank_two π dim) _ hx))
    (prime_cartier (rank_two π dim) _ hx)

end DML.Ramification
