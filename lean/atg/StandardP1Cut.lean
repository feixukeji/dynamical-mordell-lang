module

public import ProjectiveLineDegree

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

private def origin (K : Type) [Field K] : PrimeSpectrum (Polynomial K) :=
  PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K)) (closedPoint K)

private theorem origin_ideal (K : Type) [Field K] :
    (origin K).asIdeal = Ideal.span {Polynomial.X} := by
  rw [origin, PrimeSpectrum.comap_asIdeal]
  have h : (closedPoint K).asIdeal = (⊥ : Ideal K) := by
    exact IsLocalRing.maximalIdeal_eq_bot
  rw [h, ← RingHom.ker_eq_comap_bot, Polynomial.ker_evalRingHom]
  simp

private theorem origin_germ (K : Type) [Field K] :
    Ideal.span { (Sp (Polynomial K)).germOs ⊤ (origin K) (by simp)
      (Sp.global Polynomial.X) } = maximalIdeal ((Sp (Polynomial K)).Os (origin K)) := by
  let p : PrimeSpectrum (Polynomial K) := origin K
  let S := Sp (Polynomial K)
  let : Algebra (Polynomial K) (S.Os (show S from p)) :=
    (StructureSheaf.toStalk (Polynomial K) p).hom.toAlgebra
  have : IsLocalization.AtPrime (S.Os (show S from p)) p.asIdeal := by
    exact (inferInstance : IsLocalization.AtPrime
      ((Spec.structureSheaf (Polynomial K)).presheaf.stalk p) p.asIdeal)
  have hg (r : Polynomial K) :
      S.germOs ⊤ (show S from p) (by simp) (Sp.global r) =
        algebraMap (Polynomial K) (S.Os (show S from p)) r := by
    rfl
  change Ideal.span {S.germOs ⊤ (show S from p) (by simp) (Sp.global Polynomial.X)} = _
  rw [hg]
  have hp : p.asIdeal = Ideal.span {Polynomial.X} := origin_ideal K
  change Ideal.span {_} = maximalIdeal (S.Os (show S from p))
  rw [← Set.image_singleton, ← Ideal.map_span, ← hp]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal _

private theorem center_eq_origin (K : Type) [Field K] :
    Sp.map (Polynomial.evalRingHom (0 : K)) ≫ ProjectiveLine.ofPoly K 1 =
      ProjectiveLine.center (Sp K) 1 := by
  rw [ProjectiveLine.ofPoly_eq_mk, ProjectiveLine.comp_mk]
  unfold ProjectiveLine.center
  congr 1
  · rw [← Sp.map_comp]
    have h : (Polynomial.evalRingHom (0 : K)).comp Polynomial.C = RingHom.id K := by
      ext r
      simp
    rw [h, Sp.map_id]
  · change (Sp.map (Polynomial.evalRingHom (0 : K))).appTop
      (Sp.global Polynomial.X) = 0
    change (Sp.map (Polynomial.evalRingHom (0 : K))).appTop
      ((Scheme.ΓSpecIso _).inv (Polynomial.X)) = 0
    rw [← CommRingCat.comp_apply]
    change (ConcreteCategory.hom ((Scheme.ΓSpecIso _).inv ≫
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))).appTop))
      Polynomial.X = 0
    rw [← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))]
    change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ((Polynomial.evalRingHom (0 : K)) Polynomial.X) = 0
    simp

private theorem ratio_origin (K : Type) [Field K] :
    let p : ↥(Sp (Polynomial K)) := origin K
    let f := ProjectiveLine.ofPoly K 1
    let h : f p ∈ ProjectiveLine.chart (Sp K) 1 :=
      (ProjectiveLine.lands_ofPoly K 1).mem p
    f.mapOs p ((ProjectiveLine (Sp K)).germOs _ _ h (ProjectiveLine.ratio (Sp K) 1)) =
      (Sp (Polynomial K)).germOs ⊤ p (by simp) (Sp.global Polynomial.X) := by
  dsimp only
  rw [Scheme.Hom.mapOs_germOs]
  have hc := ProjectiveLine.coord_ofPoly K 1
  change (Sp (Polynomial K)).germOs _ _ _ _ = _
  rw [← hc]
  unfold ProjectiveLine.Lands.coord
  unfold Scheme.Hom.appLE
  rw [CommRingCat.comp_apply, Scheme.germOs_res]
private theorem center_span (K : Type) [Field K] :
    let S := Sp K
    let z := ProjectiveLine.center S 1 (closedPoint K)
    Ideal.span {PSpace.relX S (0 : Fin 2) z} = maximalIdeal ((ProjectiveLine S).Os z) := by
  dsimp only
  let S := Sp K
  let p : ↥(Sp (Polynomial K)) := origin K
  let f := ProjectiveLine.ofPoly K 1
  let z := f p
  have hz : z = ProjectiveLine.center S 1 (closedPoint K) := by
    have hp : Sp.map (Polynomial.evalRingHom (0 : K)) (closedPoint K) = p := rfl
    have h := congrArg (fun g : Sp K ⟶ ProjectiveLine S => g (closedPoint K))
      (center_eq_origin K)
    simpa only [Scheme.Hom.comp_apply, hp] using h
  have hchart : z ∈ ProjectiveLine.chart S 1 := (ProjectiveLine.lands_ofPoly K 1).mem p
  have hb : Function.Bijective (f.mapOs p) := by
    have hi := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion f)).2 p
    exact ConcreteCategory.bijective_of_isIso (f.stalkMap p)
  have hinj : Function.Injective (Ideal.map (f.mapOs p)) :=
    (show Function.LeftInverse (Ideal.comap (f.mapOs p)) (Ideal.map (f.mapOs p)) from
      fun I => Ideal.comap_map_of_bijective _ hb).injective
  have hr : Ideal.span {((ProjectiveLine S).germOs _ z hchart
      (ProjectiveLine.ratio S 1))} = maximalIdeal ((ProjectiveLine S).Os z) := by
    apply hinj
    rw [Ideal.map_span, Set.image_singleton, IsLocalRing.map_maximalIdeal_of_surjective _ hb.2]
    rw [ratio_origin K]
    exact origin_germ K
  have hu : IsUnit (PSpace.relX S (1 : Fin 2) z) :=
    (PSpace.isUnit_relX S 1 z).mpr hchart
  have he := PSpace.relX_mul_relRatio S (1 : Fin 2) 0 z hchart
  change PSpace.relX S 1 z * ((ProjectiveLine S).germOs _ z hchart
    (ProjectiveLine.ratio S 1)) = PSpace.relX S 0 z at he
  rw [← hz]
  change Ideal.span {PSpace.relX S 0 z} = _
  rw [← he, Ideal.span_singleton_mul_left_unit hu]
  exact hr


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem standard_p1_cut (K : Type) [Field K] :
    Cut (incl (ProjectiveLine.center (Sp K) 1 (closedPoint K)))
      (PSpace.relO1 (Sp K) (Fin 2)) (PSpace.relX (Sp K) 0) := by
  classical
  let S := Sp K
  let X := ProjectiveLine S
  have : AlgebraicGeometry.IsIntegral X := by
    have : Smooth (prod.fst : S ⨯ PSpace (Fin 2) ⟶ S) := inferInstance
    have := Smooth.isReduced (prod.fst : S ⨯ PSpace (Fin 2) ⟶ S)
    exact isIntegral_of_irreducibleSpace_of_isReduced X
  let z := ProjectiveLine.center S 1 (closedPoint K)
  let s := PSpace.relX S (0 : Fin 2)
  have hzclosed : IsClosed {z} := by
    simpa only [z, Set.image_singleton] using
      (ProjectiveLine.center S 1).isClosedMap _
        (isClosed_singleton : IsClosed {(closedPoint K : S)})
  have hs : (PSpace.relO1 S (Fin 2)).Reg s := PSpace.reg_relX S 0
  have hz (w : X) (hw : w ≠ z) : IsUnit (s w) := by
    apply (PSpace.isUnit_relX S 0 w).mpr
    by_contra hh
    have h : w ∈ Set.range (ProjectiveLine.center S 1) := by
      rw [ProjectiveLine.range_center S (by decide : (1 : Fin 2) ≠ 0)]
      exact hh
    obtain ⟨p,hp⟩ := h
    exact hw (hp.symm.trans (congrArg (fun p => ProjectiveLine.center S 1 p)
      (Subsingleton.elim p (closedPoint K))))
  have hspan : Ideal.span {s z} = maximalIdeal (X.Os z) := center_span K
  have hc : Cut (incl z) (PSpace.relO1 S (Fin 2)) s := by
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · intro w
      by_cases hw : w = z
      · subst w
        rw [stalk_at_prime]
        exact hspan.symm
      · have hk : (incl z).ker.stalk w = ⊤ := by
          by_contra hh
          have h := (mem_support_iff_stalk_ne_top _).mpr hh
          rw [(incl z).mem_support_ker, locus_range, hzclosed.closure_eq] at h
          exact hw (Set.mem_singleton_iff.mp h)
        rw [hk, Ideal.span_singleton_eq_top.mpr (hz w hw)]
    · intro w
      apply IsRegular.of_ne_zero
      have hne : s ≠ 0 := by
        intro he
        have h := (PSpace.isUnit_relX S 0 _).mpr
          ((ProjectiveLine.lands_center S 0).mem (closedPoint K))
        exact h.ne_zero (congrFun he _)
      exact (reg_ne_zero_iff hs w).mp hne
  exact hc

end DML.ProjectivePlane
