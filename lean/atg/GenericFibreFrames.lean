import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Vojta.Geometry.Marking.GenericInclusions
import PicardDecomposition
import BiratPicardInjective

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

theorem generic_fibre_stalk {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) (x : X) (hx : p x = genericPoint B) :
    let η : Sp B.Fn ⟶ B := B.fromSpecStalk (genericPoint B)
    ∃ z : (pullback p η : Scheme), (pullback.fst p η) z = x ∧
      Function.Bijective ((pullback.fst p η).mapOs z) := by
  dsimp only
  let η : Sp B.Fn ⟶ B := B.fromSpecStalk (genericPoint B)
  have hi : IsGenericInclusion η := ⟨Iso.refl _, Category.id_comp _⟩
  have := hi.isPreimmersion
  have := hi.flat
  let v : Sp B.Fn := IsLocalRing.closedPoint B.Fn
  have hv : η v = genericPoint B := hi.apply_eq v
  have hb : Function.Bijective (η.mapOs v) := Scheme.Hom.bijective_mapOs_flat η v
  have sq : IsPullback (pullback.fst p η) (pullback.snd p η) p η := .of_hasPullback ..
  obtain ⟨z,hz,hz'⟩ := Scheme.exists_preimage_of_isPullback sq x v (hx.trans hv.symm)
  refine ⟨z,hz,?_⟩
  exact Scheme.Hom.bijective_mapOs_baseChange sq (by rw [hz']; exact hb)

set_option backward.isDefEq.respectTransparency false in
theorem generic_fibre_dominant {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) [IsDominant p]
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)] :
    IsDominant (pullback.fst p (B.fromSpecStalk (genericPoint B))) := by
  let η := B.fromSpecStalk (genericPoint B)
  let F := (pullback p η : Scheme)
  let j := pullback.fst p η
  obtain ⟨z,hz,_⟩ := generic_fibre_stalk p (genericPoint X) p.genericPoint_map
  have hg : j (genericPoint F) = genericPoint X := by
    have hh : j (genericPoint F) ⤳ genericPoint X := by
      exact (congrArg (fun w : X => j (genericPoint F) ⤳ w) hz).mp
        ((genericPoint_specializes z).map j.continuous)
    exact ((genericPoint_specializes _).antisymm hh).eq.symm
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  apply eq_univ_of_forall
  intro x
  have hh : genericPoint X ∈ closure (range (⇑j)) := hg ▸ subset_closure (mem_range_self _)
  exact (genericPoint_specializes x).mem_closed isClosed_closure hh

set_option backward.isDefEq.respectTransparency false in
theorem generic_horizontal_unit {K : Type} [Field K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B) [IsDominant p]
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)]
    (L : X.Line) (a : X.Fn) {x : X} (hx : Order.height x = 1)
    (hpx : p x = genericPoint B)
    (h : letI := generic_fibre_dominant p
      ∀ z : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme),
      LocalUnit z (((pullback.fst p (B.fromSpecStalk (genericPoint B))).lineMap L).coeff z *
        (pullback.fst p (B.fromSpecStalk (genericPoint B))).mapFn a)) :
    LocalUnit x (L.coeff x * a) := by
  let j := pullback.fst p (B.fromSpecStalk (genericPoint B))
  have : IsDominant j := generic_fibre_dominant p
  obtain ⟨z,hz,hbij⟩ := generic_fibre_stalk p x hpx
  have := dvr_prime (rank_two π dim) x hx
  subst x
  apply localUnit_descent j z
  rw [map_mul, ← map_line_coeff]
  exact h z

private theorem generic_toFn_surjective (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    Function.Surjective (X.toFn (genericPoint X)) := by
  have hf := Scheme.isField_os_of_isMax
    (show IsMax (genericPoint X) from fun y _ => genericPoint_specializes y)
  let _ := hf.toField
  intro a
  obtain ⟨b,c,hc,he⟩ := IsFractionRing.div_surjective (X.Os (genericPoint X)) a
  rw [X.algebraMap_fn] at he
  exact ⟨b/c, by rw [map_div₀]; exact he⟩

set_option backward.isDefEq.respectTransparency false in
theorem generic_fibre_mapFn_surjective {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) [IsDominant p]
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)] :
    letI := generic_fibre_dominant p
    Function.Surjective (pullback.fst p (B.fromSpecStalk (genericPoint B))).mapFn := by
  let j := pullback.fst p (B.fromSpecStalk (genericPoint B))
  have : IsDominant j := generic_fibre_dominant p
  let η := B.fromSpecStalk (genericPoint B)
  have hi : IsGenericInclusion η := ⟨Iso.refl _, Category.id_comp _⟩
  have := hi.isPreimmersion
  have sq : IsPullback j (pullback.snd p η) p η := .of_hasPullback ..
  have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip hi.isPreimmersion
  obtain ⟨z,hz,hbij⟩ := generic_fibre_stalk p (genericPoint X) p.genericPoint_map
  have hg : j (genericPoint (pullback p η : Scheme)) = genericPoint X := by
    have hh : j (genericPoint (pullback p η : Scheme)) ⤳ genericPoint X := by
      exact (congrArg (fun w : X => j (genericPoint (pullback p η : Scheme)) ⤳ w) hz).mp
        ((genericPoint_specializes z).map j.continuous)
    exact ((genericPoint_specializes _).antisymm hh).eq.symm
  have hzg : z = genericPoint (pullback p η : Scheme) :=
    j.isEmbedding.injective (hz.trans hg.symm)
  intro a
  have hb' : Function.Surjective ((pullback p η : Scheme).toFn z) := by
    rw [hzg]
    exact generic_toFn_surjective (pullback p η : Scheme)
  obtain ⟨b,hb⟩ := hb' a
  obtain ⟨c,hc⟩ := hbij.surjective b
  exact ⟨X.toFn (j z) c, by rw [j.mapFn_toFn, hc, hb]⟩

set_option backward.isDefEq.respectTransparency false in
theorem generic_trivial_frame {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) [IsDominant p]
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)]
    (L : X.Line)
    (hL : ((pullback.fst p (B.fromSpecStalk (genericPoint B))).lineMap L).Isomorphic 1) :
    ∃ a : X.Fn, a ≠ 0 ∧
      letI := generic_fibre_dominant p
      ∀ z : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme),
        LocalUnit z (((pullback.fst p (B.fromSpecStalk (genericPoint B))).lineMap L).coeff z *
          (pullback.fst p (B.fromSpecStalk (genericPoint B))).mapFn a) := by
  let F := (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)
  let j := pullback.fst p (B.fromSpecStalk (genericPoint B))
  have : IsDominant j := generic_fibre_dominant p
  obtain ⟨u,hu⟩ := hL.symm
  rw [mul_one] at hu
  obtain ⟨a,ha⟩ := generic_fibre_mapFn_surjective p (F.atGen u.val)
  have ha0 : a ≠ 0 := by
    intro hh
    rw [hh, map_zero] at ha
    exact (u.isUnit.map F.atGen).ne_zero ha.symm
  refine ⟨a,ha0,?_⟩
  intro z
  have hr : (j.lineMap L).Reg u.val := by
    rw [← hu]
    exact reg_principal _ u
  rw [ha, ← (hr z).toFn]
  exact LocalUnit.of_unit (u.isUnit.apply z)

end DML.Picard
