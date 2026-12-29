import PointedP1MapIso
import ThreeSectionsMap

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

private theorem cuts_exists_iso {X : Scheme.{0}} (I : X.IdealSheafData)
    {L M : X.Line} {q : X.Raw} (h : L.Isomorphic M) (hq : Cuts I L q) :
    ∃ t : X.Raw, Cuts I M t := by
  classical
  obtain ⟨u,hu⟩ := h
  refine ⟨(show X.Raw from u.val)*q, ?_⟩
  constructor
  · rw [← hu, reg_principal_mul]
    exact hq.reg
  · intro x
    rw [hq.stalk x, Pi.mul_apply, mul_comm (u.val x),
      Ideal.span_singleton_mul_right_unit (u.isUnit.apply x)]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem section_fibre_map_iso {K L : Type} [Field K] [Field L] [CharZero L]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B) (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (b : X ⟶ source K) (hb : (b.lineMap (lineBundle K)).Isomorphic (primeLine x))
    (i : Sp L ⟶ B) (e : (pullback p i : Scheme) ≅ source L)
    (he : e.hom ≫ lineBase L = pullback.snd p i) :
    IsIso (prod.lift (pullback.snd p i)
      (pullback.fst p i ≫ b ≫ (prod.snd : source K ⟶ PSpace (Fin 2))) :
        (pullback p i : Scheme) ⟶ source L) := by
  classical
  let j := pullback.fst p i
  let q := pullback.snd p i
  let k : Sp L ⟶ (pullback p i : Scheme) :=
    pullback.lift (i ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hk : k ≫ q = 𝟙 _ := pullback.lift_snd ..
  have hk' : k ≫ j = i ≫ s := pullback.lift_fst ..
  have sq : IsPullback k i j s := by
    refine .mk' hk' ?_ ?_
    · intro T a b' ha _
      have hh := congrArg (fun t => t ≫ q) ha
      simpa only [Category.assoc, hk, Category.comp_id] using hh
    · intro T a b' hab
      have hi : (a ≫ q) ≫ i = b' := by
        calc
          _ = (a ≫ j) ≫ p := by dsimp [q, j]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          _ = _ := by rw [hab, Category.assoc, hs, Category.comp_id]
      refine ⟨a ≫ q,?_,hi⟩
      apply pullback.hom_ext
      · change ((a ≫ q) ≫ k) ≫ j = a ≫ j
        rw [Category.assoc, hk', ← Category.assoc, hi, hab]
      · change ((a ≫ q) ≫ k) ≫ q = a ≫ q
        rw [Category.assoc, hk, Category.comp_id]
  have hkker : k.ker = s.ker.comap j := ker_of_closed_pullback sq
  obtain ⟨u,hu,hu'⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have sq' : IsPullback u s (incl x) (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by simpa using hu'⟩
  have hs' : s.ker = (incl x).ker := by simpa using ker_of_closed_pullback sq'.flip
  have hcs : Cuts s.ker (primeLine x) (primeEquation x) := by
    rw [hs']
    exact cuts_cartier (prime_cartier (rank_two π dim) x hx)
  have hc := hcs.comap j
  rw [← hkker] at hc
  let a : (pullback p i : Scheme) ⟶ source L := prod.lift q (j ≫ b ≫ prod.snd)
  have ha : a ≫ lineBase L = q := prod.lift_fst ..
  have ha' : (a.lineMap (lineBundle L)).Isomorphic (j.lineMap (primeLine x)) := by
    have heq : a.lineMap (lineBundle L) = j.lineMap (b.lineMap (lineBundle K)) := by
      change a.lineMap (PSpace.relO1 (Sp L) (Fin 2)) =
        j.lineMap (b.lineMap (PSpace.relO1 (Sp K) (Fin 2)))
      rw [PSpace.lineMap_relO1 a, PSpace.lineMap_relO1 b,
        show a ≫ (prod.snd : source L ⟶ PSpace (Fin 2)) = j ≫ b ≫ prod.snd from prod.lift_snd ..,
        Scheme.Hom.comp_lineMap, Scheme.Hom.comp_lineMap]
      rfl
    rw [heq]
    exact hb.pull j
  obtain ⟨t,ht⟩ := cuts_exists_iso _ ha'.symm hc
  exact pointed_p1_map_iso q k hk e he a ha ht

end DML.Ramification
