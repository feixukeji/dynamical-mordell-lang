import SectionFibreMapIso
import FibrewiseIsoCurve

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set DML.ProjectivePlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem product_fibre_projection_iso {K L : Type} [Field K] [Field L]
    {B : Scheme.{0}} (ρ : B ⟶ Sp K) (i : Sp L ⟶ B) :
    IsIso (prod.lift
      (pullback.snd (pullback.fst ρ (lineBase K)) i)
      (pullback.fst (pullback.fst ρ (lineBase K)) i ≫ pullback.snd ρ (lineBase K) ≫
        (prod.snd : source K ⟶ PSpace (Fin 2))) :
        (pullback (pullback.fst ρ (lineBase K)) i : Scheme) ⟶ source L) := by
  classical
  let Q := (pullback ρ (lineBase K) : Scheme)
  let q := (pullback.fst ρ (lineBase K))
  let t := (pullback.snd ρ (lineBase K))
  let d : (pullback q i : Scheme) ⟶ source L :=
    prod.lift (pullback.snd q i) (pullback.fst q i ≫ t ≫ prod.snd)
  let j : source L ⟶ source K := prod.lift (lineBase L ≫ i ≫ ρ) prod.snd
  have hj₁ : j ≫ lineBase K = lineBase L ≫ i ≫ ρ := prod.lift_fst ..
  have hj₂ : j ≫ (prod.snd : source K ⟶ PSpace (Fin 2)) = prod.snd := prod.lift_snd ..
  let v : source L ⟶ Q := pullback.lift (lineBase L ≫ i) j (by rw [Category.assoc, hj₁])
  have hv₁ : v ≫ q = lineBase L ≫ i := pullback.lift_fst ..
  have hv₂ : v ≫ t = j := pullback.lift_snd ..
  let c : source L ⟶ (pullback q i : Scheme) := pullback.lift v (lineBase L) hv₁
  have hc₁ : c ≫ pullback.fst q i = v := pullback.lift_fst ..
  have hc₂ : c ≫ pullback.snd q i = lineBase L := pullback.lift_snd ..
  have hd₁ : d ≫ lineBase L = pullback.snd q i := prod.lift_fst ..
  have hd₂ : d ≫ (prod.snd : source L ⟶ PSpace (Fin 2)) = pullback.fst q i ≫ t ≫ prod.snd :=
    prod.lift_snd ..
  have hcd : c ≫ d = 𝟙 _ := by
    apply prod.hom_ext
    · rw [Category.assoc, hd₁, hc₂, Category.id_comp]
    · rw [Category.assoc, hd₂, ← Category.assoc, hc₁, ← Category.assoc, hv₂, hj₂,
        Category.id_comp]
  have hdc : d ≫ c = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hc₁, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hv₁, ← Category.assoc, hd₁]
        exact pullback.condition.symm
      · rw [Category.assoc, hv₂]
        apply prod.hom_ext
        · rw [Category.assoc, hj₁, ← Category.assoc, hd₁]
          have hh := congrArg (fun f => pullback.fst q i ≫ f)
            (pullback.condition : pullback.fst ρ (lineBase K) ≫ ρ =
              pullback.snd ρ (lineBase K) ≫ lineBase K)
          rw [← Category.assoc (pullback.snd q i) i ρ, ← pullback.condition]
          simpa only [Category.assoc, q, t] using hh
        · rw [Category.assoc, hj₂, hd₂, Category.assoc]
    · rw [Category.assoc, hc₂, hd₁, Category.id_comp]
  have : IsIso d := ⟨c,hdc,hcd⟩
  exact this

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem section_product_fibre_iso {K L : Type} [Field K] [Field L] [CharZero L]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) (p : X ⟶ B) (s : B ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ p = 𝟙 B) {x : X} (hx : Order.height x = 1)
    (hr : range (⇑s) = closure {x})
    (b : X ⟶ source K) (hb : (b.lineMap (lineBundle K)).Isomorphic (primeLine x))
    (r : X ⟶ (pullback ρ (lineBase K) : Scheme))
    (hr₁ : r ≫ pullback.fst ρ (lineBase K) = p)
    (hr₂ : r ≫ pullback.snd ρ (lineBase K) = b)
    (i : Sp L ⟶ B) (e : (pullback p i : Scheme) ≅ source L)
    (he : e.hom ≫ lineBase L = pullback.snd p i) :
    IsIso (overFibreMap p (pullback.fst ρ (lineBase K)) r hr₁ i) := by
  let q := pullback.fst ρ (lineBase K)
  let d : (pullback q i : Scheme) ⟶ source L := prod.lift (pullback.snd q i)
    (pullback.fst q i ≫ pullback.snd ρ (lineBase K) ≫ prod.snd)
  have : IsIso d := product_fibre_projection_iso ρ i
  have ha := section_fibre_map_iso π dim p s hs hx hr b hb i e he
  have heq : overFibreMap p q r hr₁ i ≫ d =
      prod.lift (pullback.snd p i) (pullback.fst p i ≫ b ≫ prod.snd) := by
    apply prod.hom_ext
    · change (overFibreMap p q r hr₁ i ≫ d) ≫ lineBase L = _
      rw [Category.assoc, show d ≫ lineBase L = pullback.snd q i from prod.lift_fst ..,
        overFibreMap_snd]
      exact (prod.lift_fst ..).symm
    · rw [Category.assoc, show d ≫ prod.snd = pullback.fst q i ≫
          pullback.snd ρ (lineBase K) ≫ prod.snd from prod.lift_snd ..,
        ← Category.assoc, overFibreMap_fst, Category.assoc, ← Category.assoc r, hr₂,
        prod.lift_snd]
  have : IsIso (overFibreMap p q r hr₁ i ≫ d) := heq.symm ▸ ha
  exact IsIso.of_isIso_comp_right _ d

end DML.Ramification
