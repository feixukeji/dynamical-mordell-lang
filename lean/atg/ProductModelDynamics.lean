import ProductModelSquare
import ProductCriticalMap

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
theorem pairModelMap_comm {K F : Type} [Field K] [Field F] {X Y Z W : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (q : Z ⟶ Sp F) (r : W ⟶ Sp F)
    (a : Sp K ⟶ Sp F) (j : X ⟶ Z) (k : Y ⟶ W)
    (sx : IsPullback j π q a) (sy : IsPullback k ρ r a)
    (u : X ⟶ X) (v : Y ⟶ Y) (U : Z ⟶ Z) (V : W ⟶ W)
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) (hU : U ≫ q = q) (hV : V ≫ r = r)
    (huj : u ≫ j = j ≫ U) (hvk : v ≫ k = k ≫ V) :
    productMap π ρ u v hu hv ≫ pairModelMap π ρ q r a j k sx sy =
      pairModelMap π ρ q r a j k sx sy ≫ productMap q r U V hU hV := by
  let m := pairModelMap π ρ q r a j k sx sy
  let F := productMap π ρ u v hu hv
  let G := productMap q r U V hU hV
  have hF₁ : F ≫ pullback.fst π ρ = pullback.fst π ρ ≫ u := by
    dsimp [F,productMap]; rw [Category.assoc,right_fst,left_fst]
  have hF₂ : F ≫ pullback.snd π ρ = pullback.snd π ρ ≫ v := by
    dsimp [F,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hG₁ : G ≫ pullback.fst q r = pullback.fst q r ≫ U := by
    dsimp [G,productMap]; rw [Category.assoc,right_fst,left_fst]
  have hG₂ : G ≫ pullback.snd q r = pullback.snd q r ≫ V := by
    dsimp [G,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hm₁ : m ≫ pullback.fst q r = pullback.fst π ρ ≫ j := pairModelMap_fst ..
  have hm₂ : m ≫ pullback.snd q r = pullback.snd π ρ ≫ k := pairModelMap_snd ..
  change F ≫ m = m ≫ G
  apply pullback.hom_ext
  · rw [Category.assoc,hm₁,← Category.assoc F,hF₁,Category.assoc,huj,
      ← Category.assoc,← hm₁,Category.assoc,← hG₁,Category.assoc]
  · rw [Category.assoc,hm₂,← Category.assoc F,hF₂,Category.assoc,hvk,
      ← Category.assoc,← hm₂,Category.assoc,← hG₂,Category.assoc]

end DML.Product
