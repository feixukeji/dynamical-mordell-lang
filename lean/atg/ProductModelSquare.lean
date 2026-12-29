import SmoothPairModel

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section
variable {K F : Type} [Field K] [Field F] {X Y Z W : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (q : Z ⟶ Sp F) (r : W ⟶ Sp F)
    (a : Sp K ⟶ Sp F) (j : X ⟶ Z) (k : Y ⟶ W)
    (sx : IsPullback j π q a) (sy : IsPullback k ρ r a)

def pairModelMap : (pullback π ρ : Scheme) ⟶ (pullback q r : Scheme) :=
  pullback.lift (pullback.fst π ρ ≫ j) (pullback.snd π ρ ≫ k) (by
    rw [Category.assoc,sx.w,← Category.assoc,pullback.condition,
      Category.assoc,← sy.w,← Category.assoc])

@[simp] theorem pairModelMap_fst :
    pairModelMap π ρ q r a j k sx sy ≫ pullback.fst q r = pullback.fst π ρ ≫ j :=
  pullback.lift_fst ..
@[simp] theorem pairModelMap_snd :
    pairModelMap π ρ q r a j k sx sy ≫ pullback.snd q r = pullback.snd π ρ ≫ k :=
  pullback.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem pairModelSquare : IsPullback (pairModelMap π ρ q r a j k sx sy)
    (pullback.fst π ρ ≫ π) (pullback.fst q r ≫ q) a := by
  let m := pairModelMap π ρ q r a j k sx sy
  have hm₁ : m ≫ pullback.fst q r = pullback.fst π ρ ≫ j := pairModelMap_fst ..
  have hm₂ : m ≫ pullback.snd q r = pullback.snd π ρ ≫ k := pairModelMap_snd ..
  have hw : m ≫ (pullback.fst q r ≫ q) = (pullback.fst π ρ ≫ π) ≫ a := by
    rw [← Category.assoc,hm₁,Category.assoc,sx.w,← Category.assoc]
  refine .mk' hw ?_ ?_
  · intro T b c hb hc
    apply pullback.hom_ext
    · apply sx.hom_ext
      · have hh := congrArg (· ≫ pullback.fst q r) hb
        change b ≫ (m ≫ pullback.fst q r) = c ≫ (m ≫ pullback.fst q r) at hh
        rwa [hm₁] at hh
      · simpa only [Category.assoc] using hc
    · apply sy.hom_ext
      · have hh := congrArg (· ≫ pullback.snd q r) hb
        change b ≫ (m ≫ pullback.snd q r) = c ≫ (m ≫ pullback.snd q r) at hh
        rwa [hm₂] at hh
      · calc
          (b ≫ pullback.snd π ρ) ≫ ρ = b ≫ (pullback.fst π ρ ≫ π) := by
            rw [Category.assoc,pullback.condition]
          _ = c ≫ (pullback.fst π ρ ≫ π) := hc
          _ = (c ≫ pullback.snd π ρ) ≫ ρ := by rw [Category.assoc,pullback.condition]
  · intro T b c hb
    let x := sx.lift (b ≫ pullback.fst q r) c (by
      rw [Category.assoc]; exact hb)
    let y := sy.lift (b ≫ pullback.snd q r) c (by
      rw [Category.assoc,← pullback.condition]; exact hb)
    have hx : x ≫ j = b ≫ pullback.fst q r := sx.lift_fst ..
    have hy : y ≫ k = b ≫ pullback.snd q r := sy.lift_fst ..
    have hx' : x ≫ π = c := sx.lift_snd ..
    have hy' : y ≫ ρ = c := sy.lift_snd ..
    let l := pullback.lift x y (hx'.trans hy'.symm)
    refine ⟨l,?_,?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc,hm₁,← Category.assoc,show l ≫ pullback.fst π ρ = x from pullback.lift_fst ..,hx]
      · rw [Category.assoc,hm₂,← Category.assoc,show l ≫ pullback.snd π ρ = y from pullback.lift_snd ..,hy]
    · rw [← Category.assoc,show l ≫ pullback.fst π ρ = x from pullback.lift_fst ..,hx']

end

end DML.Product
