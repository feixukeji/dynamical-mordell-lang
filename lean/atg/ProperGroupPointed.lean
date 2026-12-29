import FiniteEtaleCoverLift
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.ProductRigidity

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.ProductRigidity
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Product.SectionFibers

variable {S : Scheme.{0}} (H : AGp S)

def groupDifference {X : SFT S} (f g : X ⟶ H.alg) : X ⟶ H.alg :=
  H.ofPt (fun x => H.run f x - H.run g x) (by
    intro R R' _ _ s x φ
    rw [AGp.run_map,AGp.run_map,map_sub])

@[simp] theorem run_groupDifference {X : SFT S} (f g : X ⟶ H.alg)
    {R : Type} [CommRing R] {s : S.pt R} (x : X.pt s) :
    H.run (groupDifference H f g) x = H.run f x - H.run g x := by
  exact AGp.run_ofPt H _ _ x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
theorem pointed_is_additive {K : Type} [Field K] (G H : AGp (Sp K))
    (hG : G.Good) [IsProper G.alg.π] (f : G.alg ⟶ H.alg)
    (hz : G.zeroHom ≫ f = H.zeroHom) : G.IsAdditive H f := by
  classical
  have : Smooth G.alg.π := hG.smooth
  have : GeometricallyConnected G.alg.π := hG.geo
  have : AlgebraicGeometry.IsReduced G.alg.X := Smooth.isReduced G.alg.π
  have : Smooth (pullback.fst G.alg.π G.alg.π) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback G.alg.π G.alg.π).flip inferInstance
  have : AlgebraicGeometry.IsReduced (pullback G.alg.π G.alg.π : Scheme) :=
    Smooth.isReduced (pullback.fst G.alg.π G.alg.π)
  have : ConnectedSpace G.alg.X := GeometricallyConnected.connectedSpace G.alg.π G.alg.π.isOpenMap
  have : PreconnectedSpace G.alg.X := inferInstance
  have : H.alg.X.IsSeparated := by
    rw [Scheme.isSeparated_iff]
    have : IsSeparated (terminal.from (Sp K) : Sp K ⟶ _) := inferInstance
    have : IsSeparated (H.alg.π ≫ (terminal.from (Sp K) : Sp K ⟶ _)) := inferInstance
    rw [← terminal.comp_from H.alg.π]
    infer_instance
  let d := groupDifference H (G.addHom ≫ f) (SFT.prodMap f f ≫ H.addHom)
  let z : Sp K ⟶ G.alg.X := G.zeroHom.hom
  have hz' : z ≫ G.alg.π = 𝟙 _ := G.zeroHom.over
  let iR : G.alg ⟶ G.alg.prod G.alg :=
    SFT.pair (𝟙 _) (G.alg.toBase ≫ G.zeroHom)
  let iL : G.alg ⟶ G.alg.prod G.alg :=
    SFT.pair (G.alg.toBase ≫ G.zeroHom) (𝟙 _)
  have hiR : productRightFiberInclusion G.alg.π G.alg.π z hz' = iR.hom := by
    apply pullback.hom_ext
    · rw [productRightFiberInclusion_fst]
      exact (congrArg SFT.Hom.hom (SFT.pair_fst (𝟙 _) (G.alg.toBase ≫ G.zeroHom))).symm
    · rw [productRightFiberInclusion_snd]
      exact (congrArg SFT.Hom.hom (SFT.pair_snd (𝟙 _) (G.alg.toBase ≫ G.zeroHom))).symm
  have hiL : productLeftSection G.alg.π G.alg.π z hz' = iL.hom := by
    apply pullback.hom_ext
    · rw [productLeftSection_fst]
      exact (congrArg SFT.Hom.hom (SFT.pair_fst (G.alg.toBase ≫ G.zeroHom) (𝟙 _))).symm
    · rw [productLeftSection_snd]
      exact (congrArg SFT.Hom.hom (SFT.pair_snd (G.alg.toBase ≫ G.zeroHom) (𝟙 _))).symm
  have hf0 {R : Type} [CommRing R] (s : (Sp K).pt R) :
      H.run f (G.rawEquiv s 0) = 0 := by
    rw [← AGp.zeroHom_pt (G := G) (SFT.basePt s), ← AGp.run_comp, hz, AGp.run_zeroHom]
  have hf0' {R : Type} [CommRing R] (s : (Sp K).pt R) :
      SFT.Hom.pt f (G.rawEquiv s 0) = H.rawEquiv s 0 := by
    rw [← AGp.raw_run, hf0]
  have hdR : iR ≫ d = G.alg.toBase ≫ H.zeroHom := by
    apply H.run_ext
    intro R _ s x
    simp [d,iR,groupDifference,SFT.prodMap,AGp.run_addHom,hf0']
    simp [AGp.run,SFT.fst_pairPt,SFT.snd_pairPt]
  have hdL : iL ≫ d = G.alg.toBase ≫ H.zeroHom := by
    apply H.run_ext
    intro R _ s x
    simp [d,iL,groupDifference,SFT.prodMap,AGp.run_addHom,hf0']
    simp [AGp.run,SFT.fst_pairPt,SFT.snd_pairPt]
  let zH : Sp K ⟶ H.alg.X := H.zeroHom.hom
  have hR : productRightFiberInclusion G.alg.π G.alg.π z hz' ≫ d.hom = G.alg.π ≫ zH := by
    rw [hiR,← SFT.comp_hom,hdR,SFT.comp_hom]
    rfl
  have hL : productLeftSection G.alg.π G.alg.π z hz' ≫ d.hom = G.alg.π ≫ zH := by
    rw [hiL,← SFT.comp_hom,hdL,SFT.comp_hom]
    rfl
  have hd := smoothProperProductMap_eq_constant_of_axes G.alg.π G.alg.π
    z hz' z hz' d.hom zH hR hL
  have hd' : d = (G.alg.prod G.alg).toBase ≫ H.zeroHom := by
    apply SFT.Hom.ext
    rw [SFT.comp_hom]
    calc
      d.hom = _ := hd
      _ = _ := by
        change pullback.snd G.alg.π G.alg.π ≫ G.alg.π ≫ zH =
          (pullback.fst G.alg.π G.alg.π ≫ G.alg.π) ≫ H.zeroHom.hom
        rw [← Category.assoc,← pullback.condition,Category.assoc]
  intro R _ s x y
  let t := SFT.pairPt (G.rawEquiv s x) (G.rawEquiv s y)
  have hh := congrArg (fun m => H.run m t) hd'
  simp [d,groupDifference,SFT.prodMap,t,AGp.run_addHom] at hh
  simp [AGp.run,SFT.fst_pairPt,SFT.snd_pairPt] at hh
  exact sub_eq_zero.mp hh

end DML.Elliptic
