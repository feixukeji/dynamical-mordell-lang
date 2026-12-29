import StandardP1Cut
import GenericSectionCut

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem section_p1_comparison {K : Type} [Field K] {F : Scheme.{0}}
    (e : F ≅ ProjectiveLine (Sp K)) (k : Sp K ⟶ F)
    (hk : k ≫ e.hom = ProjectiveLine.center (Sp K) 1)
    {L : F.Line} {t : F.Raw} (ht : Cuts k.ker L t) :
    L.Isomorphic (e.hom.lineMap (PSpace.relO1 (Sp K) (Fin 2))) := by
  classical
  let i := ProjectiveLine.center (Sp K) 1
  let z := i (closedPoint K)
  have hi : range (⇑i) = closure {z} := by
    rw [(show IsClosed {z} from by
      simpa only [z, Set.image_singleton] using
        i.isClosedMap _ (isClosed_singleton : IsClosed {(closedPoint K : Sp K)})).closure_eq]
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact mem_singleton_iff.mpr (congrArg i (Subsingleton.elim _ _))
    · intro hw
      exact ⟨closedPoint K, (mem_singleton_iff.mp hw).symm⟩
  obtain ⟨u,hu,he⟩ := presentation_iso (hi.trans (locus_range z).symm)
  have := hu
  have sq : IsPullback u i (incl z) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hki : i.ker = (incl z).ker := by simpa using ker_of_closed_pullback sq.flip
  have hc := DML.ProjectivePlane.standard_p1_cut K
  change Cut (incl z) _ _ at hc
  have hc' : Cuts i.ker _ _ := hki.symm ▸ hc.toCuts
  have hsq : IsPullback k (𝟙 _) e.hom i := by
    apply IsPullback.flip
    exact IsPullback.of_horiz_isIso ⟨by simpa using hk.symm⟩
  have hker := ker_of_closed_pullback hsq
  have hco := hc'.comap e.hom
  rw [← hker] at hco
  have hiCart : i.ker.IsCartier := by
    rw [hki]
    exact hc.toCuts.isCartier (fun w => (hc.regular w).mem_nonZeroDivisors)
  have hcart : k.ker.IsCartier := by
    rw [hker]
    exact hiCart.comap e.hom
  exact ht.isomorphic hco hcart

end DML.Picard
