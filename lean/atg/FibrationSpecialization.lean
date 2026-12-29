import DistinctSpecialization
import TraceExclusion

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option maxHeartbeats 1200000 in
theorem surface_specialization {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [X.IsSeparated] (π : X ⟶ Sp K)
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (q : D ⟶ Sp K) [IsProjective q] {r : ℕ}
    (u : Fin r → (D ⟶ X)) (hu : Function.Injective u)
    (ho : ∀ i, u i ≫ π = q) :
    ∃ t : D, IsClosed {t} ∧ Function.Injective (fun i => u i t) := by
  classical
  have := IsProjective.isProper q
  have : LocallyOfFiniteType q := inferInstance
  have := LocallyOfFiniteType.jacobsonSpace q
  have hgen (i j : Fin r) (hij : i ≠ j) :
      genericPoint D ∉ range (equalizer.ι (u i) (u j)) := by
    rintro ⟨z,hz⟩
    have hd : IsDominant (equalizer.ι (u i) (u j)) := by
      constructor
      intro x
      exact (genericPoint_specializes x).mem_closed isClosed_closure
        (subset_closure ⟨z,hz⟩)
    apply hij
    apply hu
    apply ext_of_isDominant (equalizer.ι (u i) (u j))
    exact equalizer.condition _ _
  let U : Set D := ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (range (equalizer.ι (u i) (u j)))ᶜ
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        (equalizer.ι (u i) (u j)).isClosedMap.isClosed_range.isOpen_compl
  have hη : genericPoint D ∈ U := mem_iInter.mpr fun i => mem_iInter.mpr fun j =>
      mem_iInter.mpr fun hij => hgen i j hij
  obtain ⟨t,ht,htc⟩ := nonempty_inter_closedPoints ⟨_,hη⟩ hU.isLocallyClosed
  refine ⟨t,htc,?_⟩
  intro i j he
  by_contra hij
  have hti := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp ht i) j) hij
  apply hti
  let a := pointOfClosedPoint q t htc
  have ha : a ≫ q = 𝟙 _ := pointOfClosedPoint_comp ..
  have hh : a ≫ u i = a ≫ u j := by
    apply DML.equal_on_sections π _ _
      (by rw [Category.assoc,ho,ha]) (by rw [Category.assoc,ho,ha]) (closedPoint K)
    change u i (a (show Sp K from closedPoint K)) = u j (a (show Sp K from closedPoint K))
    rw [show a (show Sp K from closedPoint K) = t from pointOfClosedPoint_apply ..]
    exact he
  exact ⟨equalizer.lift a hh (show Sp K from closedPoint K), by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
    exact pointOfClosedPoint_apply ..⟩

end DML.ProjectivePlane
