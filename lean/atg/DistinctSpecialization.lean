module

public import PencilBase
public import ProjectiveExt

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace IsLocalRing

set_option maxHeartbeats 1200000 in
theorem distinct_specialization {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (q : D ⟶ Sp K) [IsProjective q] {r : ℕ}
    (u : Fin r → (D ⟶ space K)) (hu : Function.Injective u)
    (ho : ∀ i, u i ≫ base K = q) {p : space K} (hp : IsClosed {p})
    (hg : ∀ i, u i (genericPoint D) ≠ p) :
    ∃ t : D, IsClosed {t} ∧ Function.Injective (fun i => u i t) ∧ ∀ i, u i t ≠ p := by
  classical
  have : IsSeparated (base K) := inferInstance
  have : (space K).IsSeparated := by
    constructor
    rw [← terminal.comp_from (base K)]
    infer_instance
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
    have := hd
    apply hij
    apply hu
    apply ext_of_isDominant (equalizer.ι (u i) (u j))
    exact equalizer.condition _ _
  let U : Set D := (⋂ i, (⇑(u i)) ⁻¹' ({p}ᶜ : Set (space K))) ∩
    (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (range (equalizer.ι (u i) (u j)))ᶜ)
  have hU : IsOpen U := by
    exact (isOpen_iInter_of_finite fun i => hp.isOpen_compl.preimage (u i).continuous).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => (equalizer.ι (u i) (u j)).isClosedMap.isClosed_range.isOpen_compl)
  have hη : genericPoint D ∈ U := by
    refine ⟨mem_iInter.mpr (fun i => hg i), mem_iInter.mpr fun i => mem_iInter.mpr fun j =>
      mem_iInter.mpr fun hij => hgen i j hij⟩
  obtain ⟨t,ht,htc⟩ := nonempty_inter_closedPoints ⟨_,hη⟩ hU.isLocallyClosed
  have htp (i : Fin r) : u i t ≠ p := mem_iInter.mp ht.1 i
  have hti (i j : Fin r) (hij : i ≠ j) : t ∉ range (equalizer.ι (u i) (u j)) :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp ht.2 i) j) hij
  refine ⟨t,htc,?_,htp⟩
  intro i j he
  by_contra hij
  apply hti i j hij
  let a := pointOfClosedPoint q t htc
  have ha : a ≫ q = 𝟙 _ := pointOfClosedPoint_comp ..
  have hh : a ≫ u i = a ≫ u j := by
    apply DML.equal_on_sections (base K) _ _
      (by rw [Category.assoc,ho,ha]) (by rw [Category.assoc,ho,ha]) (closedPoint K)
    change u i (a (show Sp K from closedPoint K)) = u j (a (show Sp K from closedPoint K))
    rw [show a (show Sp K from closedPoint K) = t from pointOfClosedPoint_apply ..]
    exact he
  exact ⟨equalizer.lift a hh (show Sp K from closedPoint K), by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
    exact pointOfClosedPoint_apply ..⟩

end DML.ProjectivePlane
