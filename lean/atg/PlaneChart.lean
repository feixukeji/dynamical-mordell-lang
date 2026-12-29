module

public import FiniteExceptional
public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane

/-! Factorial coordinate charts and the integral line at infinity. -/
@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DML.Picard

variable (K : Type) [Field K]

theorem planeChart_affine (i : Fin 3) :
    IsAffineOpen (PSpace.relChart (Sp K) i) :=
  PSpace.isAffineOpen_relChart (Sp K) i

theorem planeChart_ufd (i : Fin 3) :
    UniqueFactorizationMonoid Γ(Sp K ⨯ PSpace (Fin 3), PSpace.relChart (Sp K) i) := by
  exact (PSpace.relChartSpecEquiv (CommRingCat.of K) i).toMulEquiv.uniqueFactorizationMonoid inferInstance

theorem planeChart_nonempty (i : Fin 3) :
    Nonempty (PSpace.relChart (Sp K) i) := by
  exact (PSpace.isIrreducible_relChart (Sp K) i).nonempty.to_subtype

theorem planeChart_boundary (i : Fin 3) :
    ∃ x : ↥(Sp K ⨯ PSpace (Fin 3)), Order.height x = 1 ∧
      closure {x} = (PSpace.relChart (Sp K) i : Set ↥(Sp K ⨯ PSpace (Fin 3)))ᶜ := by
  classical
  let : Nonempty {j : Fin 3 // j ≠ i} := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨⟨j, hj⟩⟩
  let j : (Sp K ⨯ PSpace {j : Fin 3 // j ≠ i}) ⟶ (Sp K ⨯ PSpace (Fin 3)) :=
    (PSpace.relEmb (Sp K) (Function.Embedding.subtype (· ≠ i))).hom
  have : IsClosedImmersion j := PSpace.isClosedImmersion_relEmb _ _
  let y : ↥(Sp K ⨯ PSpace {j : Fin 3 // j ≠ i}) := genericPoint _
  have hd : topologicalKrullDim ↥(Sp K ⨯ PSpace {j : Fin 3 // j ≠ i}) = 1 := by
    rw [PSpace.dim]
    simp
  have hy : Order.height y = 1 := by
    have e := Scheme.dim_eq_height (x := y) (fun z => genericPoint_specializes z)
    exact WithBot.coe_eq_coe.mp (e.symm.trans hd)
  refine ⟨j y, ?_, ?_⟩
  · rw [j.height_of_isClosedImmersion]
    exact hy
  · have e := (genericPoint_spec _).image j.continuous
    rw [Set.image_univ, j.isClosedMap.isClosed_range.closure_eq] at e
    change closure {j y} = _
    have hr : (PSpace.relChart (Sp K) i : Set ↥(Sp K ⨯ PSpace (Fin 3))) =
        (Set.range (PSpace.relChartIncl (Sp K) i).hom : Set ↥(Sp K ⨯ PSpace (Fin 3))) :=
      (PSpace.range_relChartIncl (Sp K) i).symm
    rw [hr]
    have hh : (Set.range (PSpace.relChartIncl (Sp K) i).hom :
        Set ↥(Sp K ⨯ PSpace (Fin 3))) = (Set.range j)ᶜ := PSpace.rel_hyperplane (Sp K) i
    rw [hh, compl_compl]
    exact e

end DML.Picard
