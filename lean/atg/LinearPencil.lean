module

public import LineParam
public import ProjectiveLineDegree
public import FullZero
public import AttractionGrowth

/-! A plane line is the image of a split linear inclusion of the two
homogeneous coordinates. Its hyperplane bundle has degree one. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

abbrev source (K : Type) [Field K] := Sp K ⨯ PSpace (Fin 2)
abbrev lineBase (K : Type) [Field K] : source K ⟶ Sp K := prod.fst

structure Line (K : Type) [Field K] where
  A : Matrix (Fin 3) (Fin 2) Γ(Sp K, ⊤)
  inj : PSpace.MatInj A

namespace Line
variable {K : Type} [Field K]

abbrev incl (l : Line K) : source K ⟶ space K := (PSpace.relMat l.A l.inj).hom

def carrier (l : Line K) : Set (space K) := range (incl l)

theorem over (l : Line K) : l.incl ≫ base K = lineBase K := (PSpace.relMat l.A l.inj).over

theorem closed_immersion (l : Line K) : IsClosedImmersion l.incl :=
  PSpace.isClosedImmersion_relMat l.A l.inj

theorem closed (l : Line K) : IsClosed l.carrier := by
  have := l.closed_immersion
  exact l.incl.isClosedMap.isClosed_range

theorem pull (l : Line K) :
    (l.incl.lineMap (hyperplane K)).Isomorphic (PSpace.relO1 (Sp K) (Fin 2)) :=
  relMat_hyperplane l.A l.inj

theorem integral_source (K : Type) [Field K] : AlgebraicGeometry.IsIntegral (source K) := by
  have := Smooth.isReduced (lineBase K)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem source_dim (K : Type) [Field K] : topologicalKrullDim (source K) = 1 := by
  rw [source,PSpace.dim]; simp

theorem source_smooth (K : Type) [Field K] : SmoothN (lineBase K) 1 :=
  ⟨inferInstance,fun z => by rw [lineBase,PSpace.rdim_fst]; simp⟩

theorem second_point (z : source K) (hz : IsClosed {z}) :
    ∃ w : source K, w ≠ z ∧ IsClosed {w} := by
  have := integral_source K
  have := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have hn : (genericPoint (source K)) ≠ z := by
    intro h
    have e := Scheme.dim_eq_height (x := genericPoint (source K))
      (fun y => genericPoint_specializes y)
    rw [source_dim,h,height_zero_of_closed hz,WithBot.coe_zero] at e
    exact one_ne_zero e
  obtain ⟨w,hw,hc⟩ := nonempty_inter_closedPoints
    (show ({z}ᶜ : Set (source K)).Nonempty from ⟨_,hn⟩) hz.isOpen_compl.isLocallyClosed
  exact ⟨w,hw,hc⟩

theorem second_image (l : Line K) {p : space K} (hp : IsClosed {p}) (h : p ∈ l.carrier) :
    ∃ w : space K, w ∈ l.carrier ∧ w ≠ p ∧ IsClosed {w} := by
  have := l.closed_immersion
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,hw,hc⟩ := second_point z (IntegralFibers.reflects_closed l.incl z hp)
  exact ⟨l.incl w,mem_range_self _,fun e => hw (l.incl.isEmbedding.injective e),by simpa using l.incl.isClosedMap _ hc⟩

variable [IsAlgClosed K]

theorem through {p q : space K} (hp : IsClosed {p}) (hq : IsClosed {q}) (hne : p ≠ q) :
    ∃ l : Line K, p ∈ l.carrier ∧ q ∈ l.carrier := by
  obtain ⟨A,hA,h₁,h₂⟩ := exists_line_through p q hp hq hne
  exact ⟨⟨A,hA⟩,h₁,h₂⟩

theorem degree_one [CharZero K] (l : Line K) : degree (l.incl.lineMap (hyperplane K)) = 1 := by
  have := integral_source K
  exact (degree_congr (lineBase K) (source_dim K) l.pull).trans (degree_relO1_line K)

end Line
end DML.ProjectivePlane
