module

public import PuncturedPlane
public import DirectionDegree

/-! Projection data on the complement of a vertex. The pullback of
the degree-one bundle is the hyperplane bundle, so every transversal
line supplies a genuine section. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] {p : space K} {hc : IsClosed {p}}

abbrev lineBundle (K : Type) [Field K] := PSpace.relO1 (Sp K) (Fin 2)

structure Projection (hc : IsClosed {p}) where
  map : (punctured hc).toScheme ⟶ source K
  over : map ≫ lineBase K = puncturedBase hc
  pull : (map.lineMap (lineBundle K)).Isomorphic ((punctured hc).ι.lineMap (hyperplane K))
  rays : ∀ (u v : Sp K ⟶ (punctured hc).toScheme),
    u ≫ puncturedBase hc = 𝟙 _ → v ≫ puncturedBase hc = 𝟙 _ →
      (u ≫ map = v ≫ map ↔ SameRay p
        ((u ≫ (punctured hc).ι) (show Sp K from IsLocalRing.closedPoint K))
        ((v ≫ (punctured hc).ι) (show Sp K from IsLocalRing.closedPoint K)))

namespace Projection

variable (ρ : Projection hc)

theorem pull_comp {T : Scheme.{0}} (a : T ⟶ (punctured hc).toScheme) :
    ((a ≫ ρ.map).lineMap (lineBundle K)).Isomorphic
      ((a ≫ (punctured hc).ι).lineMap (hyperplane K)) := by
  rw [Scheme.Hom.comp_lineMap,Scheme.Hom.comp_lineMap]
  exact ρ.pull.pull a

variable [IsAlgClosed K] [CharZero K]

theorem transversal_iso (l : Line K) (a : source K ⟶ (punctured hc).toScheme)
    (he : a ≫ (punctured hc).ι = l.incl) : IsIso (a ≫ ρ.map) := by
  have := Line.integral_source K
  have hv := ρ.pull_comp a
  rw [he] at hv
  apply direction_iso
  · rw [Category.assoc,ρ.over,puncturedBase,← Category.assoc,he,l.over]
  · exact (degree_congr (lineBase K) (Line.source_dim K) hv).trans l.degree_one

theorem transversal :
    ∃ σ : source K ⟶ (punctured hc).toScheme,
      σ ≫ ρ.map = 𝟙 _ ∧ σ ≫ puncturedBase hc = lineBase K := by
  obtain ⟨l,hl⟩ := exists_line_avoiding p
  obtain ⟨a,he,_⟩ := transverse_lift hc l hl
  have := ρ.transversal_iso l a he
  let σ := inv (a ≫ ρ.map) ≫ a
  have hs : σ ≫ ρ.map = 𝟙 _ := by unfold σ; rw [Category.assoc,IsIso.inv_hom_id]
  exact ⟨σ,hs,by rw [← ρ.over,← Category.assoc,hs,Category.id_comp]⟩

end Projection
end DML.ProjectivePlane
