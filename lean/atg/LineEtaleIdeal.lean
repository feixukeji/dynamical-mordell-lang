module
public import LineFibre
public import CriticalProjection

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory IsLocalRing
open DML.Extension

theorem line_etale_ideal {K : Type} [Field K]
    (f : space K ⟶ space K) (l : Line K) (u : source K ⟶ source K)
    (he : u ≫ l.incl = l.incl ≫ f) (z : source K) (hu : u.EtaleAt z) :
    DML.Extension.fibreIdeal f (l.incl z) ⊔ RingHom.ker (l.incl.mapOs z) =
      IsLocalRing.maximalIdeal ((space K).Os (l.incl z)) := by
  classical
  have := l.closed_immersion
  have hsur (w : source K) : Function.Surjective (l.incl.mapOs w) :=
    l.incl.stalkMap_surjective w
  have hl (w : source K) : fibreIdeal l.incl w = maximalIdeal ((source K).Os w) :=
    map_maximalIdeal_of_surjective _ (hsur w)
  have heq : (fibreIdeal f (l.incl z)).map (l.incl.mapOs z) =
      maximalIdeal ((source K).Os z) := by
    rw [← fibre_comp, ← he, fibre_comp, hl]
    exact hu.map_maximalIdeal
  rw [← Ideal.comap_map_of_surjective' _ (hsur z), heq]
  exact maximalIdeal_comap _

end DML.ProjectivePlane
