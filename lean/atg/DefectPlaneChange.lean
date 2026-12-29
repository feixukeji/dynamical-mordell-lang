module

public import DefectChange
public import PlaneTower

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Extension

theorem plane_defect_change {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [IsAlgClosed F] (e : Sp F ⟶ Sp K)
    (f : space K ⟶ space K) [IsFinite f] (g : space F ⟶ space F)
    (he : g ≫ prod.map e (𝟙 (PSpace (Fin 3))) = prod.map e (𝟙 _) ≫ f)
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    OrderDefect g d ↔ OrderDefect f d := by
  have := integral K
  have : Smooth (base K) := inferInstanceAs (Smooth (prod.fst : space K ⟶ Sp K))
  have : IsProjective (base K) := inferInstanceAs (IsProjective
    (prod.fst : space K ⟶ Sp K))
  obtain ⟨y,hy,_⟩ := DML.Picard.planeChart_boundary K 0
  exact orderDefect_change (base K) (base F) _ e (plane_square e) f g he
    (surface K) hf hg (ample K) hd hp y hy

end DML.ProjectivePlane
