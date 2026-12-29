import PointedProjectiveAction

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem projective_line_pointed {K : Type} [Field K]
    (k : Sp K ⟶ ProjectiveLine (Sp K)) (hk : k ≫ ProjectiveLine.π _ = 𝟙 _) :
    ∃ e : ProjectiveLine (Sp K) ≅ ProjectiveLine (Sp K),
      k ≫ e.hom = ProjectiveLine.center (Sp K) 1 := by
  classical
  let S := Sp K
  let s : S.pt K := ⟨𝟙 _⟩
  let x : (PSpace.rel (Fin 2) S).pt s :=
    ⟨⟨k⟩, Scheme.pt.ext (by exact hk)⟩
  let y : (PSpace.rel (Fin 2) S).pt s :=
    ⟨⟨ProjectiveLine.center S 1⟩, Scheme.pt.ext (by exact ProjectiveLine.center_π S 1)⟩
  obtain ⟨A,hA,hi,he⟩ := projective_point_transitive x y
  have := hi
  let e : ProjectiveLine S ≅ ProjectiveLine S := asIso (PSpace.relMat A hA).hom
  refine ⟨e,?_⟩
  have hh := congrArg (fun t : (PSpace.rel (Fin 2) S).pt s => t.val.hom) he
  exact hh

end DML.ProjectivePlane
