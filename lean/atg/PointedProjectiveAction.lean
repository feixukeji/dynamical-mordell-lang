import PointedLinearAlgebra

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem projective_point_transitive {K : Type} [Field K]
    (x y : (PSpace.rel (Fin 2) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K)) :
    ∃ (A : Matrix (Fin 2) (Fin 2) Γ(Sp K, ⊤)) (h : PSpace.MatInj A),
      IsIso (PSpace.relMat A h) ∧ (PSpace.relMat A h).pt x = y := by
  classical
  let S := Sp K
  let s : S.pt K := ⟨𝟙 _⟩
  obtain ⟨v,hv⟩ := PSpace.exists_rep (PSpace.relPt x)
  obtain ⟨w,hw⟩ := PSpace.exists_rep (PSpace.relPt y)
  have hv' : v ≠ 0 := by
    obtain ⟨i,hi⟩ := PSpace.Unimod.exists_isUnit hv.unimod
    exact fun h => hi.ne_zero (by rw [h]; rfl)
  have hw' : w ≠ 0 := by
    obtain ⟨i,hi⟩ := PSpace.Unimod.exists_isUnit hw.unimod
    exact fun h => hi.ne_zero (by rw [h]; rfl)
  obtain ⟨A₀,B₀,hBA,hAB,hvA⟩ := transport_two v w hv' hw'
  let c := (Sp.global (R := K)).toRingHom
  let A := A₀.map c
  let B := B₀.map c
  have hBA' : B * A = 1 := by
    dsimp [A,B]
    rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hAB' : A * B = 1 := by
    dsimp [A,B]
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hA : PSpace.MatInj A := PSpace.MatInj.of_left B hBA'
  have hB : PSpace.MatInj B := PSpace.MatInj.of_left A hAB'
  have hiso : IsIso (PSpace.relMat A hA) := by
    refine ⟨⟨PSpace.relMat B hB, ?_, ?_⟩⟩
    · rw [← PSpace.relMat_mul A hA B hB]
      simp only [hBA', PSpace.relMat_one]
    · rw [← PSpace.relMat_mul B hB A hA]
      simp only [hAB', PSpace.relMat_one]
  refine ⟨A,hA,hiso,?_⟩
  apply PSpace.relPt_injective
  have he : (A.map (⇑s.evalTop)).mulVec v = w := by
    have he' : A.map (⇑s.evalTop) = A₀ := by
      ext i j
      simp [A, c, s, S, Scheme.pt.evalTop]
    rw [he', hvA]
  exact ((he ▸ hv.relMat A hA).unique hw)

end DML.ProjectivePlane
