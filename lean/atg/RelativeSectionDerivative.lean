import RelativeCanonicalIntersection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem relative_section_derivative_at {X B : Scheme.{0}} (p : X ⟶ B)
    (h : SmoothN p 1) (x : X) (y : B) (he : p x = y)
    (v : X.Os x →+* B.Os y) (hv : v.comp (p.mapOs' x y he) = RingHom.id _) :
    ∃ t : X.Os x, v t = 0 ∧
      ∃ b : Module.Basis (Fin 1) (X.Os x) ((cotangent p).stalk x),
        b 0 = cotangent.dx p x t := by
  classical
  have := h.smooth
  obtain ⟨z,hz⟩ : ∃ z : Fin 1 → X.Os x, p.Chart x z := by
    rw [← h.rdim x]
    exact (p.smoothAt x).exists_chart
  let u := p.mapOs' x y he
  have hvu (a : B.Os y) : v (u a) = a := DFunLike.congr_fun hv a
  have hdu (a : B.Os y) : cotangent.dx p x (u a) = 0 := by
    subst y
    exact cotangent.dx_rel p x a
  let t := z 0 - u (v (z 0))
  have ht : v t = 0 := by simp only [t, map_sub, hvu, sub_self]
  refine ⟨t,ht,cotangent.basis hz,?_⟩
  rw [cotangent.basis_apply]
  simp only [t, map_sub, hdu, sub_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem section_derivative_at {X B : Scheme.{0}} (p : X ⟶ B) (h : SmoothN p 1)
    (s : B ⟶ X) (hs : s ≫ p = 𝟙 B) (y : B) :
    ∃ t : X.Os (s y), (s.mapOs y) t = 0 ∧
      ∃ b : Module.Basis (Fin 1) (X.Os (s y)) ((cotangent p).stalk (s y)),
        b 0 = cotangent.dx p (s y) t := by
  have he : p (s y) = y := congrArg (fun f : B ⟶ B => f y) hs
  apply relative_section_derivative_at p h (s y) y he (s.mapOs y)
  have hh := s.comp_mapOs' p y (s y) y rfl he
  have hi : (s ≫ p).mapOs' y y (by rw [hs]; rfl) = RingHom.id (B.Os y) := by
    have aux (f : B ⟶ B) (hf : f = 𝟙 B) (hf' : f y = y) :
        f.mapOs' y y hf' = RingHom.id (B.Os y) := by
      subst f
      change (𝟙 B : B ⟶ B).mapOs' y ((𝟙 B) y) rfl = _
      rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.id_mapOs]
    exact aux _ hs _
  exact hh.symm.trans hi

end DML.Ramification
