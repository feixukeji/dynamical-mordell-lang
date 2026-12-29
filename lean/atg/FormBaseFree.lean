module

public import PlaneForms
public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem forms_base_free {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {d : ℕ} (g : PlaneForms f d)
    (v : Fin 3 → K) (hv : v ≠ 0) : (fun i => MvPolynomial.eval v (g.F i)) ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hv' : PSpace.Unimod v := PSpace.unimod_of_isUnit (isUnit_iff_ne_zero.mpr hj)
  let w := PSpace.ofVec v hv'
  let a : Sp K ⟶ PSpace (Fin 3) := w.hom
  let u : Sp K ⟶ space K := prod.lift (𝟙 _) a
  have hco : PSpace.HasCoords a (fun j => Sp.raw (v j)) :=
    (PSpace.rep_ofVec v hv').hasCoords
  have he : Scheme.Hom.polyRaw (𝟙 (Sp K)) (fun j => Sp.raw (v j)) =
      Sp.raw.comp (MvPolynomial.eval v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Scheme.Hom.polyRaw, Scheme.Hom.spCoord]
    · intro i
      simp
  intro hzero
  obtain ⟨i,hi⟩ := g.not_base (u (show Sp K from closedPoint K))
  have hz : MvPolynomial.eval v (g.F i) = 0 := congrFun hzero i
  have hh := hco.polyRaw_eq (𝟙 (Sp K)) (g.homogeneous i)
  rw [he, RingHom.comp_apply, hz, map_zero] at hh
  have hh' : u.rawMap (PSpace.poly (g.F i)) = 0 :=
    ((hco.unit.isUnit.pow d).mul_right_eq_zero).mp hh.symm
  have hu := (u.isUnit_rawMap _ (show Sp K from closedPoint K)).mpr hi
  rw [hh'] at hu
  exact hu.ne_zero rfl

end DML.ProjectivePlane
