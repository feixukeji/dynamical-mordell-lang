module
public import CenteredAxes
public import ProjectionForms

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

def linForm {K : Type} [Field K] (a : Fin 3 → K) : Form K :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i

theorem linForm_homogeneous {K : Type} [Field K] (a : Fin 3 → K) :
    (linForm a).IsHomogeneous 1 := by
  classical
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    MvPolynomial.isHomogeneous_C_mul_X _ _

theorem poly_linForm {K : Type} [Field K] (a : Fin 3 → K) :
    PSpace.poly (linForm a) = linearSection a := by
  classical
  simp [linForm, linearSection, DML.Equations.combination, base]

set_option backward.isDefEq.respectTransparency false in
theorem exists_center_of_vector {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ p : space K, IsClosed {p} ∧ ∀ a : Fin 3 → K,
      (¬ IsUnit (linearSection a p) ↔ ∑ i, a i * v i = 0) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have hv' : PSpace.Unimod v := PSpace.unimod_of_isUnit (i := i) (isUnit_iff_ne_zero.mpr hi)
  let w := PSpace.relPtLift (Sp.pt (RingHom.id K)) (PSpace.ofVec v hv')
  let u : (space K).pt K := w.val
  have hu : u.hom ≫ base K = 𝟙 _ := by
    have hh := congrArg Scheme.pt.hom w.property
    change u.hom ≫ base K = Sp.map (RingHom.id K) at hh
    simpa using hh
  let p := u.support
  have hp : IsClosed {p} := by
    have : IsClosedImmersion u.hom := isClosedImmersion_of_comp_eq_id (base K) u.hom hu
    have hh := u.hom.isClosedEmbedding.isClosed_range
    have he : Set.range (⇑u.hom) = {p} := by
      ext z
      constructor
      · rintro ⟨t,rfl⟩
        exact congrArg u.hom (Subsingleton.elim t (IsLocalRing.closedPoint K))
      · intro hz
        exact ⟨IsLocalRing.closedPoint K, (Set.mem_singleton_iff.mp hz).symm⟩
    rwa [he] at hh
  have h₁ : PSpace.Rep (PSpace.relPt w) v := by
    simpa [w] using PSpace.rep_ofVec v hv'
  have h₂ : PSpace.Rep (PSpace.relPt w) (fun j => u.eval (PSpace.relX (Sp K) j)) :=
    (PSpace.hasCoords_relX (Sp K)).rep u
  obtain ⟨c,hc⟩ := h₁.exists_unit_smul h₂
  refine ⟨p,hp,?_⟩
  intro a
  have he := DML.Equations.evaluate (base K) (PSpace.relX (Sp K)) a u hu
  have he' : u.eval (linearSection a) = (c : K) * ∑ j, a j * v j := by
    change u.eval (DML.Equations.combination _ _ _) = _
    rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj := congrFun hc j
    change (c : K) * v j = u.eval (PSpace.relX (Sp K) j) at hj
    rw [← hj]
    ring
  change ¬ IsUnit (linearSection a u.support) ↔ _
  rw [← mem_nonunits_iff]
  change linearSection a u.support ∈ maximalIdeal ((space K).Os u.support) ↔ _
  rw [← Scheme.pt.eval_eq_zero_iff u, he', mul_eq_zero]
  simp

end DML.ProjectivePlane
