module

public import PlaneOrbitLift
public import PlaneDescent
public import LinearPatch

/-! Polynomial coordinates on the complement of a fully invariant
line. The lift has no base point even at infinity. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial DML.Plane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K]

def insertOne (v : Fin 2 → K) : Triple K := ![1,v 0,v 1]

def restrictOne : Form K →ₐ[K] Poly K := aeval ![1,X 0,X 1]

theorem eval_insert (v : Fin 2 → K) (p : Form K) :
    eval v (restrictOne p) = eval (insertOne v) p := by
  have h : (eval v).comp (restrictOne : Form K →ₐ[K] Poly K).toRingHom =
      eval (insertOne v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [restrictOne]
    · intro i; fin_cases i <;> simp [restrictOne,insertOne]
  exact DFunLike.congr_fun h p

theorem degree_restrictOne (p : Form K) : (restrictOne p).totalDegree ≤ p.totalDegree := by
  have h (i : Fin 3) : (![1,X 0,X 1] i : Poly K).totalDegree ≤ 1 := by
    fin_cases i <;> simp
  rw [restrictOne,aeval_eq_bind₁]
  simpa using totalDegree_bind₁_le h p

def affinePart (G : Fin 3 → Form K) (i : Fin 2) : Poly K := restrictOne (G i.succ)

def polyAction (P : Fin 2 → Poly K) (v : Fin 2 → K) (i : Fin 2) : K := eval v (P i)

def RegularPolynomial (P : Fin 2 → Poly K) (d : ℕ) : Prop :=
  ∃ G : Fin 3 → Form K, P = affinePart G ∧ G 0 = X 0 ^ d ∧
    (∀ i, (G i).IsHomogeneous d) ∧ (∀ v : Triple K, v ≠ 0 → coneMap G v ≠ 0)

theorem RegularPolynomial.degree {P : Fin 2 → Poly K} {d : ℕ} (h : RegularPolynomial P d)
    (i : Fin 2) : (P i).totalDegree ≤ d := by
  obtain ⟨G,rfl,_,hh,_⟩ := h
  exact (degree_restrictOne _).trans (hh i.succ).totalDegree_le

theorem cone_affine {G : Fin 3 → Form K} {d : ℕ} (hg : G 0 = X 0 ^ d)
    (v : Fin 2 → K) : coneMap G (insertOne v) = insertOne (polyAction (affinePart G) v) := by
  funext i
  fin_cases i <;> simp [coneMap,insertOne,hg,polyAction,affinePart,eval_insert]

theorem eval_poly_iterate (P : Fin 2 → Poly K) (v : Fin 2 → K) (H : Poly K) (n : ℕ) :
    eval v ((⇑(aeval P))^[n] H) = eval ((polyAction P)^[n] v) H := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have h : (eval v).comp (aeval P : Poly K →ₐ[K] Poly K).toRingHom =
        eval (polyAction P v) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [polyAction]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply (polyAction P)]
    exact (DFunLike.congr_fun h _).trans (ih _)

variable [IsAlgClosed K]

theorem conjugate_affine {d : ℕ} (F : Fin 3 → Form K)
    (hh : ∀ i, (F i).IsHomogeneous d)
    (hb : ∀ v : Triple K, v ≠ 0 → coneMap F v ≠ 0)
    {a : Triple K} {c : K} (ha : a ≠ 0) (hc : c ≠ 0)
    (he : aeval F (linForm a) = C c * (linForm a)^d) :
    ∃ (e : Triple K ≃ₗ[K] Triple K) (P : Fin 2 → Poly K),
      RegularPolynomial P d ∧
      (∀ v : Triple K, e v 0 = eval v (linForm a)) ∧
      ∀ v : Fin 2 → K, e.symm (insertOne (polyAction P v)) =
        c⁻¹ • coneMap F (e.symm (insertOne v)) := by
  obtain ⟨e,heq⟩ := linear_patch a ha
  obtain ⟨G,hG,hfree,hg⟩ := transport_forms e F hh hb
  let R (i) := C c⁻¹ * G i
  have hr (v : Triple K) : coneMap R v = c⁻¹ • e (coneMap F (e.symm v)) := by
    rw [show coneMap F (e.symm v) = (fun j => eval (e.symm v) (F j)) from rfl,← hg v]
    funext i; simp [R,coneMap]
  have h0 : R 0 = X 0 ^ d := by
    apply MvPolynomial.funext
    intro v
    have eq := congrArg (eval (e.symm v)) he
    rw [eval_plane_subst,map_mul,eval_C,map_pow,← heq (e.symm v),e.apply_symm_apply] at eq
    change coneMap R v 0 = _
    rw [hr,Pi.smul_apply,smul_eq_mul,heq]
    change c⁻¹ * eval (fun j => eval (e.symm v) (F j)) (linForm a) = _
    rw [eq,inv_mul_cancel_left₀ hc,map_pow,eval_X]
  refine ⟨e,affinePart R,⟨R,rfl,h0,fun i => (hG i).C_mul _,?_⟩,heq,?_⟩
  · intro v hv
    rw [hr]
    exact smul_ne_zero (inv_ne_zero hc) (by unfold coneMap; rw [← hg]; exact hfree v hv)
  intro v
  rw [← cone_affine h0,hr,map_smul,e.symm_apply_apply]

end DML.ProjectivePlane
