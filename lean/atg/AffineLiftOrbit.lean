import RegularPolynomial
import PlanePrimeForm

/-! The complement of a totally invariant line. A bad return to a
prime curve gives a bad polynomial orbit with one target equation. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial DML.Plane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

omit [CharZero K] in
theorem normalize_point {z : space K} (hz : IsClosed {z})
    (e : Triple K ≃ₗ[K] Triple K) {a : Triple K}
    (he : ∀ v : Triple K, e v 0 = eval v (linForm a))
    (hn : z ∉ zeroSet (linForm a)) :
    ∃ w : Fin 2 → K, Represents z (e.symm (insertOne w)) := by
  obtain ⟨v,hv⟩ := represents_closed hz
  have hne : e v 0 ≠ 0 := by
    rw [he]
    exact fun hh => hn ((hv _ (linForm_homogeneous a)).mpr hh)
  let s := (e v 0)⁻¹
  let w (i : Fin 2) := s * e v i.succ
  have eq : e (s • v) = insertOne w := by
    rw [map_smul]
    funext i; fin_cases i <;> simp [insertOne,w,s,hne]
  exact ⟨w,by rw [← eq,e.symm_apply_apply]; exact hv.scale (inv_ne_zero hne)⟩

variable {f : space K ⟶ space K} (hf : f ≫ base K = base K) {d : ℕ}
    (g : PlaneForms f d) {a : Triple K} {c : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (he : g.subst (linForm a) = C c * (linForm a)^d)
include hf ha hc he

theorem affine_orbit {z : space K} (hz : IsClosed {z}) (hn : z ∉ zeroSet (linForm a)) :
    ∃ (e : Triple K ≃ₗ[K] Triple K) (P : Fin 2 → Plane.Poly K) (v : Fin 2 → K),
      RegularPolynomial P d ∧
      ∀ n : ℕ, Represents ((⇑f)^[n] z) (e.symm (insertOne ((polyAction P)^[n] v))) := by
  obtain ⟨e,P,hP,hc₀,hstep⟩ := conjugate_affine g.F g.homogeneous (forms_base_free g) ha hc he
  obtain ⟨v,hv⟩ := normalize_point hz e hc₀ hn
  refine ⟨e,P,v,hP,?_⟩
  intro n
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (polyAction P),hstep]
    exact Represents.scale (Represents.image ih g hf) (inv_ne_zero hc)

theorem affine_bad_orbit {z x : space K} (hz : IsClosed {z})
    (hn : z ∉ zeroSet (linForm a)) (hx : Order.height x = 1)
    (hb : ¬ Visits f z (closure {x})) :
    ∃ (P : Fin 2 → Plane.Poly K) (v : Fin 2 → K) (H : Plane.Poly K),
      RegularPolynomial P d ∧ ¬ Zeros P v {H} := by
  obtain ⟨e,P,v,hP,horb⟩ := affine_orbit hf g ha hc he hz hn
  obtain ⟨m,Q,_,hq,_,hcut⟩ := prime_form hx
  let H := restrictOne (aeval (conicCoord e.symm) Q)
  have eq (n : ℕ) : (⇑f)^[n] z ∈ closure {x} ↔ eval v ((⇑(aeval P))^[n] H) = 0 := by
    rw [Represents.prime (horb n) hx hq hcut,eval_poly_iterate]
    unfold H
    rw [eval_insert,eval_plane_subst]
    simp only [conicCoord_eval]
  refine ⟨P,v,H,hP,fun h => hb ?_⟩
  unfold Visits
  simp only [eq]
  simpa [Zeros] using h

end DML.ProjectivePlane
