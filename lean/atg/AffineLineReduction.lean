import AffineLiftOrbit
import PolynomialBadDescent
import LinePowerForm
import ClosedPrimeFailure
import PlaneDML

/-! In the invariant-line branch it suffices to treat a regular
polynomial map on the affine plane and one polynomial target. A
putative counterexample descends to a finitely generated field. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
theorem bad_off_line {f : space K ⟶ space K} (l : Line K)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) {z : space K} {Y : Set (space K)}
    (hY : IsClosed Y) (hb : ¬ Visits f z Y) : z ∉ l.carrier := by
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  intro hz
  apply hb
  apply nondense_dml (surface K).le f.continuous _ hY
  intro hall
  have hs : MapsTo f l.carrier l.carrier := fun _ hy => hl.ge hy
  have hsub := hull_subset (f := ⇑f) (x := z) l.closed (fun n => hs.iterate n hz)
  exact l.proper (eq_univ_of_univ_subset (hall.ge.trans hsub))

theorem line_bad_polynomial {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (bad : ¬ SchemeDML f) :
    ∃ (P : Fin 2 → Plane.Poly K) (v : Fin 2 → K) (H : Plane.Poly K),
      RegularPolynomial P d ∧ ¬ Plane.Zeros P v {H} := by
  obtain ⟨z,x,hz,hx,hb⟩ := closed_prime_failure f bad
  obtain ⟨g⟩ := exists_planeForms f hp
  obtain ⟨a,c,ha,hc,he,hL⟩ := line_power_form hf hd hp l hl g
  exact affine_bad_orbit hf g ha hc he hz (by rw [hL]; exact bad_off_line l hl isClosed_closure hb)
    hx hb

def PolynomialFailure (K : Type) [Field K] [CharZero K] (d : ℕ) : Prop :=
  ∃ (L : IntermediateField ℚ K) (_ : L.FG) (P : Fin 2 → Plane.Poly L)
    (v : Fin 2 → L) (H : Plane.Poly L),
    RegularPolynomial (fun i => MvPolynomial.map L.val.toRingHom (P i)) d ∧
    (∀ i, (P i).totalDegree ≤ d) ∧ ¬ CoordinateInverse (aeval P) ∧
    ¬ Plane.Zeros P v {H}

omit [IsAlgClosed K] in
theorem polynomial_failure {P : Fin 2 → Plane.Poly K} {d : ℕ} (hp : RegularPolynomial P d)
    {v : Fin 2 → K} {H : Plane.Poly K} (hb : ¬ Plane.Zeros P v {H}) : PolynomialFailure K d := by
  obtain ⟨L,fg,Q,y,G,hQ,_,_,h⟩ := Plane.polynomial_bad_descent P v H hb
  have hfg : (⊤ : IntermediateField ℚ L).FG := IntermediateField.fg_top_iff.mpr
    (IntermediateField.essFiniteType_iff.mpr fg)
  have hP : (fun i => MvPolynomial.map L.val.toRingHom (Q i)) = P := funext hQ
  refine ⟨L,fg,Q,y,G,by rw [hP]; exact hp,?_,fun hi => h (Plane.finite_base L hfg Q hi y {G}),h⟩
  intro i
  have he := hp.degree i
  rw [← hQ] at he
  change (MvPolynomial.map L.val.toRingHom (Q i)).totalDegree ≤ d at he
  rw [totalDegree,support_map_of_injective _ L.val.injective] at he
  exact he

end DML.ProjectivePlane
