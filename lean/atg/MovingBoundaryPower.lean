import Mathlib.RingTheory.Polynomial.UniqueFactorization
import MovingSupport
import LineRamification
import CriticalSquareFactor
import SectionForms

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical

set_option maxHeartbeats 300000 in
theorem moving_boundary_power {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K^d))
    (l m : Line K) (hl : (⇑f) ⁻¹' m.carrier = l.carrier)
    {p : space K} (hc : IsClosed {p}) {s t : (space K).Raw}
    (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (es : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (et : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier) :
    Associated (f.rawMap t p) ((s p)^d) := by
  classical
  obtain ⟨u,hu⟩ := Axes.exists_centered p hc
  obtain ⟨P,hP,hPs⟩ := section_form hu 1 s (by simpa using hs)
  obtain ⟨Q,hQ,hQt⟩ := section_form hu 1 t (by simpa using ht)
  have hP0 : P ≠ 0 := by
    intro he
    apply l.proper
    apply eq_univ_of_forall
    intro z
    apply (es z).mp
    rw [← hPs,he,map_zero]
    exact not_isUnit_zero
  have hQ0 : Q ≠ 0 := by
    intro he
    apply m.proper
    apply eq_univ_of_forall
    intro z
    apply (et z).mp
    rw [← hQt,he,map_zero]
    exact not_isUnit_zero
  have : UniqueFactorizationMonoid (Form K) := inferInstance
  have : DecompositionMonoid (Form K) := inferInstance
  have hPprime : Prime P := by
    have hir : Irreducible P := by
      apply MvPolynomial.irreducible_of_totalDegree_eq_one (hP.totalDegree hP0)
      intro a ha
      apply isUnit_iff_ne_zero.mpr
      intro ha0
      apply hP0
      ext i
      have hh := ha i
      rw [ha0, zero_dvd_iff] at hh
      simpa using hh
    exact hir.prime
  obtain ⟨g⟩ := exists_planeForms f hp
  have hG := g.subst_degree hQ
  have hG0 : g.subst Q ≠ 0 :=
    fun e => hQ0 (subst_injective f hf g (by omega) (e.trans (map_zero _).symm))
  have hGP : zeroSet (g.subst Q) ⊆ zeroSet P := by
    intro z hz
    change ¬ IsUnit (PSpace.poly (g.subst Q) z) at hz
    rw [g.pull hf hQ, Pi.mul_apply] at hz
    have ht' : ¬ IsUnit (t (f z)) := by
      intro hh
      apply hz
      exact ((g.unit.isUnit.pow _).apply z).mul
        ((f.isUnit_rawMap _ _).mpr (hQt ▸ hh))
    change ¬ IsUnit (PSpace.poly P z)
    rw [hPs]
    exact (es z).mpr (hl ▸ (show z ∈ (⇑f) ⁻¹' m.carrier from (et _).mp ht'))
  obtain ⟨c,hc'⟩ := linear_power_of_support hP hPprime d (g.subst Q)
    (by simpa using hG) hG0 hGP
  have hc0 : c ≠ 0 := by
    intro he
    apply hG0
    rw [hc',he,map_zero,zero_mul]
  have heq := g.pull hf hQ
  rw [hc', map_mul, map_pow, PSpace.poly_C, hPs, hQt, pow_one] at heq
  have heq' : (base K).spOs p c * (s p)^d = (g.unit.val p) * f.rawMap t p := by
    exact congrFun heq p
  have hu' : IsUnit ((base K).spOs p c) := (isUnit_iff_ne_zero.mpr hc0).map _
  have hv : IsUnit (g.unit.val p) := (g.unit.isUnit.apply p)
  refine ⟨hv.unit * hu'.unit⁻¹, ?_⟩
  change f.rawMap t p * (↑(hv.unit * hu'.unit⁻¹) : (space K).Os p) = (s p)^d
  rw [Units.val_mul]
  change f.rawMap t p * (↑hv.unit * ↑(hu'.unit⁻¹)) = _
  rw [← mul_assoc, mul_comm (f.rawMap t p) (↑hv.unit : (space K).Os p)]
  change (g.unit.val p * f.rawMap t p) * (↑(hu'.unit⁻¹) : (space K).Os p) = _
  rw [← heq', mul_right_comm, hu'.mul_val_inv, one_mul]

end DML.ProjectivePlane
