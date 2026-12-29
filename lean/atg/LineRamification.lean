import LinePowerForm
import StablePlaces

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

theorem line_pull_power {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) :
    ∃ (s : (space K).Raw) (u : (space K).Rawˣ), (hyperplane K).Reg s ∧
      (∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) ∧ f.rawMap s = u.val * s^d := by
  classical
  obtain ⟨g⟩ := exists_planeForms f hp
  obtain ⟨a,c,ha,hc,he,hs⟩ := line_power_form hf hd hp l hl g
  let s := PSpace.poly (linForm a)
  let w := ((isUnit_iff_ne_zero.mpr hc).map (base K).spCoord).unit
  have hw : w.val = (base K).spCoord c := rfl
  have he' : g.unit.val * f.rawMap s = w.val * s^d := by
    have hh := congrArg (fun p : Form K => PSpace.poly p) he
    rw [g.pull hf (linForm_homogeneous a), pow_one, map_mul, map_pow,
      PSpace.poly_C] at hh
    exact hh
  refine ⟨s,g.unit⁻¹ * w,?_,?_,?_⟩
  · simpa [s,hyperplane] using PSpace.reg_poly (linForm_homogeneous a)
  · intro z
    exact Set.ext_iff.mp hs z
  · change f.rawMap s = (↑(g.unit⁻¹ * w) : (space K).Raw) * s^d
    rw [Units.val_mul, mul_assoc, ← he']
    simp

end DML.ProjectivePlane
