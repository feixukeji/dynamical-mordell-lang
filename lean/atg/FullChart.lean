import FiniteChartTest
import EigenObstruction

/-! In the absence of invariant curves, a successful chart test over
a totally invariant point already forces full order at the original
point, without any changes of coordinates. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K}
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ}

theorem chart_of_full (hc : u.Centered p) (hcl : IsClosed {p}) (hfix : f p = p)
    (h : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d) : ChartTest f u d := by
  have path : ChartPath K (u.coords 0) (u.coords 1) (u.coords 0) (u.coords 1) := .start
  obtain ⟨W,E⟩ := exists_chart_divisor path
  obtain ⟨V,_,_,he,hm,_⟩ := centred_cost hc hcl E path
  obtain ⟨z,hz,hmz⟩ := Axes.stalk_coordinates hc
  have hle : (maximalIdeal ((space K).Os p)).map (fixedStalk f hfix) ≤ V.cut d := by
    rw [fixedStalk_ideal]
    change DML.Extension.fibreIdeal (morphismIterate f 1) p ≤ _ at h
    rw [show morphismIterate f 1 = f by simp [morphismIterate]] at h
    exact h.trans ((Ideal.pow_right_mono hm d).trans (V.pow_le_cut d))
  have hi (i) : ↑(d:ℤ) ≤ W (f.mapFn (u.coords i)) := by
    have hmem := hle (Ideal.mem_map_of_mem (fixedStalk f hfix) (hmz i))
    rw [V.mem_cut,he,fixedStalk_toFn,hz] at hmem
    exact hmem
  exact ⟨W,_,_,E,path,hi 0,hi 1⟩

variable [IsFinite f] (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hn : ¬ InvariantCurve f)
    (hc : u.Centered p) (hcl : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})

include hf hd hp hn hc hcl hs

theorem finite_test_iff_pencil : FiniteChartTest f u d ↔ Pencil f p d := by
  have he : f p = p := hs.ge (mem_singleton _)
  constructor
  · intro h
    exact eigen_pencil_at hf hd hp hn hc
      ((eigen_iff_finite_test hf hd hp hc hcl he).mpr h) hcl hs
  intro h
  exact chart_test_iff.mp (chart_of_full hc hcl he ((pencil_iff_full f hf hd hp hcl).mp h).2)

theorem finite_test_iff_full : FiniteChartTest f u d ↔
    localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d := by
  rw [finite_test_iff_pencil hf hd hp hn hc hcl hs,pencil_iff_full f hf hd hp hcl,
    and_iff_right hs]

omit hs in
theorem finite_test_field (hfix : f p = p) (h : FiniteChartTest f u d) :
    FieldDML (base K) f hf :=
  eigen_field hf hd hp hn hc hfix ((eigen_iff_finite_test hf hd hp hc hcl hfix).mpr h)

end DML.ProjectivePlane
