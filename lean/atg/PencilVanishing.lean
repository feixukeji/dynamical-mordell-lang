module

public import LinearPencil
public import CriticalProjection

/-! A hyperplane through a point of full first attraction pulls back to
a section of order at least d on each line through the point. A second
zero forces the restriction to vanish identically. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K^d))

include hp in
theorem line_image_degree (l : Line K) :
    degree ((l.incl ≫ f).lineMap (hyperplane K)) = (d : ℤ) := by
  have := Line.integral_source K
  rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,
    degree_congr (lineBase K) (Line.source_dim K) (hp.pull l.incl),map_pow,
    Numeric.power_degree (lineBase K) (Line.source_dim K),l.degree_one,mul_one]

omit [IsAlgClosed K] [CharZero K] in
theorem line_order (l : Line K) (z : source K)
    (ho : localIdeal f (l.incl z) 1 ≤ maximalIdeal ((space K).Os (l.incl z))^d)
    {s : (space K).Raw} (hs : ¬ IsUnit (s (f (l.incl z)))) :
    (l.incl ≫ f).rawMap s z ∈ maximalIdeal ((source K).Os z)^d := by
  have hm : f.rawMap s (l.incl z) ∈ maximalIdeal ((space K).Os (l.incl z))^d := by
    have he : morphismIterate f 1 = f := by simp [morphismIterate]
    change DML.Extension.fibreIdeal (morphismIterate f 1) (l.incl z) ≤ _ at ho
    rw [he] at ho
    rw [Scheme.Hom.rawMap_apply]
    exact ho (Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr hs))
  rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,Scheme.Hom.rawMap_apply l.incl]
  have hn := Ideal.mem_map_of_mem (l.incl.mapOs z) hm
  rw [Ideal.map_pow] at hn
  exact Ideal.pow_right_mono (map_maximalIdeal_le _) _ hn

include hp in
theorem line_vanishing (l : Line K) {z w : source K}
    (hz : IsClosed {z}) (hne : w ≠ z)
    (ho : localIdeal f (l.incl z) 1 ≤ maximalIdeal ((space K).Os (l.incl z))^d)
    {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (h₁ : ¬ IsUnit (s (f (l.incl z)))) (h₂ : ¬ IsUnit (s (f (l.incl w)))) :
    (l.incl ≫ f).rawMap s = 0 := by
  have := Line.integral_source K
  exact section_zero_of_order_and_nonunit (lineBase K) (Line.source_smooth K) _ d
    (line_image_degree f hp l) (hs.pull _) hz hne (line_order f l z ho h₁)
    (fun h => h₂ (((l.incl ≫ f).isUnit_rawMap s w).mp h))

end DML.ProjectivePlane
