import LineKernelPower
import LineEtaleIdeal
import LengthTruncation
import CurveTrace

/-! The local degree on a totally invariant line is at most d
wherever the induced map of lines is étale. In particular there
are only finitely many points on the line where it exceeds d. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)

def lineExcess (f : space K ⟶ space K) (l : Line K) (d : ℕ) :=
  {p ∈ l.carrier | (d : ℕ∞) < localLength f p}

include hf hp hl

theorem line_etale_bound (u : source K ⟶ source K) (he : u ≫ l.incl = l.incl ≫ f)
    (z : source K) (hu : u.EtaleAt z) :
    localLength f (l.incl z) ≤ (d : ℕ∞) := by
  obtain ⟨a,ha,hpow⟩ := line_kernel_power hf hp l hl z
  exact length_truncation _ a d hpow (by rw [← ha]; exact line_etale_ideal f l u he z hu)

theorem line_excess_finite : (lineExcess f l d).Finite := by
  have := Line.integral_source K
  have := l.closed_immersion
  have hr : range (l.incl ≫ f) ⊆ range l.incl := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hl.ge (mem_range_self _)
  obtain ⟨u,hfin,hdom,hu,_⟩ := line_restriction_degree f hf hp l.incl l.incl
    l.over l.over l.pull l.pull hr
  have hbase : u ≫ lineBase K = lineBase K := by
    rw [← l.over,← Category.assoc,hu,Category.assoc,hf]
  have hfinite := finite_curve_ramification u (Line.source_smooth K) hbase
  apply (hfinite.image l.incl).subset
  rintro _ ⟨⟨z,rfl⟩,hz⟩
  exact ⟨z,fun h => hz.not_ge (line_etale_bound hf hp l hl u hu z h),rfl⟩

end DML.ProjectivePlane
