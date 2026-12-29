import NormalizedTransport
import SpectralPower

/-! The linear branch gives a totally invariant curve. Hence a
preserved rational parameter forces a pencil of lines whenever
totally invariant curves are excluded. Identify its vertex by the
singleton fibre, independently of how the parameter was chosen. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open DML.Graph
variable [IsAlgClosed K] [CharZero K] {f : space K ⟶ space K}
    [IsDominant f] {d : ℕ} {g : PlaneForms f d}
    (hf : f ≫ base K = base K) (hd : 1 < d)

include hf hd

theorem linear_invariant (h : LinearDirection g) : InvariantCurve f := by
  obtain ⟨M,_,_,_,_,_,hs,w,hw⟩ := normalized_transport hf hd (matrix_of_linear h)
  have := iterate_dominant f 6
  exact invariantCurve_of_iterate f 6 (by decide)
    (spectral_invariant w (iterate_over f _ hf 6) (pow_pos (by omega) 6) hs hw)

variable [IsFinite f] (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hn : ¬ InvariantCurve f)
include hp hn

theorem pencil_of_preserved (T : Preserved g) :
    ∃ q : space K, IsClosed {q} ∧ Pencil f q d :=
  (preserved_directions g hf hd hp T).resolve_right fun h => hn (linear_invariant hf hd h)

variable {p : space K} {u : Axes K} (hc : u.Centered p)
    (hfix : f p = p) (hv : EigenInput f u d)
include hc hfix hv

theorem eigen_pencil : ∃ q : space K, IsClosed {q} ∧ Pencil f q d := by
  obtain ⟨G⟩ := forms_of_polarization hc f hp
  obtain ⟨T⟩ := preserved_of_eigen G hf hc hfix hd hp hv hn
  exact pencil_of_preserved hf hd hp hn T

omit hfix in
theorem eigen_pencil_at (hcl : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p}) : Pencil f p d := by
  have he : f p = p := hs.ge (mem_singleton _)
  obtain ⟨q,hq,h⟩ := eigen_pencil hf hd hp hn hc he hv
  obtain ⟨B⟩ := pencil_dynamics hq h hf (by omega) hp
  have eq : p = q := (pencil_exceptional B h hf hd hp (no_lines_of_no_curve f hn)).le
    (show p ∈ exceptionalPoints f from ⟨hcl,1,Nat.one_pos,he,fun _ hz => hs.le hz⟩)
  exact eq.symm ▸ h

theorem eigen_field : FieldDML (base K) f hf := by
  obtain ⟨q,hq,h⟩ := eigen_pencil hf hd hp hn hc hfix hv
  exact preserved_pencil_field f hf hd hp hq h (no_lines_of_no_curve f hn)

theorem eigen_exclusion {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x)) : ¬ GrowingChain f := by
  obtain ⟨q,hq,h⟩ := eigen_pencil hf hd hp hn hc hfix hv
  exact exclude_preserved_pencil hf hd hp hq h (no_lines_of_no_curve f hn) hx hi

end DML.ProjectivePlane
