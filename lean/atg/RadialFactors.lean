module

public import PencilFrame
public import PrimeSupport

/-! Factor a pulled-back equation in the stalk at the vertex.
Its prime divisors correspond to generizations of the vertex, and
the set-theoretic pencil calculation puts each on a source line. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
open IsLocalRing

variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hc : IsClosed {p}) (h : Pencil f p d) (hfix : f p = p)

namespace PencilFrame

variable (u : PencilFrame p)

omit [IsFinite f] [IsDominant f] [IsAlgClosed K] [CharZero K] in
theorem pull_form (hf : f ≫ base K = base K) (c : K) :
    germ f p hfix u.X + (base K).spOs p c * germ f p hfix u.Y =
      germ f p hfix (u.form 1 c p) := by
  rw [u.at_vertex,map_one,one_mul,map_add,map_mul,germ_base f hf]

include hc h

theorem pull_direction {α β : K} (hne : α ≠ 0 ∨ β ≠ 0)
    {x : space K} (hx : p ∈ closure {x})
    (hm : germ f p hfix (u.form α β p) ∈ P x p hx) :
    ∃ l : Line K, p ∈ l.carrier ∧ x ∈ l.carrier := by
  obtain ⟨m,hm',he⟩ := u.line hne
  apply radial_preimage hc h m hm' x
  apply (he _).mp
  rw [germ_on_raw] at hm
  exact mt (f.isUnit_rawMap _ _).mpr ((section_mem_P hx ((u.reg _ _).pull f)).mp hm)

theorem radial_factor {D : (space K).Os p → (space K).Os p}
    (r : Radial ((base K).spOs p) u.X u.Y D) (c : K)
    (q : (space K).Os p) (hq : Prime q) (hdiv : q ∣ germ f p hfix (u.form 1 c p)) :
    ∃ w, D w = w ∧ w ∉ maximalIdeal ((space K).Os p)^2 ∧ q ∣ w := by
  have := integral K
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  obtain ⟨x,hx,he⟩ := prime_support (Ideal.span {q})
  have hm := Ideal.mem_span_singleton.mpr hdiv
  rw [he] at hm
  obtain ⟨l,hl,hl'⟩ := u.pull_direction hc h hfix (Or.inl one_ne_zero) hx hm
  obtain ⟨α,β,hne,heq⟩ := radial_line_equation hc u.a u.b u.vanish u.independent l hl
  refine ⟨u.form α β p,?_,u.simple hc hne,?_⟩
  · rw [u.at_vertex]
    exact r.linear _ _
  · rw [← Ideal.mem_span_singleton,he]
    exact (section_mem_P hx (u.reg _ _)).mpr ((heq x).mpr hl')

end PencilFrame

end DML.ProjectivePlane
