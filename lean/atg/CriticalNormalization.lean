import FrameIndependence

/-! Normalize the residue polynomial by sending its critical
value in the transverse coordinate to 1. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open Function

def criticalOrbit (d : ℕ) (c : K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (fun x => 1+c*x^d)^[n] 0 = 0

def BoundaryFrame.coefficient (B : BoundaryFrame f l p d) : K :=
  B.σ B.a * (B.σ B.b)^(d-1) / B.σ B.u

omit [IsAlgClosed K] [CharZero K] in
theorem critical_cycle_iff (hd : 1 < d) {a b u : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) :
    zeroCycle d a b u ↔ criticalOrbit d (a*b^(d-1)/u) := by
  let c := a*b^(d-1)/u
  let Q : K → K := fun x => 1+c*x^d
  let P : K → K := fun x => (a*x+b)^d/u
  let T : K → K := fun x => (a*x+b)/b
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hb)) hu
  have hT : Semiconj T P Q := by
    intro x
    dsimp [Q,T,P,c]
    rw [div_pow,show b^d = b^(d-1)*b by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
    rw [add_comm]
  have ht : T 0 = 1 := by simp [T,hb]
  have hq : Q 0 = 1 := by simp [Q,zero_pow (by omega : d ≠ 0)]
  have hQ (x : K) : Q x = 1 ↔ x = 0 := by
    simp [Q,hc,pow_eq_zero_iff (by omega : d ≠ 0)]
  have hT' (x : K) : T x = 1 ↔ x = 0 := by simp [T,div_eq_one_iff_eq hb,ha]
  unfold zeroCycle criticalOrbit
  refine exists_congr fun n => and_congr_right fun _ => ?_
  change P^[n] 0 = 0 ↔ Q^[n] 0 = 0
  rw [← hT',hT.iterate_right,ht,← hQ (Q^[n] 0),← iterate_succ_apply' Q n 0,iterate_succ_apply,hq]

omit [IsAlgClosed K] [CharZero K] in
theorem BoundaryFrame.cycle_iff (hd : 1 < d) (B : BoundaryFrame f l p d) :
    B.periodic ↔ B.σ B.b = 0 ∨ criticalOrbit d B.coefficient := by
  by_cases hb : B.σ B.b = 0
  · exact iff_of_true ⟨1,Nat.one_pos,by simp [hb,zero_pow (by omega : d ≠ 0)]⟩ (Or.inl hb)
  rw [or_iff_right hb]
  exact critical_cycle_iff hd (B.unitA.map B.σ).ne_zero hb (B.unitU.map B.σ).ne_zero

theorem BoundaryFrame.coefficient_eq (hf : f ≫ base K = base K) (hd : 1 < d)
    (hc : IsClosed {p}) (hfix : f p = p)
    (B C : BoundaryFrame f l p d) : C.coefficient = B.coefficient := by
  obtain ⟨L,A,hL,hA,h₁,h₂,h₃⟩ := B.scaling hf hd hc hfix C
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [pow_succ,← mul_assoc] at h₁ h₂
  have hu := mul_right_cancel₀ hL (h₁.trans (mul_comm ..))
  have ha := mul_right_cancel₀ hA (h₂.trans (mul_comm ..))
  rw [BoundaryFrame.coefficient,BoundaryFrame.coefficient,Nat.succ_sub_one,
    div_eq_div_iff (C.unitU.map C.σ).ne_zero (B.unitU.map B.σ).ne_zero,← hu,← ha]
  have hb := congrArg (fun x => x^n) h₃
  rw [mul_pow,mul_pow] at hb
  linear_combination C.σ C.a * C.σ C.u * hb

end DML.ProjectivePlane
