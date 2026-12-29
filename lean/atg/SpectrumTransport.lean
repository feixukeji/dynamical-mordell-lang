module

public import LinearIterates
public import MatrixSpectrum

/-! On nonzero eigenvalues of M the rule is multiplication by d/c.
Its sixth power is the identity, since a three by three matrix has at
most three distinct eigenvalues. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}
open scoped Matrix

variable [IsAlgClosed K] [CharZero K] {M : Mat K} {c : K}

omit [IsDominant f] in
theorem sixth_multiplier (hd : 1 < d) (hM : M^3 ≠ 0) (hc : c ≠ 0) (h : Acts M c g.F) :
    c^6 = (d:K)^6 := by
  obtain ⟨μ,hμ,x,hx,he⟩ := nonzero_eigenvalue M hM
  obtain ⟨hf,hs⟩ := eigenvalues_finite_card M
  have hn : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have eq : ((d:K)/c)^6 = 1 := by
    apply scalar_period hf hs (div_ne_zero hn hc) (μ := μ) ⟨x,hx,he⟩ hμ
    rintro a ⟨v,hv,hv'⟩
    exact ⟨_,forms_base_free g v hv,h.eigen hc g.homogeneous hv'⟩
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hc)] at eq
  exact eq.symm

omit [IsDominant f] in
theorem sixth_transport (hf : f ≫ base K = base K) (hd : 1 < d)
    (hM : M^3 ≠ 0) (hc : c ≠ 0) (h : Acts M c g.F) :
    ∃ w : PlaneForms (morphismIterate f 6) (d^6), Acts M (↑(d^6 : ℕ)) w.F := by
  obtain ⟨w,hw⟩ := Acts.iterate g hf h 6 (by decide)
  exact ⟨w,by rw [Nat.cast_pow,← sixth_multiplier hd hM hc h]; exact hw⟩

end DML.ProjectivePlane
