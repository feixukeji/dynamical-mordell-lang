import JacobianChain
import PostcriticalField

/-! A surface counterexample forces a critical prime with dense
forward images. In the finite case it is a wandering curve; the
polarized case supplies the late primes needed for ordered covers. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Order Filter TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π] (hd : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π)

include hd

theorem dense_prime (bad : ¬ FieldDML π f hf) :
    ∃ x ∈ primes f, hull f (f x) = univ := by
  have := qp_noetherian π
  have : QuasiCompact π := IsQuasiProjective.quasiCompact
  have : IsDominant f := of_not_not fun hn => bad (nondominant_field_dml π hd.le f hf hn)
  obtain ⟨z,hz,hfull⟩ := dense_critical_value f
    (fun hc => bad (postcritical_field_dml π hd.le f hf hc))
  obtain ⟨x,hx,h1,hc⟩ := critical_prime π hd f hf z hz
  refine ⟨x,⟨h1,hc⟩,eq_univ_of_univ_subset ?_⟩
  rw [← hfull]
  apply hull_subset isClosed_closure
  intro n
  exact ((hx.map f.continuous).map (f.continuous.iterate n)).mem_closed
    isClosed_closure (in_hull f (f x) n)

theorem finite_branch_dml [IsFinite f]
    (hc : ∀ x ∈ primes f, ∃ m n : ℕ, m < n ∧ (⇑f)^[m] x = (⇑f)^[n] x) :
    FieldDML π f hf := by
  by_contra bad
  obtain ⟨x,hx,hfull⟩ := dense_prime π hd f hf bad
  obtain ⟨m,n,hm,he⟩ := hc x hx
  exact hm.ne (wandering π hd f x hx.1 hfull he)

omit [IsQuasiProjective π] in
theorem projective_branch_dml [GeometricallyIntegral π] [IsProjective π]
    (hc : ∀ x ∈ primes f, ∃ m n : ℕ, m < n ∧ (⇑f)^[m] x = (⇑f)^[n] x) :
    FieldDML π f hf := by
  have := IsProjective.isQuasiProjective π
  have : QuasiCompact π := IsQuasiProjective.quasiCompact
  by_cases h : IsDominant f
  · have := projective_finite π hd.le f hf
    exact finite_branch_dml π hd f hf hc
  · exact nondominant_field_dml π hd.le f hf h

omit [IsQuasiProjective π] in
theorem late_from_failure [IsAlgClosed K] [IsProjective π]
    {H : X.Line} (ha : H.IsAmple) {d : ℕ}
    (hpol : numClass (f.lineMap H) = (d : ℤ) • numClass H)
    (bad : ¬ FieldDML π f hf) :
    ∃ x ∈ primes f, hull f (f x) = univ ∧
      Function.Injective (fun n : ℕ => (⇑f)^[n] x) ∧
      ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ Late f x n ∧ Few f ((⇑f)^[n] x) d := by
  have := IsProjective.isQuasiProjective π
  have : QuasiCompact π := IsQuasiProjective.quasiCompact
  have : IsDominant f := of_not_not fun hn => bad (nondominant_field_dml π hd.le f hf hn)
  have := IsProjective.isProper π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  have := qp_noetherian π
  have := finite_of_reflects_closed f (Numeric.reflects_closed π hd.le f hf)
  obtain ⟨x,hx,hfull⟩ := dense_prime π hd f hf bad
  have hi := wandering π hd f x hx.1 hfull
  exact ⟨x,hx,hfull,hi,late π f hf ha hpol hd x hx.1 hi⟩

end DML.Ramification
