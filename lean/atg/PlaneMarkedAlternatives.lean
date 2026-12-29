import MarkedWitness

/-! Both residual cases have a singleton fibre of maximal attraction.
The invariant-line case also retains the growing marked chain on
the very same map as the wandering critical curve. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

theorem plane_marked_alternatives {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        ((∃ l : Line F, (⇑g) ⁻¹' l.carrier = l.carrier ∧ Nonempty (MarkedWitness g l d) ∧
          AffineChain F d) ∨
         (NoInvariantLines g ∧ ¬ InvariantCurve g ∧ 3 ≤ d ∧
          ∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
            ∀ n : ℕ, 0 < n →
              letI := iterate_dominant g n
              (¬ localIdeal g z n ≤ maximalIdeal ((space F).Os z)^(d^n)) ∧
              IsEmpty (Parameter (morphismIterate g n)) ∧
              ∀ v : Axes F, v.Centered z → ¬ FiniteChartTest (morphismIterate g n) v (d^n))) := by
  obtain ⟨E,_,_,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,alt⟩ :=
    plane_dichotomy u hu bad
  refine ⟨E,inferInstance,inferInstance,fg,?_⟩
  rcases alt with ⟨⟨l,hl⟩,_⟩|⟨hn,hdeg,rest⟩
  · obtain ⟨L,hL,hAlg⟩ := fg_subfield (F := AlgebraicClosure E) fg
    obtain ⟨n,hn,seq⟩ := line_chain_failure hg hd hp l hl L hL hb
    obtain ⟨w,hx,hi⟩ := hw
    obtain ⟨hfin',hw',hi'⟩ := wandering_return hg hx hi n hn
    have hdom' := iterate_dominant g n
    have hg' := iterate_over g _ hg n
    have hd' := one_lt_pow₀ hd hn.ne'
    have hp' := polarized_iterate g hp n
    have hl' := line_invariant_iterate l g hl n
    have hb' := failure_power g hb hn
    obtain ⟨_,_,_,hP,hbad⟩ := line_bad_polynomial hg' hd' hp' l hl' hb'
    exact ⟨_,_,hg',hfin',hdom',hd',hp',chain.iterate n hn,hb',⟨w,hw',hi'⟩,
      Or.inl ⟨l,hl',seq.witness hg' hd' hp' l hl',(polynomial_failure hP hbad).chain⟩⟩
  exact ⟨g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,Or.inr ⟨no_lines_of_no_curve g hn,hn,hdeg,rest⟩⟩

end DML.ProjectivePlane
