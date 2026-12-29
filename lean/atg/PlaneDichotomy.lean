import AffineLineReduction

/-! A plane counterexample either gives a polynomial counterexample
over a finitely generated field or fails every finite chart test on
a map without invariant curves. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem line_scheme_of_polynomials {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (h : ¬ PolynomialFailure K d) :
    SchemeDML f := by
  by_contra bad
  obtain ⟨_,_,_,hP,hb⟩ := line_bad_polynomial hf hd hp l hl bad
  exact h (polynomial_failure hP hb)

theorem plane_dichotomy {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (((∃ l : Line F, (⇑g) ⁻¹' l.carrier = l.carrier) ∧ PolynomialFailure F d) ∨
          (¬ InvariantCurve g ∧ 3 ≤ d ∧
          ∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
            ∀ n : ℕ, 0 < n →
              letI := iterate_dominant g n
              (¬ localIdeal g z n ≤ maximalIdeal ((space F).Os z)^(d^n)) ∧
              IsEmpty (Parameter (morphismIterate g n)) ∧
              ∀ v : Axes F, v.Centered z → ¬ FiniteChartTest (morphismIterate g n) v (d^n))) := by
  obtain ⟨E,_,_,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,alt⟩ :=
    plane_three_cases u hu bad
  refine ⟨E,inferInstance,inferInstance,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,?_⟩
  rcases alt with ⟨l,hl⟩|hc|hr
  · obtain ⟨_,_,_,hP,hbad⟩ := line_bad_polynomial hg hd hp l hl hb
    exact Or.inl ⟨⟨l,hl⟩,polynomial_failure hP hbad⟩
  · exact (no_invariant_conic _ hd hc).elim
  · exact Or.inr hr

end DML.ProjectivePlane
