import InvariantLowDegree

/-! A failure of Theorem 1.5 over an arbitrary extension can be
witnessed on a plane over the algebraic closure of a finitely
generated field. In the first two cases we replace the witness by
a positive iterate so the line or irreducible conic is fixed. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem plane_three_cases {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        ((∃ l : Line F, (⇑g) ⁻¹' l.carrier = l.carrier) ∨ InvariantConic g d ∨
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
    plane_chart_obstruction u hu bad
  refine ⟨E,inferInstance,inferInstance,fg,?_⟩
  by_cases h : InvariantCurve g
  · obtain ⟨y,hy,hi⟩ := hw
    obtain ⟨n,hn,hcases⟩ := invariant_low_degree hg hd hp hy hi h
    have := integral (AlgebraicClosure E)
    have hdim := rank_two (base (AlgebraicClosure E)) (surface (AlgebraicClosure E))
    have : Flat g := g.flat_of_smooth_lqf (base _) (base _) (fun z => by rw [hdim.rdim,hdim.rdim])
    have hcrit : y ∈ primes (morphismIterate g n) :=
      ⟨hy.1,critical_iterate hdim hg hy.2 hn⟩
    have inj : Function.Injective (fun k : ℕ => (⇑(morphismIterate g n))^[k] y) := by
      have e (k : ℕ) : (⇑(morphismIterate g n))^[k] y = (⇑g)^[n*k] y := by
        rw [← iterate_apply,iterate_mul_hom,iterate_apply]
      exact fun i j hh => Nat.eq_of_mul_eq_mul_left hn (hi ((e i).symm.trans (hh.trans (e j))))
    exact ⟨_,d^n,iterate_over g _ hg n,(finite_flat_iterate g n).1,iterate_dominant g n,
      one_lt_pow₀ hd hn.ne',polarized_iterate g hp n,chain.iterate n hn,failure_power g hb hn,
      ⟨y,hcrit,inj⟩,hcases.imp_right Or.inl⟩
  exact ⟨g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,Or.inr (Or.inr ⟨h,alt.resolve_left h⟩)⟩

end DML.ProjectivePlane
