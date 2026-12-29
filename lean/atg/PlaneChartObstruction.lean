import ChartReturn

/-! The remaining no-curve case in the proof of Theorem 1.5. A
counterexample would have to fail every finite chart test for every
positive return, at maximal attraction. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem plane_chart_obstruction {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (InvariantCurve g ∨ (3 ≤ d ∧
          ∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
            ∀ n : ℕ, 0 < n →
              letI := iterate_dominant g n
              (¬ localIdeal g z n ≤ maximalIdeal ((space F).Os z)^(d^n)) ∧
              IsEmpty (Parameter (morphismIterate g n)) ∧
              ∀ v : Axes F, v.Centered z → ¬ FiniteChartTest (morphismIterate g n) v (d^n))) := by
  obtain ⟨E,_,_,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,_,_,hw,hm,alt⟩ :=
    plane_eigen_obstruction u hu bad
  refine ⟨E,inferInstance,inferInstance,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,?_⟩
  by_cases hn : InvariantCurve g
  · exact Or.inl hn
  obtain ⟨hdeg,hparam⟩ := alt.resolve_left hn
  refine Or.inr ⟨hdeg,?_⟩
  intro x hx hi
  obtain ⟨z,hz,hcl,hfix,hs,hmax,h2,hdef⟩ := hm x hx hi
  refine ⟨z,hz,hcl,hfix,hs,hmax,h2,?_⟩
  intro n h
  refine ⟨hdef n h,(hparam n h).1,?_⟩
  intro v hc ht
  have hret : morphismIterate g n z = z := by rw [iterate_apply,Function.iterate_fixed hfix]
  exact hb (FieldDML.to_scheme _ _ _ (chart_return_field hg hd hp hn h hc hcl hret ht))

end DML.ProjectivePlane
