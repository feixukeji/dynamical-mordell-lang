import PencilIterates
import PlaneReturnObstruction

/-! The plane reduction with the two remaining alternatives. In the
absence of an invariant curve, *all* positive iterates lack a stable
rational parameter and the two valuation inputs at every fixed point. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem plane_eigen_obstruction {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (exceptionalPoints g).Finite ∧
        (∀ z ∈ exceptionalPoints g, (⇑g) ⁻¹' {z} = {z}) ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
            ∀ n : ℕ, 0 < n → ¬ localIdeal g z n ≤ maximalIdeal ((space F).Os z)^(d^n)) ∧
        (InvariantCurve g ∨ (3 ≤ d ∧ ∀ n : ℕ, 0 < n →
          letI := iterate_dominant g n
          IsEmpty (Parameter (morphismIterate g n)) ∧
          ∀ (z : space F) (v : Axes F), v.Centered z → morphismIterate g n z = z →
            ¬ EigenInput (morphismIterate g n) v (d^n))) := by
  obtain ⟨E,_,_,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,he,hfix,hw,hm,hdeg,_⟩ :=
    plane_return_obstruction u hu bad
  refine ⟨E,inferInstance,inferInstance,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,he,hfix,hw,hm,?_⟩
  by_cases hn : InvariantCurve g
  · exact Or.inl hn
  right
  refine ⟨hdeg.resolve_left ?_,fun n h => ⟨no_parameter_iterate hg hd hp hn hb n h,
    fun _ _ hc hfix' => no_eigen_iterate hg hd hp hn hb n h hc hfix'⟩⟩
  rintro ⟨l,hl⟩
  exact no_lines_of_no_curve g hn {l} (finite_singleton l) (singleton_nonempty _) (by simpa)

end DML.ProjectivePlane
