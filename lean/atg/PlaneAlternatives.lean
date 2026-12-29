import ReturningLines
import PlaneDichotomy
import AffinePrimeChain

/-! Two remaining alternatives for the plane, separated on the
same geometric map. In the affine case the square suffices and the
prime equations retain a common iterate over a finitely generated
field. No affine DML theorem is postulated. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

def AffineChain (K : Type) [Field K] [CharZero K] (d : ℕ) : Prop :=
  ∃ (L : IntermediateField ℚ K) (_ : L.FG) (P : Fin 2 → Plane.Poly L),
    RegularPolynomial (fun i => MvPolynomial.map L.val.toRingHom (P i)) d ∧
    (∀ i, (P i).totalDegree ≤ d) ∧ ¬ CoordinateInverse (aeval P) ∧
    Plane.PrimeChain P

omit [IsAlgClosed K] in
theorem PolynomialFailure.chain {d : ℕ} (h : PolynomialFailure K d) : AffineChain K d := by
  obtain ⟨L,fg,P,v,H,hr,hd,hi,hb⟩ := h
  have hfg : (⊤ : IntermediateField ℚ L).FG := IntermediateField.fg_top_iff.mpr
    (IntermediateField.essFiniteType_iff.mpr fg)
  exact ⟨L,fg,P,hr,hd,hi,Plane.prime_chain_of_bad hfg P v H hb⟩

variable {f : space K ⟶ space K} [IsDominant f] [IsFinite f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {w : space K} (hw : w ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] w))

include hf hd hp hw hi in
theorem square_affine_chain (h : InvariantCurve f) (bad : ¬ SchemeDML f) :
    (∃ l : Line K, (⇑(morphismIterate f 2)) ⁻¹' l.carrier = l.carrier) ∧
      AffineChain K (d^2) := by
  obtain ⟨l,hl⟩ := (invariant_iff_square_line hf hd hp hw hi).mp h
  obtain ⟨_,_,_⟩ := wandering_return hf hw hi 2 (by decide)
  have := iterate_dominant f 2
  obtain ⟨_,_,_,hP,hb⟩ := line_bad_polynomial (iterate_over f _ hf 2)
    (one_lt_pow₀ hd (by decide : (2:ℕ) ≠ 0)) (polarized_iterate f hp 2)
    l hl (failure_power f bad (by decide))
  exact ⟨⟨l,hl⟩,(polynomial_failure hP hb).chain⟩

include hf hd hp hw hi in
theorem chart_without_lines (hn : NoInvariantLines f)
    {n : ℕ} (h : 0 < n) {p : space K} {u : Axes K} (hc : u.Centered p)
    (hcl : IsClosed {p}) (hfix : morphismIterate f n p = p)
    (ht : letI := iterate_dominant f n
          FiniteChartTest (morphismIterate f n) u (d^n)) : FieldDML (base K) f hf :=
  chart_return_field hf hd hp ((no_curve_iff_no_lines hf hd hp hw hi).mpr hn) h hc hcl hfix ht

theorem plane_alternatives {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (((∃ l : Line F, (⇑(morphismIterate g 2)) ⁻¹' l.carrier = l.carrier) ∧
          AffineChain F (d^2)) ∨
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
    plane_chart_obstruction u hu bad
  refine ⟨E,inferInstance,inferInstance,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,?_⟩
  by_cases h : InvariantCurve g
  · obtain ⟨w,hw,hi⟩ := hw
    exact Or.inl (square_affine_chain hg hd hp hw hi h hb)
  exact Or.inr ⟨no_lines_of_no_curve g h,h,alt.resolve_left h⟩

end DML.ProjectivePlane
