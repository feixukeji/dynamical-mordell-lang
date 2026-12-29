import PlaneOrderUniform

/-! The fixed-vertex reduction retains a strict loss at *every*
finite return, despite maximal asymptotic attraction. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open DML.Extension IsLocalRing

variable (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
include hf hd hp in
theorem strict_returns (c : GrowingChain f) {x : space K}
    (hx : x ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    {z : space K} (hz : z ∈ closure {x}) (hc : IsClosed {z})
    (hs : (⇑f) ⁻¹' {z} = {z}) (n : ℕ) (hn : 0 < n) :
    ¬ localIdeal f z n ≤ maximalIdeal ((space K).Os z)^(d^n) := by
  have hu : (⇑(morphismIterate f n)) ⁻¹' {z} = {z} := by
    ext y
    rw [mem_preimage,mem_singleton_iff,mem_singleton_iff,iterate_apply]
    have e : f z = z := hs.ge (mem_singleton _)
    simpa only [one_mul] using singleton_return f (a := 1) (x := z) e
      (fun _ h => hs.le h) n y
  have h := c.return_defect hf hd hp hx hi hz hc n hn hu
  change ¬ fibreIdeal (morphismIterate (morphismIterate f n) 1) z ≤
    maximalIdeal ((space K).Os z)^(d^n) at h
  rw [iterate_mul_hom,mul_one] at h
  exact h

theorem plane_return_obstruction {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ IsDominant g ∧ 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (exceptionalPoints g).Finite ∧
        (∀ z ∈ exceptionalPoints g, (⇑g) ⁻¹' {z} = {z}) ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
            ∀ n : ℕ, 0 < n → ¬ localIdeal g z n ≤ maximalIdeal ((space F).Os z)^(d^n)) ∧
        ((∃ l : Line F, (⇑g) ⁻¹' l.carrier = l.carrier) ∨ 3 ≤ d) ∧
        (NoInvariantLines g → ∀ z : space F, IsClosed {z} → ¬ Pencil g z d) := by
  obtain ⟨E,_,_,fg,g,d,hg,hfin,hdom,hd,hp',chain,_,he,hfix,hw,hm,hb⟩ :=
    pencil_reduction u hu bad
  have hbad : ¬ FieldDML _ g hg := fun h => hb (FieldDML.to_scheme _ _ _ h)
  refine ⟨E,inferInstance,inferInstance,fg,g,d,hg,hfin,hdom,hd,hp',chain,hb,he,hfix,hw,
    ?_,?_,?_⟩
  · intro x hx hi
    obtain ⟨z,hz,hc,hgz,hs,hmax,hnil⟩ := hm x hx hi
    exact ⟨z,hz,hc,hgz,hs,hmax,hnil,strict_returns g hg hd hp' chain hx hi hz hc hs⟩
  · by_cases h : d = 2
    · subst d
      left
      by_contra! hn
      exact hbad (quadratic_field g hg hp'
        (fun p hz => (hfix p (maximal_subset g 2 hz)).ge (mem_singleton _)) hn)
    · exact Or.inr (by omega)
  · exact fun hn _ hc hpen => hbad (preserved_pencil_field g hg hd hp' hc hpen hn)

end DML.ProjectivePlane
