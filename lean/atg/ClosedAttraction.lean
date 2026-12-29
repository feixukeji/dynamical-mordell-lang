import PlaneMaximalPoint

/-! Return the obstruction to the concrete plane over the algebraic
closure. In particular the singleton fibre, maximal attraction and
nilpotent differential are assertions on the same fixed point. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Extension

variable {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K)

theorem maximal_on_curve [IsAlgClosed K] (bad : ¬ FieldDML (base K) f hf)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K^d))
    {x : space K} (hx : x ∈ primes f) (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) :
    (closure {x} ∩ maximalCycles f d).Nonempty := by
  by_contra h
  exact bad (closed_rate f hf hd hp ⟨x,hx,hi,Set.disjoint_left.mpr
    (fun z h₁ h₂ => h ⟨z,h₁,h₂⟩)⟩)

theorem fixed_attraction [IsAlgClosed K] (bad : ¬ FieldDML (base K) f hf)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K^d))
    (hfix : ∀ z ∈ exceptionalPoints f, (⇑f) ⁻¹' {z} = {z}) {x : space K}
    (hx : x ∈ primes f) (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) :
    ∃ z ∈ closure {x}, IsClosed {z} ∧ f z = z ∧ (⇑f) ⁻¹' {z} = {z} ∧
      MaximalAttraction f z d ∧ localIdeal f z 2 ≤ maximalIdeal ((space K).Os z)^2 := by
  obtain ⟨z,hzx,hz⟩ := maximal_on_curve f hf bad hd hp hx hi
  have hze := maximal_subset f d hz
  have hs := hfix z hze
  have hgz : f z = z := hs.ge (mem_singleton _)
  have := integral K
  obtain ⟨_,_,_⟩ := wandering_map_data (base K) (surface K) f hf (ample K) hd hp hi
  have hr := polarized_rank (base K) (surface K) f hf (ample K) hd hp
  exact ⟨z,hzx,hze.1,hgz,hs,fixed_maximal (base K) (surface K) f hze.1 hgz hd hr hz hf⟩

theorem attraction_failure (bad : ¬ FieldDML (base K) f hf) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ IsDominant g ∧ 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        (exceptionalPoints g).Finite ∧
        (∀ z ∈ exceptionalPoints g, (⇑g) ⁻¹' {z} = {z}) ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            Tendsto (fun k : ℕ => (attract g z k : ℝ)^((k : ℝ)⁻¹)) atTop (𝓝 (d:ℝ)) ∧
            localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2) ∧
        ∃ (x : space F) (Y : Set (space F)), IsClosed {x} ∧ IsClosed Y ∧
          Function.Injective (fun n : ℕ => (⇑g)^[n] x) ∧ ¬ Visits g x Y := by
  obtain ⟨E,_,_,fg,g,hg,h₁,h₂,⟨d,hd,hp⟩,_,hfin,hfix,hwand,_,x,Y,hx,hY,hi,hv⟩ :=
    fixed_exception_failure f hf bad
  have hb : ¬ FieldDML (base (AlgebraicClosure E)) g hg :=
    fun h => hv (FieldDML.to_scheme _ _ _ h x Y hY)
  exact ⟨E,inferInstance,inferInstance,fg,g,d,hg,h₁,h₂,hd,hp,hfin,hfix,hwand,
    fun _ h₃ h₄ => fixed_attraction g hg hb hd hp hfix h₃ h₄,x,Y,hx,hY,hi,hv⟩

end DML.ProjectivePlane
