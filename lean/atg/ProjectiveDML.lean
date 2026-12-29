import BiratDescent
import FactorialDML

/-! Two unconditional cases of the surface theorem for any field
of characteristic zero. Neither normality, reducedness, irreducibility
nor rationality of the starting point is required. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

namespace ArithmeticCandidate
variable (t : ArithmeticCandidate)

theorem finite_of_projective (h : IsProjective t.r.c.π) : IsFinite t.r.c.f := by
  have := t.geometric
  exact projective_finite t.r.c.π t.r.c.dim.le t.r.c.f t.r.c.over

theorem not_quasi_finite_of_birat (hb : Birat t.r.c.f) : ¬ LocallyQuasiFinite t.r.c.f := by
  intro h
  obtain ⟨z,hz,_⟩ := t.dense_critical
  exact hz (qp_birat_smooth t.r.c.π t.r.c.normal t.r.c.f t.r.c.over hb z
    (t.r.c.f.quasiFiniteAt z))

theorem not_projective_of_birat (hb : Birat t.r.c.f) : ¬ IsProjective t.r.c.π := by
  intro hp
  have := t.finite_of_projective hp
  exact t.not_quasi_finite_of_birat hb inferInstance

end ArithmeticCandidate

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}

theorem projective_birat_dml (π : X ⟶ Sp K) [IsProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    SchemeDML f := by
  have := IsProjective.isQuasiProjective π
  intro x Y hy
  by_contra h
  obtain ⟨t,hb',hp,_⟩ := BiratReduction.from_birat π hd f hf hb x Y hy h
  exact t.not_projective_of_birat hb' (hp inferInstance)

theorem quasi_finite_birat_dml (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f)
    [LocallyQuasiFinite f] : SchemeDML f := by
  intro x Y hy
  by_contra h
  obtain ⟨t,hb',_,hq⟩ := BiratReduction.from_birat π hd f hf hb x Y hy h
  exact t.not_quasi_finite_of_birat hb' (hq inferInstance)

theorem automorphism_surface_dml (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    [IsIso f] : SchemeDML f :=
  quasi_finite_birat_dml π hd f hf (Birat.of_isIso f)

/-- Precise remaining birational branch. -/
theorem birational_surface_iff :
    (∀ (L : Type) [Field L] [CharZero L] {Z : Scheme.{0}} (π : Z ⟶ Sp L)
      [IsQuasiProjective π], topologicalKrullDim Z ≤ 2 →
      ∀ (g : Z ⟶ Z), g ≫ π = π → Birat g → SchemeDML g) ↔
    ∀ t : ArithmeticCandidate, Birat t.r.c.f → ¬ IsProjective t.r.c.π →
      ¬ LocallyQuasiFinite t.r.c.f → ¬ FactorialChart t.r.c.X t.r.c.π → False := by
  constructor
  · intro hall t hb _ _ _
    exact t.layer_bad (hall t.K t.r.c.π t.r.c.dim.le t.r.c.f t.r.c.over hb
      _ _ (t.r.c.chain.layer 0).minimal.closed)
  · intro h L _ _ Z π _ hd g hg hb x Y hy
    by_contra hn
    obtain ⟨t,hb',_⟩ := BiratReduction.from_birat π hd g hg hb x Y hy hn
    exact h t hb' (t.not_projective_of_birat hb') (t.not_quasi_finite_of_birat hb')
      (fun hc => t.not_birat_of_factorial hc hb')

end DML
