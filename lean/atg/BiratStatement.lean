import SurfaceStatement
import ProjectiveDML

/-! Apply the two birational results after extending scalars. For
Theorem 1.2 itself, the conjectural statement only concerns integral
surfaces, whereas extension of scalars may split components. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f)
include hd hb

theorem birat_field_of_scheme [IsQuasiProjective π]
    (h : ∀ (L : Type) [Field L] [CharZero L] {Z : Scheme.{0}}
      (q : Z ⟶ Sp L) [IsQuasiProjective q], topologicalKrullDim Z ≤ 2 →
      ∀ (g : Z ⟶ Z), g ≫ q = q → Birat g →
      (IsProjective π → IsProjective q) → (LocallyQuasiFinite f → LocallyQuasiFinite g) →
      SchemeDML g) : FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ e
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
  have := IsQuasiProjective.locallyOfFiniteType π
  have sq := IsPullback.of_hasPullback π e
  have hs := Extension.square π f hf e
  exact h L (pullback.snd π e) ((Extension.dimension π e _ _ sq).le.trans hd) _
    (Extension.over π f hf e) (BiratReduction.birat_base_change hs hb)
    (IsProjective.of_isPullback sq) (MorphismProperty.of_isPullback hs)

theorem projective_birat_field_dml [IsProjective π] : FieldDML π f hf := by
  have := IsProjective.isQuasiProjective π
  apply birat_field_of_scheme π hd f hf hb
  intro L _ _ Z q _ hd' g hg hbg hq _
  have := hq inferInstance
  exact projective_birat_dml q hd' g hg hbg

theorem quasi_finite_birat_field_dml [IsQuasiProjective π] [LocallyQuasiFinite f] :
    FieldDML π f hf := by
  apply birat_field_of_scheme π hd f hf hb
  intro L _ _ Z q _ hd' g hg hbg _ hq
  have := hq inferInstance
  exact quasi_finite_birat_dml q hd' g hg hbg

omit hd hb in
/-- The integral-surface statement of Theorem 1.2, including every
extension and every closed target over that extension. -/
theorem birational_field_iff :
    (∀ (L : Type) [Field L] [CharZero L] {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
      (q : Z ⟶ Sp L) [IsQuasiProjective q], topologicalKrullDim Z = 2 →
      ∀ (g : Z ⟶ Z) (hg : g ≫ q = q), Birat g → FieldDML q g hg) ↔
    ∀ t : ArithmeticCandidate, Birat t.r.c.f → ¬ IsProjective t.r.c.π →
      ¬ LocallyQuasiFinite t.r.c.f → ¬ FactorialChart t.r.c.X t.r.c.π → False := by
  constructor
  · intro h t hbir _ _ _
    have hs := FieldDML.to_scheme _ _ _
      (h t.K t.r.c.π t.r.c.dim t.r.c.f t.r.c.over hbir)
    exact t.layer_bad (hs _ _ (t.r.c.chain.layer 0).minimal.closed)
  · intro h L _ _ Z _ q _ hdim g hg hbir
    apply birat_field_of_scheme q hdim.le g hg hbir
    intro M _ _ W p _ d u hu bu _ _
    exact birational_surface_iff.mpr h M p d u hu bu

end DML
