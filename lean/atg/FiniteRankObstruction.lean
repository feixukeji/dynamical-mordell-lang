module

public import FiniteTypeUnits
public import EscapingRatios

/-! The arithmetic obstruction on the actual surface is now a family
of solutions in one finitely generated subgroup. No finiteness input
on the group or the fraction field is left to the caller. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

variable (t : ArithmeticCandidate) {U : t.r.c.X.Opens}
  {B ι : Type} [CommRing B] [Algebra.FiniteType ℤ B] [Fintype ι]

theorem escaping_in_fg_group (thin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ)
    (v : U.toScheme ⟶ Sp B) (b : ι → Bˣ) (p : ι) (α : ι → t.K)
    (relation : ∀ s : sectionsOf (U.ι ≫ t.r.c.π), (∑ i, α i * scalar v (b i) s.val) = 0)
    (varies : ∀ q, q ≠ p → ∃ x y : sectionsOf (U.ι ≫ t.r.c.π),
      scalar v (↑(b p / b q)) x.val ≠ scalar v (↑(b p / b q)) y.val) :
    ∃ Γ : Subgroup t.Kˣ, Γ.FG ∧ ∀ E : Set t.K, E.Finite → ∃ u : ι → Γ,
      (∑ i, α i * ((u i : t.Kˣ) : t.K)) = 0 ∧
      ∀ q, q ≠ p → ((u p : t.Kˣ) : t.K) / ((u q : t.Kˣ) : t.K) ∉ E := by
  obtain ⟨R,_,_,_,_,h⟩ := t.escaping_ratios thin v b p α relation varies
  have := Units.of_fraction_field t.K R
  let j := Units.map (algebraMap R t.K).toMonoidHom
  refine ⟨j.range,(Group.fg_iff_subgroup_fg _).mp (Group.fg_range j),fun E hE => ?_⟩
  obtain ⟨x,hx,he⟩ := h E hE
  exact ⟨fun a => ⟨j (x a),x a,rfl⟩,hx,he⟩

end DML.ArithmeticCandidate
