module

public import InterpolationCut
public import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems

/-! Pass through each closed point's own residue field, whose
degree need not be bounded. Absolute height is unchanged by the
embedding into the chosen algebraic closure. -/
@[expose] public noncomputable section
namespace DML.Equations
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π]

theorem lift_closed (x : X) (hx : IsClosed {x}) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (v : X.pt F)
      (σ : F →+* AlgebraicClosure K), v.support = x ∧ (v.map σ).hom ≫ π = geomBase K := by
  let F := X.residueField x
  let i : Sp F ⟶ X := X.fromSpecResidueField x
  let ρ := Sp.pre (i ≫ π)
  let _ := ρ.toAlgebra
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hfin : IsFinite (i ≫ π) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (locallyOfFiniteType_comp i π)
  have hρ : IsFinite (Sp.map ρ) := by unfold ρ; rw [Sp.map_pre]; exact hfin
  have : Module.Finite K F := (IsFinite.SpecMap_iff _).mp hρ
  have := NumberField.of_module_finite K F
  let σ : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨F,inferInstance,inferInstance,X.ptRes x,σ.toRingHom,Scheme.pt.support_ptRes _,?_⟩
  change (Sp.map σ.toRingHom ≫ i) ≫ π = _
  rw [Category.assoc,← Sp.map_pre (i ≫ π),← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext σ.commutes)

theorem bounded_lifts [AlgebraicGeometry.IsIntegral X] (f : X ⟶ X)
    {H : X.Line} {d : ℕ} (hp : (f.lineMap H).Isomorphic (H^d)) (hd : 1 < d)
    {m n : ℕ} (s : Fin n → X.Raw) (hs : ∀ j, (H^m).Reg (s j))
    {r : ℕ} (y : Fin r → X) :
    ∃ B : ℝ, ∀ i : Fin r, ∀ x : X, IsClosed {x} →
      ∀ l : ℕ, (⇑f)^[l] x = y i →
      ∃ p : X.pt (AlgebraicClosure K), p.hom ≫ π = geomBase K ∧ p.support = x ∧
        ((fun j => p.eval (s j)) ≠ 0 → projectiveHeight (fun j => p.eval (s j)) ≤ B) := by
  obtain ⟨h,hh,C,_,hb⟩ := backward_height π f hp hd
  obtain ⟨D,hD⟩ := IsWeil.projective_le heightSpec.toCenterSpec
    (heightSpec.pow hh m) π hs
  obtain ⟨A,hA⟩ := (finite_range (fun i => h (y i))).bddAbove
  refine ⟨m * max C A + D,fun i x hcl l he => ?_⟩
  obtain ⟨F,_,_,v,σ,hv,hσ⟩ := lift_closed π x hcl
  have e : ((f.pt^[l]) v).support = y i := by
    have sc : Semiconj (Scheme.pt.support (X := X) (A := F)) f.pt f :=
      fun _ => Scheme.pt.support_pt _ _
    rw [sc.iterate_right,hv,he]
  have hle := hb v l
  rw [e] at hle
  refine ⟨v.map σ,hσ,(v.support_map σ).trans hv,fun hn => ?_⟩
  have hz : (fun j => v.eval (s j)) ≠ 0 := by
    intro h0
    apply hn
    funext j
    rw [Scheme.pt.eval_map,show v.eval (s j) = 0 from congrFun h0 j,map_zero]
    rfl
  simp only [Scheme.pt.eval_map,projectiveHeight_map]
  exact (hD v hz).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hle.trans (max_le_max le_rfl (hA (mem_range_self i))))
      (Nat.cast_nonneg _)) _)

end DML.Equations
