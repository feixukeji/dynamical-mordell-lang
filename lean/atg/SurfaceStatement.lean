module

public import ExtensionDim

/-! The extension-field formulation in the introduction. Incidence is
tested on X_L, at the L-point induced by the actual composite P ≫ f^n.
The reverse implication uses the residue field of a scheme point. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)

namespace Extension

def iteratePoint (P : Sp L ⟶ X) (n : ℕ) :
    Sp L ⟶ pullback π (P ≫ π) :=
  pullback.lift (P ≫ morphismIterate f n) (𝟙 _)
    (by rw [Category.assoc,iterate_over f π hf,Category.id_comp])

def baseMap (e : Sp L ⟶ Sp K) : pullback π e ⟶ pullback π e :=
  pullback.lift (pullback.fst π e ≫ f) (pullback.snd π e)
    (by rw [Category.assoc,hf,pullback.condition])

theorem over (e : Sp L ⟶ Sp K) :
    baseMap π f hf e ≫ pullback.snd π e = pullback.snd π e :=
  pullback.lift_snd ..

theorem square (e : Sp L ⟶ Sp K) :
    IsPullback (pullback.fst π e) (baseMap π f hf e) f (pullback.fst π e) :=
  IsPullback.of_bot (by rw [hf,over]; exact .of_hasPullback ..)
    (pullback.lift_fst ..).symm (.of_hasPullback ..)

theorem point_eq (P : Sp L ⟶ X) (z : Sp L) (n : ℕ) :
    iteratePoint π f hf P n z =
      (⇑(baseMap π f hf (P ≫ π)))^[n] (iteratePoint π f hf P 0 z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : iteratePoint π f hf P (n+1) =
        iteratePoint π f hf P n ≫ baseMap π f hf (P ≫ π) := by
      apply pullback.hom_ext
      · simp only [iteratePoint,baseMap,pullback.lift_fst,Category.assoc,
          pullback.lift_fst_assoc,morphismIterate]
      · simp only [iteratePoint,baseMap,Category.assoc,pullback.lift_snd]
    rw [he,Scheme.Hom.comp_apply,ih,Function.iterate_succ_apply']

end Extension

/-- Vary both the extension L/K (encoded by P ≫ π) and the target
on that base change. Sp L is a singleton. -/
def FieldDML : Prop :=
  ∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
    (Y : Set (pullback π (P ≫ π) : Scheme.{0})), IsClosed Y →
      PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y)

theorem FieldDML.of_extension
    (h : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K), SchemeDML (Extension.baseMap π f hf e)) :
    FieldDML π f hf := by
  intro L _ P z Y hy
  have eq := funext (Extension.point_eq π f hf P z)
  change PeriodicTail (fun n => (fun i => Extension.iteratePoint π f hf P i z) n ∈ Y)
  rw [eq]
  exact h L (P ≫ π) _ Y hy

theorem FieldDML.to_scheme (h : FieldDML π f hf) : SchemeDML f := by
  intro x Y hy
  let L := X.residueField x
  let P : Sp L ⟶ X := X.fromSpecResidueField x
  let p := pullback.fst π (P ≫ π)
  let z : Sp L := Classical.ofNonempty
  have eq (n : ℕ) : Extension.iteratePoint π f hf P n z ∈ p ⁻¹' Y ↔
      (⇑f)^[n] x ∈ Y := by
    rw [mem_preimage,← Scheme.Hom.comp_apply]
    unfold Extension.iteratePoint p
    rw [pullback.lift_fst,Scheme.Hom.comp_apply,iterate_apply]
    rw [show P z = x from X.fromSpecResidueField_apply x z]
  have hh := h L P z _ (hy.preimage p.continuous)
  simp only [eq] at hh
  exact hh

def SurfaceTheorem : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π], topologicalKrullDim X ≤ 2 →
      ∀ (f : X ⟶ X) (hf : f ≫ π = π), FieldDML π f hf

theorem surface_iff_all : SurfaceTheorem ↔ AllQuasiProjectiveDML := by
  constructor
  · intro h K _ _ Z q _ hd g hg
    exact FieldDML.to_scheme q g hg (h K q hd g hg)
  · intro h K _ _ Z q _ hd g hg
    apply FieldDML.of_extension
    intro L _ e
    have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
    have := IsQuasiProjective.locallyOfFiniteType q
    exact h L (pullback.snd q e)
      ((Extension.dimension q e _ _ (.of_hasPullback ..)).le.trans hd) _
      (Extension.over q g hg e)

theorem surface_iff_no_arithmetic_candidate :
    SurfaceTheorem ↔ IsEmpty ArithmeticCandidate :=
  surface_iff_all.trans all_iff_no_arithmetic_candidate

end DML
