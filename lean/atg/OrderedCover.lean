module

public import FiberPower

/-! General type for the components of the actual ordered locus.
A component is represented by the reduced closure of its generic
point in the ambient finite fibre power. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Asymptotics
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π]
    {f : X ⟶ X} {d l : ℕ}

theorem ordered_component (h : SmoothN π 2) [IsFinite f] (hf : f ≫ π = π)
    (ho : OrderedBig π f d l) {T : Scheme.{0}} {g : T ⟶ X} [IsFinite g] [Flat g]
    {v : Fin (d+1) → (T ⟶ X)} (hv : FiberPower (morphismIterate f (l+1)) g v)
    (t : T) (ht : Maximal (· ∈ closure
      (distinctSteps (fun i => v i ≫ morphismIterate f l))) t) :
    LogGeneral (incl t ≫ g ≫ π) ∅ := by
  have := IsProjective.isProper π
  have := sep_of_sep π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (g ≫ π)
  obtain ⟨hu,hmax⟩ := maximal_open_closure (distinct_open _) ht
  have hc (i) := component_dominant h g (Flat.generalizingMap g) t hmax (v i)
    f (l+1) (hv.commute i)
  apply resolve_ordered ho (incl t ≫ g ≫ π) (hc 0).1
    (fun i => incl t ≫ v i) (fun i => (hc i).2) _ _ (incl t ≫ g)
  · intro i
    rw [Category.assoc,hv.commute]
  · intro i
    rw [Category.assoc,← hv.commute i,Category.assoc,iterate_over f π hf]
  · intro i j he
    apply distinct_component _ hu
    simpa only [Category.assoc] using he

/-- The common image map of the fibre power has all r factors,
and only the closure of the distinct-last-steps open is retained.
Here L is the full number of iterates, including the last step. -/
def GeneralOrderedCover (π : X ⟶ Sp K) (f : X ⟶ X) (r L : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (g : T ⟶ X) (v : Fin r → (T ⟶ X)), IsFinite g ∧ Flat g ∧
    FiberPower (morphismIterate f L) g v ∧
    ∀ t : T, Maximal (· ∈ closure
      (distinctSteps (fun i => v i ≫ morphismIterate f (L-1)))) t →
      LogGeneral (incl t ≫ g ≫ π) ∅

theorem ordered_cover (h : SmoothN π 2) [IsFinite f] [Flat f] (hf : f ≫ π = π)
    (ho : OrderedBig π f d l) : GeneralOrderedCover π f (d+1) (l+1) := by
  obtain ⟨_,_⟩ := finite_flat_iterate f (l+1)
  obtain ⟨T,g,v,hg,hg',hv⟩ := fiber_power (morphismIterate f (l+1)) (d+1)
  exact ⟨T,g,v,hg,hg',hv,ordered_component h hf ho hv⟩

end DML.Ramification
