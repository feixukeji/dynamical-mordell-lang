module

public import BackwardGraph
public import PolarizedDML
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry

/-! The point part of the graph over a number field, and the
geometric properties of every curve vertex over that field. -/
@[expose] public noncomputable section
namespace DML.Graph
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace Order
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)

def rational : Set X := {x | ∃ a : X.pt K, a.hom ≫ π = 𝟙 _ ∧ a.support = x}

theorem rational_map (f : X ⟶ X) (hf : f ≫ π = π) : MapsTo f (rational π) (rational π) := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨f.pt a,(Category.assoc ..).trans (by rw [hf,ha]),Scheme.pt.support_pt ..⟩

theorem rational_closed [IsSeparated π] {x} (hx : x ∈ rational π) : IsClosed {x} := by
  obtain ⟨a,ha,rfl⟩ := hx
  have : IsClosedImmersion (a.hom ≫ π) := by rw [ha]; infer_instance
  have := IsClosedImmersion.of_comp a.hom π
  have hr : range a.hom = {a.support} :=
    Subset.antisymm (by
      rintro _ ⟨z,rfl⟩
      exact congrArg a.hom (Subsingleton.elim _ _)) (singleton_subset_iff.mpr (mem_range_self _))
  rw [← hr]
  exact a.hom.isClosedMap.isClosed_range

theorem rational_ancestors [NumberField K] [AlgebraicGeometry.IsIntegral X] [IsProper π]
    (f : X ⟶ X) (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) (x : X) (hx : x ∈ rational π) :
    (ancestors f (rational π) {x}).Finite := by
  obtain ⟨a,ha',rfl⟩ := hx
  apply ((finite_backward_points π f hp hd ha a).image Scheme.pt.support).subset
  rintro _ ⟨⟨b,hb,rfl⟩,n,hn⟩
  have he (m) : ((f.pt^[m]) b).hom ≫ π = 𝟙 _ := by
    induction m with
    | zero => exact hb
    | succ m ih =>
      rw [iterate_succ_apply']
      exact (Category.assoc ..).trans (by rw [hf,ih])
  have sc : Semiconj (Scheme.pt.support (X := X) (A := K)) f.pt f :=
    fun _ => Scheme.pt.support_pt _ _
  refine ⟨b,⟨n,Scheme.pt.ext (equal_on_sections π _ _ (he n) ha' (IsLocalRing.closedPoint K) ?_)⟩,rfl⟩
  exact (sc.iterate_right n b).trans hn

theorem generated_non_general [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X]
    [IsProjective π] (hd : topologicalKrullDim X = 1) (hr : (rational π).Infinite) :
    GeometricallyIntegral π ∧ ¬ GeomLogGeneral π ∅ := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have dense : Dense (rational π) := dense_iff_closure_eq.mpr (of_not_not fun h =>
    hr ((finite_closed_curve hd isClosed_closure h).1.subset subset_closure))
  have hg : GeometricallyIntegral π := geom_integral_of_dense π (dense.mono (by
    rintro x ⟨a,ha,rfl⟩
    exact ⟨a.hom,ha,mem_range_self _⟩))
  refine ⟨hg,fun ht => ?_⟩
  have he := (exceptional_valid π isClosed_empty empty_ne_univ).props ht
  have hfin := (integralFiniteness fg π ∅ isClosed_empty empty_ne_univ ht
    (IntermediateField.fg_top K K)).1 rfl
  have hz := (finite_closed_curve hd he.closed he.ne_univ).1
  apply hr
  apply (hz.union (hfin.image fun a => a (IsLocalRing.closedPoint K))).subset
  rintro _ ⟨a,ha,rfl⟩
  by_cases h : a.support ∈ exceptional π ∅
  · exact Or.inl h
  refine Or.inr ⟨a.hom,⟨?_,?_⟩,rfl⟩
  · rw [ha,show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
  · rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (show Sp K from IsLocalRing.closedPoint K)]
    exact h

theorem dense_non_general [NumberField K] [AlgebraicGeometry.IsIntegral X]
    [IsProjective π] (hd : topologicalKrullDim X = 1) (hr : (rational π).Infinite) :
    GeometricallyIntegral π ∧ ¬ GeomLogGeneral π ∅ := by
  exact generated_non_general π
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K)) hd hr

end DML.Graph
