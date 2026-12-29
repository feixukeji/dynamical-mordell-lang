module

public import BoundedAncestors
public import GeneratedAncestors

/-! Northcott for the small-degree part of the inverse tree of a
single rational curve. This is uniform over all depths, without a
chosen orbit or a chosen path in the tree. -/
@[expose] public noncomputable section
namespace DML.Graph
open AlgebraicGeometry CategoryTheory Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Equations

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Sp K) [IsProjective π]

variable [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG) (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d))
include fg hf dim ha hd hp

theorem generated_curves (x : X) (hx : x ∈ vertices (rational π)) (B : ℕ) :
    {z ∈ ancestors f (vertices (rational π)) {x} |
      ∃ w : geom π, Order.height w = 1 ∧ closure {w} = geomProj π ⁻¹' closure {z} ∧
        weight ((geomProj π).lineMap H) w ≤ B}.Finite := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  obtain ⟨m,s,hs,ind⟩ := large_system π dim ha B
  obtain ⟨u,hu,hux,hui⟩ := samples π hx (m*B+1)
  obtain ⟨g⟩ := Specialization.geometric_tests fg
  obtain ⟨C,hC⟩ := Specialization.Geometric.backward_sections π g f hf ha hp hd s hs u hu
  obtain ⟨S,hS,hsmall⟩ := g.finite_equations (m*B+2) C
  let T (c) := (X.unitOpen (combination π s c) : Set X)ᶜ
  have hfin : (⋃ c ∈ S \ {0}, vertices (rational π) ∩ T c).Finite := by
    apply (hS.sdiff (t := {0})).biUnion
    intro c hc
    have hn := proper_cut (reg_combination _ s hs c) (ind c hc.2)
    have ht : IsClosed (T c) := (X.unitOpen _).isOpen.isClosed_compl
    exact vertices_finite _ ht (fun h => hn (eq_univ_of_univ_subset fun y _ =>
      (genericPoint_specializes y).mem_closed ht h)) dim.le
  apply hfin.subset
  rintro z ⟨⟨hz,k,hk⟩,w,hw,he,hb⟩
  have hzk : (⇑f)^[k] z = x := hk
  choose y hy hcl hey using preimage_samples π f k z u hu (by rw [hzk]; exact hux)
  choose p hv hsup using fun i => Specialization.Geometric.geometric_lift π (y i) (hcl i)
  have hh (i) (_ : (fun j => (p i).eval (s j)) ≠ 0) :=
    hC (p i) (hv i) i k (by rw [hsup]; exact hey i)
  have hpz (i) : (p i).support ∈ closure {z} := by rw [hsup]; exact hy i
  have hpi : Function.Injective (fun i => (p i).support) := by
    intro i j e
    have eq : y i = y j := (hsup i).symm.trans (e.trans (hsup j))
    exact hui ((hey i).symm.trans ((congrArg ((⇑f)^[k]) eq).trans (hey j)))
  obtain ⟨v,hv',hvz,hvi⟩ := samples π hz (m*B+1)
  have eq := compare_samples π s hs w hw hb he v hv' hvz hvi p hv hpz hpi
  obtain ⟨c,hc,hn,hsol⟩ := hsmall _ _ (Nat.lt_succ_self _) hh eq
  exact mem_iUnion₂.mpr ⟨c,⟨hc,hn⟩,hz,cut_layer π s hs _ hw hb he v hv' hvz hvi hsol
    (subset_closure rfl)⟩

end DML.Graph
