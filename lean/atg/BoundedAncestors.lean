module

public import VertexLift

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

omit [IsProjective π] in
theorem samples {x : X} (hx : x ∈ vertices (rational π)) (r : ℕ) :
    ∃ u : Fin r → X.pt K, (∀ i, (u i).hom ≫ π = 𝟙 _) ∧
      (∀ i, (u i).support ∈ closure {x}) ∧ Function.Injective (fun i => (u i).support) := by
  let T := rational π ∩ closure {x}
  let v := (hx.2.natEmbedding T)
  choose u hu he using fun i : Fin r =>
    (show (v i.val).val ∈ rational π from (v i.val).property.1)
  refine ⟨u,hu,fun i => by rw [he]; exact (v i.val).property.2,?_⟩
  intro i j e
  exact Fin.ext (v.injective (Subtype.ext ((he i).symm.trans (e.trans (he j)))))

omit [AlgebraicGeometry.IsIntegral X] in
theorem preimage_samples (f : X ⟶ X) [IsFinite f]
    (k : ℕ) (z : X) {r : ℕ} (u : Fin r → X.pt K)
    (hu : ∀ i, (u i).hom ≫ π = 𝟙 _)
    (hz : ∀ i, (u i).support ∈ closure {((⇑f)^[k] z)}) :
    ∀ i, ∃ y ∈ closure {z}, IsClosed {y} ∧ (⇑f)^[k] y = (u i).support := by
  have := IsProjective.isProper π
  have hc (n : ℕ) : IsClosedMap ((⇑f)^[n]) := by
    induction n with
    | zero => exact fun s hs => by simpa using hs
    | succ n ih => rw [iterate_succ']; exact f.isClosedMap.comp ih
  have h : IsGenericPoint z (closure {z}) := rfl
  have he := h.image (f.continuous.iterate k)
  rw [(hc k _ isClosed_closure).closure_eq] at he
  intro i
  obtain ⟨y,hy,e⟩ := he.def.le (hz i)
  exact ⟨y,hy,reflects_closed_iterate f y k (by
    rw [e]; exact rational_closed π ⟨_,hu i,rfl⟩),e⟩

variable [NumberField K] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d))
include dim ha hd hp

theorem bounded_ancestors (x : X) (hx : x ∈ vertices (rational π)) (B : ℕ) :
    {z ∈ ancestors f (vertices (rational π)) {x} |
      ∃ w : geom π, Order.height w = 1 ∧ closure {w} = geomProj π ⁻¹' closure {z} ∧
        weight ((geomProj π).lineMap H) w ≤ B}.Finite := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  obtain ⟨m,s,hs,ind⟩ := large_system π dim ha B
  obtain ⟨u,hu,hux,hui⟩ := samples π hx (m*B+1)
  obtain ⟨C,hC⟩ := bounded_lifts π f hp hd s hs (fun i => (u i).support)
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  obtain ⟨S,hS,hsmall⟩ := finite_equations (algebraMap K L) (m*B+2) C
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
  choose p hv hsup hh using fun i => hC i (y i) (hcl i) k (hey i)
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
