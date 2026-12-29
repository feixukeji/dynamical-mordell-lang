import FlatProjection
import FlatCut

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (dx : topologicalKrullDim X = 1)
    (q : Y ⟶ Sp L) [IsProjective q] (dy : topologicalKrullDim Y = 1)
    (e : Sp L ⟶ Sp K) (j : Y ⟶ X) (sq : IsPullback j q π e)

include dx dy sq

set_option backward.isDefEq.respectTransparency false in
omit [AlgebraicGeometry.IsIntegral Y] in
theorem zeros_field_change {N : X.Line} {s : X.Raw} (hs : N.Reg s) (hn : s ≠ 0) :
    zeros (j.rawMap s) = zeros s := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Flat e := inferInstance
  have : Flat j := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨W,i,_,hi⟩ := exists_cut_of_ne hs hn
  obtain ⟨_,_⟩ := hi.discrete π dx.le
  have : LocallyQuasiFinite (i ≫ π) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  have : IsFinite (i ≫ π) := IsFinite.of_isProper_of_locallyQuasiFinite _
  let f := pullback.fst j i
  let g := pullback.snd j i
  have pb : IsPullback f g j i := .of_hasPullback ..
  have : IsClosedImmersion f := inferInstance
  have hc := flat_cut_pullback j i f g pb hi
  have pq : IsPullback g (f ≫ q) (i ≫ π) e := pb.flip.paste_vert sq
  have : IsFinite (f ≫ q) := MorphismProperty.of_isPullback pq inferInstance
  let z : Sp L := Classical.ofNonempty
  have he := Scheme.Hom.finrank_of_isPullback _ _ _ _ pq z
  have h1 := hc.hd_eq_zeros q dy.le 1
  have h2 := hi.hd_eq_zeros π dx.le 1
  rw [finite_hd (f ≫ q) z] at h1
  rw [finite_hd (i ≫ π) (e z)] at h2
  omega

set_option backward.isDefEq.respectTransparency false in
theorem degree_field_change (N : X.Line) :
    degree (j.lineMap N) = degree N := by
  have : Flat e := inferInstance
  have : Flat j := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨M,s,t,hs,hs',ht,ht',h⟩ := degree_spec π N
  have nz {A : X.Line} {a : X.Raw} (ha : A.Reg a) (h : ∀ x, a x ≠ 0) :
      ∀ y, j.rawMap a y ≠ 0 := by
    intro y
    rw [Scheme.Hom.rawMap_apply]
    exact (IsRegular.ne_zero (regular_map_of_flat _ (Flat.stalkMap j y)
      (IsRegular.of_ne_zero (h _))))
  apply (isDegree_iff q dy).mp
  refine ⟨j.lineMap M,j.rawMap s,j.rawMap t,by rw [← map_mul]; exact hs.pull j,
    nz hs hs',ht.pull j,nz ht ht',?_⟩
  have hsz : s ≠ 0 := fun e => hs' (genericPoint X) (congrFun e _)
  have htz : t ≠ 0 := fun e => ht' (genericPoint X) (congrFun e _)
  rw [zeros_field_change π dx q dy e j sq hs hsz,zeros_field_change π dx q dy e j sq ht htz]
  exact h

end DML.Ramification
