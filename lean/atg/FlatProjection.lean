module

public import GenericDegree
public import OAI.NumberTheory.Transcendence.Geo.PD.Equations

/-! Exact projection formula for a finite flat map of projective
integral curves. Compute the lengths of the two zero-dimensional
cuts before and after base change. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X Y W : Scheme.{0}}

theorem finite_hd (p : W ⟶ Sp K) [IsFinite p] (z : Sp K) (L : W.Line) :
    hd p L = p.finrank z := by
  have := IsProjective.of_finite p
  have := p.finite_of_isFinite_field
  have := p.discrete_of_isFinite_field
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let _ := Fintype.ofFinite W
  rw [hd_discrete,finsum_eq_sum_of_fintype]
  congr 1
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_sum,p.finrank_field]
  apply Finset.sum_congr rfl
  intro x _
  apply ENat.natCast_toNat
  exact (Scheme.length_os_lt_top.mpr (fun y hy => (Specializes.eq hy).le)).ne

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (dx : topologicalKrullDim X = 1)
    (q : Y ⟶ Sp K) [IsProjective q] (dy : topologicalKrullDim Y = 1)
    (f : Y ⟶ X) [IsDominant f] [IsFinite f] [Flat f]
    (hf : f ≫ π = q)
include π dx q dy hf

theorem flat_zeros {L : X.Line} {s : X.Raw} (hs : L.Reg s) (hn : s ≠ 0) :
    (zeros (f.rawMap s) : ℤ) = (coverDegree f : ℤ) * zeros s := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨W,i,_,hi⟩ := exists_cut_of_ne hs hn
  obtain ⟨_,_⟩ := hi.discrete π dx.le
  have : LocallyQuasiFinite (i ≫ π) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  have := IsFinite.of_isProper_of_locallyQuasiFinite (i ≫ π)
  let j := pullback.fst f i
  let g := pullback.snd f i
  have sq : IsPullback j g f i := .of_hasPullback ..
  have hc : Cut j (f.lineMap L) (f.rawMap s) := by
    have hp : f.rawMap s ≠ 0 := by
      intro e
      have hh := congrArg Y.atGen e
      rw [f.atGen_rawMap,map_zero] at hh
      exact (gen_unit_of_ne hs hn).ne_zero ((map_eq_zero_iff _ f.mapFn.injective).mp hh)
    refine ⟨?_,fun x => IsRegular.of_ne_zero ((reg_ne_zero_iff (hs.pull f) x).mp hp)⟩
    rw [Scheme.IdealSheafData.ker_of_closed_pullback sq]
    exact hi.toCuts.comap f
  have eq : j ≫ q = g ≫ i ≫ π := by rw [← hf,← Category.assoc,sq.w,Category.assoc]
  let z : Sp K := Classical.ofNonempty
  rw [← hc.hd_eq_zeros q dy.le 1,← hi.hd_eq_zeros π dx.le 1,eq,
    finite_hd (g ≫ i ≫ π) z,finite_hd (i ≫ π) z]
  have rank : (g ≫ i ≫ π).finrank z = (i ≫ π).finrank z * coverDegree f := by
    have : Flat (i ≫ π) := Flat.of_stalkMap _ fun x =>
      RingHom.Flat.of_isField (by
        have := Scheme.isField_os_of_isMax (show IsMax ((i ≫ π) x) from fun _ _ => by
          exact (Subsingleton.elim _ _).le)
        exact this) _
    apply g.finrank_comp
    intro w _
    rw [Scheme.Hom.finrank_pullback_snd,rank_eq_degree]
  rw [rank,Nat.cast_mul,mul_comm]

theorem flat_projection (L : X.Line) :
    degree (f.lineMap L) = (coverDegree f : ℤ) * degree L := by
  obtain ⟨M,s,t,hs,hs',ht,ht',e⟩ := degree_spec π L
  have nz {A : X.Line} {a : X.Raw} (ha : A.Reg a) (h : ∀ x, a x ≠ 0) :
      ∀ y, f.rawMap a y ≠ 0 := by
    intro y
    apply (reg_ne_zero_iff (ha.pull f) y).mp
    intro he
    have hh := congrArg Y.atGen he
    rw [f.atGen_rawMap,map_zero] at hh
    exact h (genericPoint X) ((map_eq_zero_iff _ f.mapFn.injective).mp hh)
  apply (isDegree_iff q dy).mp
  refine ⟨f.lineMap M,f.rawMap s,f.rawMap t,by rw [← map_mul]; exact hs.pull f,
    nz hs hs',ht.pull f,nz ht ht',?_⟩
  rw [e,mul_sub,flat_zeros π dx q dy f hf hs (fun e => hs' _ (congrFun e (genericPoint X))),
    flat_zeros π dx q dy f hf ht (fun e => ht' _ (congrFun e (genericPoint X)))]

end DML.Ramification
