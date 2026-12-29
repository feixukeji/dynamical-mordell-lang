module

public import Remaining

/-! On an irreducible surface every bad time class has full closure.
This gives a candidate with the original map and initial point. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Set Filter
open OAI.NumberTheory.Vojta.Geometry

theorem direct_obstruction {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [T0Space X] [IrreducibleSpace X] (hd : topologicalKrullDim X ≤ 2)
    {f : X → X} (hf : Continuous f) {x : X} {Y : Set X} (hy : IsClosed Y)
    (bad : ¬ Visits f x Y) :
    hull f x = univ ∧ ∃ Z C : IrreducibleCloseds X, Obstruction f x Y Z C := by
  have hfull : hull f x = univ :=
    of_not_not fun hn => bad (nondense_dml hd hf hn hy)
  have ht : TotallyDense f x := by
    apply total_of_minimal hf bad
    intro a b _ hbad
    rw [hfull]
    exact of_not_not fun hn => hbad (nondense_dml hd (hf.iterate a) hn hy)
  have ho : Often f x Y := fun h => bad (PeriodicTail.of_eventually_not h)
  obtain ⟨C,hC,hmin⟩ := minimal_target hy ho
  let Z : IrreducibleCloseds X := ⟨univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  refine ⟨hfull,Z,⟨C,hmin.irreducible,hmin.closed⟩,hfull.symm,hC,
    lt_of_le_not_ge (subset_univ _) ?_,ht,Visits.injective_of_not bad,hmin,bad⟩
  intro h
  have hall (n : ℕ) : f^[n] x ∈ Y := hC (h (mem_univ _))
  exact bad ⟨1,Nat.zero_lt_one,Eventually.of_forall fun n => iff_of_true (hall _) (hall _)⟩

theorem direct_candidate {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (hnorm : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (x : X) (Y : Set X) (hy : IsClosed Y) (hbad : ¬ Visits f x Y)
    (P : ∀ W : Scheme.{0}, (W ⟶ Sp K) → (W ⟶ W) → W → Prop)
    (hP : P X π f x) :
    ∃ c : Candidate K, P c.X c.π c.f c.x := by
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  obtain ⟨full,Z,C,h⟩ := direct_obstruction hd f.continuous hy hbad
  have hdim : topologicalKrullDim X = 2 := by
    apply le_antisymm hd
    exact le_trans (show (2 : WithBot ℕ∞) ≤ ↑(height Z) from
      WithBot.coe_le_coe.mpr h.dimension.2) (height_le_krullDim Z)
  obtain ⟨D,_,hinj⟩ := h.backward f.continuous
  refine ⟨⟨X,π,hdim,hnorm,f,hf,x,full,h.dense,h.distinct,D,hinj,
    fun i => (D.layer i).height_one hd f.continuous h.dense h.distinct,?_,?_,?_⟩,hP⟩
  · intro E hE hnE
    exact sparse_proper hd f.continuous h.dense h.distinct hE
      (by rw [full]; exact ssubset_iff_subset_ne.mpr ⟨subset_univ _,hnE⟩)
  · intro s hs
    by_contra! hn
    exact Height.visits_of_large_step hd f.continuous h.dense h.distinct hs
      hn (D.layer 0).minimal.closed (D.layer 0).proper (D.layer 0).minimal.hits
  · rintro hK ⟨U,V,ρ,j,p,hint,hproj,hgt,hj,hp,hq,hqc,hcomm⟩
    exact hbad (open_model_dml hK hgt hd j p hcomm f hf x Y hy)

end DML
