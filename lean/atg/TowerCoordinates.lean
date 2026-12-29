module

public import PointTower
public import ChartInjection
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public noncomputable section
namespace DML.Eigen
open Set MvPolynomial

private theorem tower_generates {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AddValuation F (WithTop ℤ)} {r t a b : F} {β A : ℕ}
    (S : PointTower K V r t a b β A) :
    IntermediateField.adjoin K ({r,t} : Set F) ≤ IntermediateField.adjoin K {a,b} := by
  induction S with
  | stop => exact le_rfl
  | @left u w β A l c hp hl next ih =>
    refine ih.trans ?_
    let M := IntermediateField.adjoin K ({u,u*(w+algebraMap K F c)} : Set F)
    have hu : u ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
    have hw : u*(w+algebraMap K F c) ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
    have hu0 : u ≠ 0 := V.ne_top_iff.mp (by rw [hl]; exact WithTop.coe_ne_top)
    have hw' : w ∈ M := by
      have hh := M.sub_mem (M.div_mem hw hu) (M.algebraMap_mem c)
      simpa [hu0] using hh
    exact IntermediateField.adjoin_le_iff.mpr (by simpa using Set.pair_subset hu hw')
  | @right u w β A l c hp hl next ih =>
    refine ih.trans ?_
    let M := IntermediateField.adjoin K ({(u+algebraMap K F c)*w,w} : Set F)
    have hu : (u+algebraMap K F c)*w ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
    have hw : w ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
    have hw0 : w ≠ 0 := V.ne_top_iff.mp (by rw [hl]; exact WithTop.coe_ne_top)
    have hu' : u ∈ M := by
      have hh := M.sub_mem (M.div_mem hu hw) (M.algebraMap_mem c)
      simpa [hw0] using hh
    exact IntermediateField.adjoin_le_iff.mpr (by simpa using Set.pair_subset hu' hw)

theorem tower_adjoin {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AddValuation F (WithTop ℤ)} {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A) :
    IntermediateField.adjoin K ({a,b} : Set F) = ⊤ :=
  top_unique (E.generates ▸ tower_generates S)

private theorem range_pair {F : Type} (a b : F) :
    Set.range (![a,b] : Fin 2 → F) = {a,b} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro h
    rcases h with rfl | h
    · exact ⟨0,rfl⟩
    · exact ⟨1,h.symm⟩

private theorem algebraic_from_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    (a b : F) (h : IntermediateField.adjoin K ({a,b} : Set F) = ⊤) :
    Algebra.IsAlgebraic (↥(Algebra.adjoin K (Set.range (![a,b] : Fin 2 → F)))) F := by
  rw [range_pair]
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  rw [h]
  infer_instance

theorem tower_injective {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
    {V : AddValuation F (WithTop ℤ)} {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A) :
    Function.Injective (MvPolynomial.aeval ![a,b] : Poly K →ₐ[K] F) := by
  have hi := chart_injective V (x/y) y E.hy E.direction
  have hind : AlgebraicIndependent K (![x/y,y] : Fin 2 → F) :=
    algebraicIndependent_iff_injective_aeval.mpr hi
  have hlo := hind.cardinalMk_le_trdeg
  have hgen := tower_adjoin E S
  have : Algebra.IsAlgebraic (↥(Algebra.adjoin K (Set.range (![a,b] : Fin 2 → F)))) F :=
    algebraic_from_pair a b hgen
  have hu := Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range (![a,b] : Fin 2 → F))
  have hle : Algebra.trdeg K F ≤ Cardinal.mk (Fin 2) :=
    hu.trans (Cardinal.mk_range_le)
  have hbasis := hind.isTranscendenceBasis_of_trdeg_le_of_finite hle
  have he : Cardinal.mk (Fin 2) ≤ Algebra.trdeg K F := hlo
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K
    (![a,b] : Fin 2 → F) he
  exact algebraicIndependent_iff_injective_aeval.mp hb.1

end DML.Eigen
