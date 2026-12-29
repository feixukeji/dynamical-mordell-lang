import Postcritical
import ContractedCurve

/-! Reduction of the birational case to actual contracted curves
with Zariski-dense forward orbit of the image point. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Order Function
open OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem dense_closed_wanders [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X) (hf : f ≫ π = π)
    (x : X) (hc : IsClosed {x}) (hd : hull f x = univ) (hs : Nontrivial X) :
    Function.Injective (fun n : ℕ => (⇑f)^[n] x) := by
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun z =>
    Scheme.Hom.FPAt.of_comp (g := π) (by rw [hf]; exact π.fpAt _) (π.fpAt _)
  have hclosed (n : ℕ) : IsClosed {(⇑f)^[n] x} := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [iterate_succ_apply']
      exact f.closePoints_subset_preimage_closedPoints
        (show (⇑f)^[n] x ∈ closedPoints X from ih)
  by_contra h
  obtain ⟨i,q,hq,he⟩ := repeat_pair h
  change (⇑f)^[q+i] x = (⇑f)^[i] x at he
  let T := ⋃ n : Fin (q+i), ({(⇑f)^[n.val] x} : Set X)
  have sub : hull f x ⊆ T := by
    apply hull_subset (isClosed_iUnion_of_finite fun n : Fin (q+i) => hclosed n.val)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < q+i
      · exact mem_iUnion.mpr ⟨⟨n,hn⟩,rfl⟩
      have eq : (⇑f)^[n] x = (⇑f)^[n-q] x := by
        calc
          _ = (⇑f)^[n-(q+i)] ((⇑f)^[q+i] x) := by
            rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)]
          _ = _ := by rw [he,← iterate_add_apply,show n-(q+i)+i = n-q by omega]
      rw [eq]
      exact ih _ (by omega)
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show genericPoint X ∈ T from sub (hd.ge (mem_univ _)))
  obtain ⟨z,hz⟩ := exists_ne (genericPoint X)
  have hg : IsClosed {genericPoint X} := (show genericPoint X = (⇑f)^[n.val] x from hn).symm ▸
    hclosed n.val
  exact hz ((genericPoint_specializes z).mem_closed hg rfl)

/-- The remaining birational obstruction is a contracted irreducible
curve and a closed, wandering, dense critical value. -/
theorem ArithmeticCandidate.dense_contraction (t : ArithmeticCandidate) (hb : Birat t.r.c.f) :
    ∃ (C : IrreducibleCloseds t.r.c.X) (q : t.r.c.X), height C = 1 ∧
      t.r.c.f '' (C : Set t.r.c.X) = {q} ∧ IsClosed {q} ∧
      hull t.r.c.f q = univ ∧ Function.Injective (fun n : ℕ => (⇑t.r.c.f)^[n] q) := by
  obtain ⟨x,hx,hd⟩ := t.dense_critical
  obtain ⟨hc,C,hC,he⟩ := birat_critical_curve t.r.c.π t.r.c.dim.le t.r.c.normal
    t.r.c.f t.r.c.over hb x hx
  have hne : Nontrivial t.r.c.X :=
    ⟨t.r.c.x,t.r.c.f t.r.c.x,fun e => Nat.zero_ne_one (t.r.c.distinct (show (⇑t.r.c.f)^[0] t.r.c.x =
      (⇑t.r.c.f)^[1] t.r.c.x from e))⟩
  exact ⟨C,_,hC,he,hc,hd,dense_closed_wanders t.r.c.π _ t.r.c.over _ hc hd hne⟩

theorem birational_dml_of_contractions (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hn : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f)
    (h : ∀ (C : IrreducibleCloseds X) (q : X), height C = 1 →
      f '' (C : Set X) = {q} → IsClosed {q} → hull f q ≠ univ)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y := by
  apply dml_of_nondense_critical_values fg π hd hn f hf _ u z Y hy
  intro x hx
  obtain ⟨hc,C,hC,he⟩ := birat_critical_curve π hd hn f hf hb x hx
  exact h C _ hC he hc

end DML
