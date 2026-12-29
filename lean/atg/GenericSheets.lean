module

public import UniformTuples

/-! Choose the prescribed number of sheets over a single algebraic
closure of the function field, and lift them along a further cover. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Module
open OAI.NumberTheory.Vojta.Geometry

theorem curve_trdeg {k : Type} [Field k] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (hd : topologicalKrullDim X = 1) :
    letI := π.spFn.toAlgebra
    Algebra.trdeg k X.Fn = 1 := by
  let := π.spFn.toAlgebra
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (1 : ℕ∞) = Order.height x := by
    apply WithBot.coe_injective
    rw [WithBot.coe_one]
    exact hd.symm.trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg,eq,Scheme.pt.pt_map,π.pt_ptFn_sp,
    Sp.pt_map,Sp.toRingHom_pt,RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact_mod_cast (Cardinal.toENat_eq_natCast (n := 1)).mp
    (show (Algebra.trdeg k X.Fn).toENat = ↑(1 : ℕ) from h.symm)


variable {A B C X : Scheme.{0}} [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C]

def coverDegree (h : C ⟶ B) [IsDominant h] : ℕ :=
  letI := h.mapFn.toAlgebra
  finrank B.Fn C.Fn

theorem curve_algebraic {K : Type} [Field K] {q : C ⟶ Sp K} (c : SmoothN q 1)
    {p : A ⟶ Sp K} (a : SmoothN p 1) (u : A ⟶ C) [IsDominant u] (hu : u ≫ q = p) :
    letI := u.mapFn.toAlgebra
    Algebra.IsAlgebraic C.Fn A.Fn := by
  have := a.smooth
  have := c.smooth
  let _ := q.spFn.toAlgebra
  let _ := p.spFn.toAlgebra
  let _ := u.mapFn.toAlgebra
  have : IsScalarTower K C.Fn A.Fn := IsScalarTower.of_algebraMap_eq fun z => by
    change p.spFn z = u.mapFn (q.spFn z)
    rw [← u.spFn_comp,hu]
  have he := trdeg_add_eq K C.Fn (A := A.Fn)
  rw [curve_trdeg q (dim_curve c),curve_trdeg p (dim_curve a)] at he
  apply trdeg_eq_zero_iff.mp
  by_contra hn
  have hl : (1 : Cardinal) + 1 ≤ 1 :=
    (add_le_add_right (Cardinal.one_le_iff_ne_zero.mpr hn) 1).trans he.le
  norm_num at hl

theorem extend_embeddings {L E F : Type} [Field L] [CharZero L] [Field E] [Field F]
    (h : L →+* E) (p : E →+* F) (ha : letI := p.toAlgebra; Algebra.IsAlgebraic E F)
    {d : ℕ} (hd : letI := h.toAlgebra; d < finrank L E) :
    ∃ α : Fin (d+1) → F →+* AlgebraicClosure L,
      (∀ i, ((α i).comp p).comp h = algebraMap L (AlgebraicClosure L)) ∧
      Function.Injective (fun i => (α i).comp p) := by
  let _ := h.toAlgebra
  let _ := p.toAlgebra
  have : Algebra.IsAlgebraic E F := ha
  have : FiniteDimensional L E := FiniteDimensional.of_finrank_pos
    ((Nat.zero_le d).trans_lt hd)
  let Ω := AlgebraicClosure L
  obtain ⟨β⟩ : Nonempty (Fin (d+1) ↪ (E →ₐ[L] Ω)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,AlgHom.card]; exact hd)
  have lift (i) : ∃ a : F →+* Ω, a.comp p = (β i).toRingHom := by
    let _ := (β i).toRingHom.toAlgebra
    let a : F →ₐ[E] Ω := IsAlgClosed.lift
    exact ⟨a.toRingHom,RingHom.ext a.commutes⟩
  choose α hα using lift
  refine ⟨α,fun i => by rw [hα]; exact RingHom.ext (β i).commutes,?_⟩
  intro i j he
  apply β.injective
  ext z
  exact DFunLike.congr_fun ((hα i).symm.trans (he.trans (hα j))) z

end DML.Ramification
