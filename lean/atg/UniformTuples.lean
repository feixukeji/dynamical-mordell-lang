module

public import TupleComponent

/-! A single slope constant and a finite set of exceptional curve
generic points work for all ordered tuples of a fixed length. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Order TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {X : Scheme.{0}}

def TupleBound (π : X ⟶ Sp K) (f : X ⟶ X) (H : X.Line) (d l : ℕ) : Prop :=
  ∃ S : Set X, S.Finite ∧ ∃ N : ℕ, 0 < N ∧
    ∀ {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] (q : D ⟶ Sp K)
      [IsProjective q], SmoothN q 1 →
      ∀ (a : Fin (d+1) → (D ⟶ X)) (b : D ⟶ X),
      a 0 ≫ π = q → (∀ i, a i ≫ morphismIterate f (l+1) = b) →
      Function.Injective (fun i => a i ≫ morphismIterate f l) →
      height (a 0 (genericPoint D)) = 1 → a 0 (genericPoint D) ∉ S →
      0 < degree ((a 0).lineMap H) →
      degree ((a 0).lineMap H) ≤ N * degree (canonical q)

theorem uniform_tuples [CharZero K] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] (h : SmoothN π 2)
    {f : X ⟶ X} [IsFinite f] (hf : f ≫ π = π)
    {d l : ℕ} (ho : OrderedBig π f d l) {H : X.Line} (ha : H.IsAmple) :
    TupleBound π f H d l := by
  classical
  have := h.smooth
  have := IsProjective.isProper π
  have := sep_of_sep π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : Flat f := f.flat_of_smooth_lqf π π (fun y => by rw [h.rdim,h.rdim])
  obtain ⟨_,_⟩ := finite_flat_iterate f (l+1)
  obtain ⟨T,g,v,_,_,hv⟩ := fiber_power (morphismIterate f (l+1)) (d+1)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (g ≫ π)
  let U := distinctSteps (fun i => v i ≫ morphismIterate f l)
  let I := {t : T | Maximal (· ∈ closure U) t}
  have : Finite I := (finitely_many_maximal (isClosed_closure (s := U))).to_subtype
  choose Z hz hn n hpos bound using fun t : I =>
    component_bound h hf ho hv t.val t.property 0 ha
  let S := ⋃ t : I, {x ∈ Z t | height x = 1}
  have hs : S.Finite := finite_iUnion fun t =>
    finite_primes_in π (dim_surface h) (hz t) (fun he => hn t
      (eq_univ_of_univ_subset fun x _ => (genericPoint_specializes x).mem_closed (hz t) he))
  obtain ⟨N,hN⟩ := (finite_range n).bddAbove
  refine ⟨S,hs,N+1,Nat.succ_pos _,?_⟩
  intro D _ q hq w a b ha0 he hi h1 hS hdeg
  obtain ⟨t,ht,p,hp⟩ := tuple_component hv a b he hi
  let i : I := ⟨t,ht⟩
  have eq : p ≫ (incl t ≫ v 0) ≫ π = q := by rw [← Category.assoc,hp,ha0]
  have : SmoothOfRelativeDimension 1 (p ≫ (incl t ≫ v 0) ≫ π) := by
    rw [eq]
    exact Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨w.smooth,w.rdim⟩
  have : IsProjective (p ≫ (incl t ≫ v 0) ≫ π) := by rw [eq]; exact hq
  have nc : ∃ x y, a 0 x ≠ a 0 y := by
    by_contra! hconst
    exact hdeg.ne' (Numeric.degree_zero_of_constant q (dim_curve w) _ ha hconst)
  have hz' : ¬ range (a 0) ⊆ Z i := fun sub =>
    hS (mem_iUnion.mpr ⟨i,sub (mem_range_self _),h1⟩)
  have r := bound i p (by rw [hp]; exact nc) (by rw [hp]; exact hz')
  change degree ((p ≫ incl t ≫ v 0).lineMap H) ≤
    n i * degree (canonical (p ≫ (incl t ≫ v 0) ≫ π)) at r
  rw [hp,eq] at r
  have hc : 0 < degree (canonical q) :=
    pos_of_mul_pos_right (hdeg.trans_le r) (Int.natCast_nonneg _)
  exact r.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (hN (mem_range_self i)).trans (Nat.le_succ N)) hc.le)

end DML.Ramification
