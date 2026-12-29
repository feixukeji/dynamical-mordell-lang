module

public import HorizontalDegree

/-! Intersect with a secant through the prescribed point. The two
distinct zeros count on the original integral curve, which may be
singular at either one. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
open TopologicalSpace

omit [CharZero K] in
theorem secant_degree (hc : IsClosed {p}) {x : space K} (hx : Order.height x = 1)
    (hp : p ∈ closure {x}) (hn : ∀ l : Line K, p ∈ l.carrier → x ∉ l.carrier) :
    2 ≤ weight (hyperplane K) x := by
  classical
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  have hne : x ≠ p := fun e =>
    one_ne_zero (hx.symm.trans (height_zero_of_closed (e.symm ▸ hc)))
  obtain ⟨q,⟨hq,hqp⟩,hcq⟩ := nonempty_inter_closedPoints
    (show (closure {x} ∩ {p}ᶜ).Nonempty from ⟨x,subset_closure rfl,hne⟩)
    (isClosed_closure.isLocallyClosed.inter hc.isOpen_compl.isLocallyClosed)
  obtain ⟨l,hl,hlq⟩ := Line.through hc hcq (Ne.symm (show q ≠ p from hqp))
  obtain ⟨s,hs,he⟩ := l.equation
  let C := locus x
  let j := incl x
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j (base K)
  let t := j.rawMap s
  have ht := hs.pull j
  have hzero : t ≠ 0 := by
    intro e
    have h : IsUnit (s (j (genericPoint C))) := by
      rw [show j (genericPoint C) = x from locus_generic x]
      exact of_not_not (mt (he x).mp (hn l hl))
    exact ((j.isUnit_rawMap s _).mpr h).ne_zero (congrFun e _)
  obtain ⟨a,ha⟩ := (locus_range x).ge hp
  obtain ⟨b,hb⟩ := (locus_range x).ge hq
  have hab : a ≠ b := fun e => hqp (hb.symm.trans ((congrArg j e.symm).trans ha))
  have hf := finiteZeros (j ≫ base K) (locus_dim x hx).le ht hzero
  have pos (z : C) (hz : j z ∈ l.carrier) : 0 < (vanishing t z).toNat := by
    have h : ¬ IsUnit (t z) := fun h => (he _).mpr hz ((j.isUnit_rawMap s _).mp h)
    exact ENat.toNat_pos (mt (vanishing_eq_zero z).mp h) (hf.length z).ne
  have h₁ := pos a (by change incl x a ∈ _; rwa [ha])
  have h₂ := pos b (by change incl x b ∈ _; rwa [hb])
  have hle : (vanishing t a).toNat + (vanishing t b).toNat ≤ zeros t := by
    let A := insert a (insert b hf.finite.toFinset)
    have hs' : Function.support (fun z => (vanishing t z).toNat) ⊆ (A : Set C) :=
      fun _ hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hf.finite.mem_toFinset.mpr (fun e => hz (congrArg ENat.toNat e))))
    change _ ≤ ∑ᶠ z : C, (vanishing t z).toNat
    rw [finsum_eq_sum_of_support_subset _ hs',
      ← Finset.sum_pair (f := fun z => (vanishing t z).toNat) hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp [A]) (fun _ _ _ => Nat.zero_le _)
  change 2 ≤ degree (j.lineMap (hyperplane K))
  rw [degree_eq_zeros (j ≫ base K) (locus_dim x hx) ht hzero]
  exact_mod_cast (by omega : 2 ≤ zeros t)

end DML.ProjectivePlane
