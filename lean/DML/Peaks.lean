module

public import DML.Height
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Order.Compact

/-! Selecting uniformly bounded backward height ratios in the λ > δ branch.
Use record heights just before a drop, or the original visits on a monotone tail. -/
@[expose] public section
namespace DML.Height
open Filter
open scoped Topology

variable {h : ℕ → ℝ}

theorem late_record (ht : Tendsto h atTop atTop) (N : ℕ) :
    ∃ m > N, ∀ i ≤ m, h i ≤ h m := by
  obtain ⟨k,_,hk⟩ := (Finset.range (N+1)).exists_max_image h
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨l,hl⟩ := (ht.eventually (eventually_gt_atTop (h k))).exists
  obtain ⟨m,hm,hmax⟩ := (Finset.range (l+1)).exists_max_image h
    ⟨l,Finset.mem_range.mpr (by omega)⟩
  have hlm := hmax l (Finset.mem_range.mpr (by omega))
  rw [Finset.mem_range] at hm
  refine ⟨m,?_,fun i hi => hmax i (Finset.mem_range.mpr (by omega))⟩
  exact lt_of_not_ge fun hn => (hl.trans_le hlm).not_ge (hk m (Finset.mem_range.mpr (by omega)))

theorem peaks (ht : Tendsto h atTop atTop) (hd : ∃ᶠ n in atTop, h (n+1) < h n) :
    ∃ᶠ n in atTop, h (n+2) < h (n+1) ∧ ∀ i ≤ n+1, h i ≤ h (n+1) := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨m,hm,hrec⟩ := late_record ht N
  have ex : ∃ j, m ≤ j ∧ h (j+1) < h j := frequently_atTop.mp hd m
  let j := Nat.find ex
  have hj : m ≤ j ∧ h (j+1) < h j := Nat.find_spec ex
  have hh (t : ℕ) (hmt : m ≤ t) (htj : t ≤ j) : ∀ i ≤ t, h i ≤ h t := by
    induction t,hmt using Nat.le_induction with
    | base => exact hrec
    | succ t hm' ih =>
      have hstep : h t ≤ h (t+1) := le_of_not_gt
        (fun hlt => Nat.find_min ex (show t < j by omega) ⟨hm',hlt⟩)
      intro i hi
      rcases eq_or_lt_of_le hi with e|e
      · exact e ▸ le_rfl
      · exact (ih (by omega) i (by omega)).trans hstep
  refine ⟨j-1,by omega,?_⟩
  rw [show j-1+2 = j+1 by omega,show j-1+1 = j by omega]
  exact ⟨hj.2,hh j hj.1 le_rfl⟩

theorem choose_visits {A E : ℕ → Prop} (ha : ∃ᶠ n in atTop, A n)
    (ht : Tendsto h atTop atTop) (hp : ∀ i, 0 < h i) {M D L C : ℝ}
    (hm : ∀ i, h (i+1) ≤ M*h i) (hd : 0 < D) (hl : D+1 < L)
    (hr : ∀ n, ¬ E n → L*h (n+1) ≤ h (n+2) + D*h n + C) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ((∀ᶠ n in (U : Filter ℕ), A n) ∨ (∀ᶠ n in (U : Filter ℕ), E n)) ∧
      ∀ᶠ n in (U : Filter ℕ), ∀ i ≤ n, h i ≤ max 1 M * h n := by
  have select : ∃ᶠ n in atTop, (A n ∨ E n) ∧ ∀ i ≤ n, h i ≤ max 1 M * h n := by
    by_cases hdrop : ∃ᶠ n in atTop, h (n+1) < h n
    · have hg : 0 < L-(D+1) := by linarith
      have hc := ((ht.comp (tendsto_add_atTop_nat 1)).eventually
        (eventually_gt_atTop (C / (L-(D+1)))))
      apply ((peaks ht hdrop).and_eventually hc).mono
      rintro n ⟨⟨hfall,hmax⟩,hn⟩
      change C / (L-(D+1)) < h (n+1) at hn
      refine ⟨Or.inr ?_, fun i hi => (hmax i (by omega)).trans
        ((hm n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp n).le))⟩
      by_contra he
      linarith [hr n he,(div_lt_iff₀ hg).mp hn,
        mul_le_mul_of_nonneg_left (hmax n (by omega)) hd.le]
    · obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hdrop)
      obtain ⟨m,hm',hrec⟩ := late_record ht N
      apply (ha.and_eventually (eventually_ge_atTop m)).mono
      rintro n ⟨hn,hge⟩
      refine ⟨Or.inl hn,fun i hi => le_trans ?_
        (le_mul_of_one_le_left (hp _).le (le_max_left _ _))⟩
      clear hn
      induction n,hge using Nat.le_induction with
      | base => exact hrec i hi
      | succ n hmn ih =>
        rcases eq_or_lt_of_le hi with e|e
        · exact e ▸ le_rfl
        · exact (ih (by omega)).trans (le_of_not_gt (hN n (by omega)))
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le _ (h := frequently_iff_neBot.mp select)
  have h := le_principal_iff.mp (hU.trans inf_le_right)
  exact ⟨U,hU.trans inf_le_left,Ultrafilter.eventually_or.mp
    (mem_of_superset h fun _ hn => hn.1),mem_of_superset h fun _ hn => hn.2⟩

end DML.Height
