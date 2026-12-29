import SingletonGeometry
import FullCycles

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension

private theorem orbit_full {K : Type} [Field K] {f : space K ⟶ space K} {p : space K}
    (h : ∀ k : ℕ, FullAt f ((⇑f)^[k] p)) (n k : ℕ) :
    fibreIdeal (morphismIterate f n) ((⇑f)^[k] p) ≤
      maximalIdeal ((space K).Os ((⇑f)^[k] p))^(2^n) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, pow_one]
    exact map_maximalIdeal_le _
  | succ n ih =>
    let z := (⇑f)^[k] p
    have hf : fibreIdeal f z ≤ maximalIdeal ((space K).Os z)^2 := full_fibre_iff.mp (h k)
    have hi : fibreIdeal (morphismIterate f n) (f z) ≤
        maximalIdeal ((space K).Os (f z))^(2^n) := by
      change fibreIdeal (morphismIterate f n) (f ((⇑f)^[k] p)) ≤ _
      rw [← iterate_succ_apply' (⇑f) k p]
      exact ih (k+1)
    change fibreIdeal (morphismIterate f (n+1)) z ≤ _
    rw [iterate_first, fibre_comp, pow_succ', pow_mul]
    calc
      _ ≤ ((maximalIdeal ((space K).Os (f z)))^(2^n)).map (f.mapOs z) :=
        Ideal.map_mono hi
      _ = ((maximalIdeal ((space K).Os (f z))).map (f.mapOs z))^(2^n) := Ideal.map_pow ..
      _ ≤ (maximalIdeal ((space K).Os z)^2)^(2^n) := pow_le_pow_left' hf _
      _ = _ := by rw [← pow_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem exists_nonfull_cycle {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p : space K} (hp' : p ∈ maximalCycles f 2) (hs : StrictReturns f p 2) :
    ∃ k : ℕ, (⇑f)^[k] p ∈ maximalCycles f 2 ∧
      (⇑f)^[k] p ∈ exceptionalPoints f ∧ ¬ FullAt f ((⇑f)^[k] p) := by
  classical
  have := integral K
  have := (rank_two (base K) (surface K)).smooth
  have : IsProjective (base K) := inferInstance
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by
    rw [(rank_two (base K) (surface K)).rdim, (rank_two (base K) (surface K)).rdim])
  have hr := polarized_rank (base K) (surface K) f hf (ample K) (by decide : 1 < 2) hp
  have hm (k : ℕ) : (⇑f)^[k] p ∈ maximalCycles f 2 := by
    induction k with
    | zero => exact hp'
    | succ k ih =>
      rw [iterate_succ_apply']
      exact maximal_forward f (base K) (surface K) (by decide) hr ih
  by_contra hn
  have hfull (k : ℕ) : FullAt f ((⇑f)^[k] p) := by
    by_contra hk
    exact hn ⟨k,hm k,maximal_subset f 2 (hm k),hk⟩
  obtain ⟨_,a,ha,hfix,_,_⟩ := hp'
  have hh := orbit_full hfull a 0
  exact hs a ha hfix hh

theorem exists_nonfull_cycle_with {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p : space K} (hp' : p ∈ maximalCycles f 2) (hs : StrictReturns f p 2)
    (P : space K → Prop) (hP : ∀ k : ℕ, P ((⇑f)^[k] p)) :
    ∃ (x : space K) (k : ℕ), x = (⇑f)^[k] p ∧ x ∈ maximalCycles f 2 ∧
      x ∈ exceptionalPoints f ∧ ¬ FullAt f x ∧ P x := by
  obtain ⟨k,hk,he,hn⟩ := exists_nonfull_cycle hf hp hp' hs
  exact ⟨_,k,rfl,hk,he,hn,hP k⟩

end DML.ProjectivePlane
