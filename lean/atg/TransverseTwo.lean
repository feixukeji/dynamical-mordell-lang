import RayOrderStep
import SlowAttraction

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML
open DML.Ramification DML.Extension

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
theorem transverse_two {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p q : space K} (hcy : p ∈ maximalCycles f 2) (hfp : f p = q) (hfq : f q = p)
    (hdp : ¬ FullAt f p) (hdq : ¬ FullAt f q)
    (l m L M : Line K) (hlp : p ∈ l.carrier) (hmq : q ∈ m.carrier)
    (hL : (⇑f) ⁻¹' L.carrier = l.carrier) (hM : (⇑f) ⁻¹' M.carrier = m.carrier)
    (hLm : L.carrier ≠ m.carrier) (hMl : M.carrier ≠ l.carrier) : False := by
  classical
  have hc := (maximal_subset f 2 hcy).1
  have hs : Sole f p := sole_of_exceptional (maximal_subset f 2 hcy)
  have hsq : Sole f q := by
    apply sole_of_exceptional
    rw [← hfp]
    simpa using exceptional_stable f (maximal_subset f 2 hcy) 1
  have he (n : ℕ) : (⇑f)^[2*n] p = p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2*n.succ = 2*n+2 by omega, iterate_add_apply]
      simpa [Function.iterate_succ_apply, hfp, hfq] using ih
  have ho (n : ℕ) : (⇑f)^[2*n+1] p = q := by
    rw [iterate_succ_apply', he, hfp]
  have hr (n : ℕ) : morphismIterate f (n+1) = morphismIterate f n ≫ f := by
    have hh := (iterate_add_hom f n 1).symm
    rw [show morphismIterate f 1 = f by simp [morphismIterate]] at hh
    exact hh
  have step {n : ℕ} {v : space K} {a b t : Line K}
      (h : RayOrderAt (morphismIterate f n) p a 1)
      (hv : (⇑f)^[n] p = v) (hsv : Sole f v) (hdv : ¬ FullAt f v)
      (hb : (⇑f) ⁻¹' b.carrier = a.carrier) (ht : f v ∈ t.carrier)
      (hbt : b.carrier ≠ t.carrier) :
      RayOrderAt (morphismIterate f (n+1)) p t 1 := by
    have hv' : morphismIterate f n p = v := (iterate_apply f n p).trans hv
    rw [hr]
    exact h.transverse hf hp (by decide) (hv' ▸ hsv) (hv' ▸ hdv) hb
      (by rw [hv']; exact ht) hbt
  have rays (n : ℕ) : RayOrderAt (morphismIterate f (2*n)) p l 1 ∧
      RayOrderAt (morphismIterate f (2*n+1)) p m 1 := by
    induction n with
    | zero =>
      have h0 : RayOrderAt (morphismIterate f (2*0)) p l 1 := by
        simpa [morphismIterate] using (ray_begin hc hlp)
      exact ⟨h0,step h0 (he 0) hs hdp hL (hfp.symm ▸ hmq) hLm⟩
    | succ n ih =>
      have h0 : RayOrderAt (morphismIterate f (2*n.succ)) p l 1 := by
        rw [show 2*n.succ = (2*n+1)+1 by omega]
        exact step ih.2 (ho n) hsq hdq hM (hfq.symm ▸ hlp) hMl
      exact ⟨h0,step h0 (he n.succ) hs hdp hL (hfp.symm ▸ hmq) hLm⟩
  have bad (k : ℕ) : ¬ localIdeal f p k ≤ maximalIdeal ((space K).Os p)^2 := by
    obtain ⟨n,hn | hn⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2,by omega⟩
    · subst k
      exact (rays n).1.defect
    · subst k
      exact (rays n).2.defect
  apply slow_quadratic_three f hf hp hcy
  intro n hh
  apply bad (3*n)
  exact hh.trans (Ideal.pow_le_pow_right (by have := pow_pos (by decide : 0 < (2:ℕ)) n; omega))

end DML.ProjectivePlane
