import BoundaryRepeat

/-! On infinitely many layers every source value either vanishes
or maps to zero. All values must therefore lie on the periodic
orbit of zero. -/
namespace DML.Ramification
open Set Function Filter

theorem repeated_residue {K : Type} [Field K] (P : K → K)
    (hfin : (P ⁻¹' {0}).Finite)
    (A : ℕ → Type) (T : ∀ i, Set (A i)) (hne : ∀ i, (T i).Nonempty)
    (r : ∀ i, A i → K) (g : ∀ i, A (i+1) → A i)
    (himg : ∀ i, g i '' T (i+1) = T i)
    (hstep : ∀ i, ∀ z ∈ T (i+1), r i (g i z) = P (r (i+1) z))
    (hhit : ∃ᶠ i in atTop, ∀ z ∈ T (i+1), r (i+1) z = 0 ∨ r i (g i z) = 0) :
    ∃ n : ℕ, 0 < n ∧ P^[n] 0 = 0 ∧ ∀ i, ∀ z ∈ T i, ∃ k : ℕ, P^[k] 0 = r i z := by
  let S (i : ℕ) := r i '' T i
  have hs (i : ℕ) : P '' S (i+1) = S i := by
    unfold S
    rw [image_image,← himg i,image_image]
    exact image_congr fun z hz => (hstep i z hz).symm
  have hfre : ∃ᶠ i in atTop, S i ⊆ insert 0 (P ⁻¹' {0}) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨i,hi,h⟩ := frequently_atTop.mp hhit N
    refine ⟨i+1,by omega,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (h z hz).imp id fun he => (hstep i z hz).symm.trans he
  obtain ⟨n,hn,hper⟩ := boundary_repeat P S hs (hfin.insert 0) hfre
  have lift (i k : ℕ) : P^[k] '' S (i+k) = S i := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc,iterate_succ,image_comp,hs,ih]
  have hback (i : ℕ) (x : K) (hx : x ∈ S i) : ∃ k : ℕ, P^[k] 0 = x := by
    obtain ⟨j,hj,h⟩ := frequently_atTop.mp hhit i
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := (lift i (a+1)).ge hx
    rcases h z hz with hzero|hzero
    · exact ⟨a+1,by rw [← hzero]; exact he⟩
    · exact ⟨a,by rw [← hzero,hstep (i+a) z hz,← iterate_succ_apply]; exact he⟩
  refine ⟨n,hn,?_,fun i z hz => hback i _ (mem_image_of_mem _ hz)⟩
  obtain ⟨i,hi⟩ := hhit.exists
  obtain ⟨z,hz⟩ := hne (i+1)
  rcases hi z hz with h|h
  · exact (hper (i+1)).2 0 ⟨z,hz,h⟩
  exact (hper i).2 0 ⟨g i z,(himg i).le (mem_image_of_mem _ hz),h⟩

end DML.Ramification
