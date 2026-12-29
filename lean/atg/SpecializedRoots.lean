module

public import SpecializedBounds

/-! Specialize a separable monic polynomial without losing any distinct roots.
The filter above the base tests all of its roots, including all conjugates. -/
@[expose] public noncomputable section
namespace DML.Specialization.Tests
open Filter Polynomial Set

variable {K L : Type} [Field K] [Field L] [CharZero L] (s : Tests K L)

theorem nat (n : ℕ) : ∀ᶠ i in s.large, s.e i (n : K) = (n : L) := by
  induction n with
  | zero => simpa using s.zero
  | succ n ih =>
    filter_upwards [s.add n 1,ih,s.one] with i h hi ho
    rw [Nat.cast_succ,h,hi,ho,Nat.cast_succ]

theorem poly_derivative (P : K[X]) :
    ∀ᶠ i in s.large, s.poly i (derivative P) = derivative (s.poly i P) := by
  have h (j : Fin (P.natDegree+1)) : ∀ᶠ i in s.large,
      s.e i ((derivative P).coeff j.val) = s.e i (P.coeff (j.val+1)) * (j.val+1 : L) := by
    rw [coeff_derivative,← Nat.cast_succ]
    filter_upwards [s.mul (P.coeff (j.val+1)) ((j.val+1 : ℕ) : K),s.nat (j.val+1)] with i hi hn
    rw [hi,hn,Nat.cast_succ]
  filter_upwards [s.coeff (derivative P),s.coeff P,eventually_all.mpr h] with i hd hp he
  have ha := (s.degree_le i (derivative P)).trans
    ((natDegree_derivative_le P).trans (Nat.sub_le _ _))
  have hb := (natDegree_derivative_le (s.poly i P)).trans
    ((Nat.sub_le _ _).trans (s.degree_le i P))
  apply (ext_iff_natDegree_le ha hb).mpr
  intro j hj
  rw [hd,coeff_derivative (s.poly i P),hp]
  exact he ⟨j,Nat.lt_succ_of_le hj⟩

theorem separable {P : K[X]} (h : P.Separable) :
    ∀ᶠ i in s.large, (s.poly i P).Separable := by
  filter_upwards [s.poly_derivative P,s.coprime (show IsCoprime P (derivative P) from h)]
    with i hd hc
  rw [hd] at hc
  exact hc

theorem roots [IsAlgClosed L] {P : K[X]} (hm : P.Monic) (hs : P.Separable)
    {n : ℕ} (hd : P.natDegree = n) :
    ∀ᶠ i in s.large, ∃ t : Fin n → L, Function.Injective t ∧
      ∀ j, (s.poly i P).IsRoot (t j) := by
  classical
  filter_upwards [s.monic hm,s.separable hs,s.degree P] with i hi h h'
  let u := (s.poly i P).roots.toFinset
  have hu : Fintype.card u = n := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots h),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,h',hd]
  let f := (Fintype.equivFinOfCardEq hu).symm
  exact ⟨fun j => (f j).val,fun _ _ e => f.injective (Subtype.ext e),fun j =>
    (mem_roots hi.ne_zero).mp (Multiset.mem_toFinset.mp (f j).property)⟩

def above (P : K[X]) : Filter (s.I × L) :=
  s.large.bind fun i => 𝓟 {y | y.1 = i ∧ (s.poly i P).IsRoot y.2}

theorem above_iff {P : K[X]} {p : s.I × L → Prop} :
    (∀ᶠ y in s.above P, p y) ↔ ∀ᶠ i in s.large, ∀ t, (s.poly i P).IsRoot t → p (i,t) := by
  simp only [above,eventually_bind,eventually_principal,mem_ofPred_eq]
  apply eventually_congr
  exact Eventually.of_forall fun i => ⟨fun h t ht => h (i,t) ⟨rfl,ht⟩,by
    rintro h ⟨j,t⟩ ⟨e,ht⟩
    change j = i at e
    subst j
    exact h t ht⟩

theorem above_proper [IsAlgClosed L] {P : K[X]} (hm : P.Monic) (hs : P.Separable)
    (hd : 0 < P.natDegree) : (s.above P).NeBot := by
  refine ⟨fun h => ?_⟩
  have hf : ∀ᶠ _ in s.above P, False := by rw [h]; simp
  obtain ⟨i,hi,t,_,ht⟩ := ((s.above_iff.mp hf).and (s.roots hm hs rfl)).exists
  exact hi _ (ht ⟨0,hd⟩)

end DML.Specialization.Tests
