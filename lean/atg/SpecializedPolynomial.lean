module

public import Specializations

/-! Coefficientwise evaluation is eventually compatible with every fixed
polynomial identity. No ring map from a transcendental field to an algebraic
one is assumed. -/
@[expose] public noncomputable section
namespace DML.Specialization.Tests
open Filter Polynomial

variable {K L : Type} [Field K] [Field L] [CharZero L] (s : Tests K L)

def poly (i : s.I) (P : K[X]) : L[X] :=
  form (n := P.natDegree) (fun j => s.e i (P.coeff j.val))

theorem degree_le (i : s.I) (P : K[X]) : (s.poly i P).natDegree ≤ P.natDegree :=
  form_degree _

theorem coeff (P : K[X]) : ∀ᶠ i in s.large, ∀ j, (s.poly i P).coeff j = s.e i (P.coeff j) := by
  filter_upwards [s.zero] with i h
  intro j
  by_cases hj : j ≤ P.natDegree
  · exact form_coeff _ ⟨j,Nat.lt_succ_of_le hj⟩
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (s.degree_le i P) (not_le.mp hj)),
    coeff_eq_zero_of_natDegree_lt (not_le.mp hj),h]

theorem leading {P : K[X]} (hp : P ≠ 0) :
    ∀ᶠ i in s.large, (s.poly i P).coeff P.natDegree ≠ 0 := by
  filter_upwards [s.coeff P,s.ne_zero (leadingCoeff_ne_zero.mpr hp)] with i h hn
  rwa [h, coeff_natDegree]

theorem degree (P : K[X]) : ∀ᶠ i in s.large, (s.poly i P).natDegree = P.natDegree := by
  by_cases hp : P = 0
  · exact Eventually.of_forall fun i => le_antisymm (s.degree_le _ _) (by simp [hp])
  filter_upwards [s.leading hp] with i h
  exact natDegree_eq_of_le_of_coeff_ne_zero (s.degree_le _ _) h

theorem poly_ne_zero {P : K[X]} (hp : P ≠ 0) : ∀ᶠ i in s.large, s.poly i P ≠ 0 := by
  filter_upwards [s.leading hp] with i h
  exact fun e => h (by rw [e,coeff_zero])

theorem monic {P : K[X]} (hp : P.Monic) : ∀ᶠ i in s.large, (s.poly i P).Monic := by
  filter_upwards [s.degree P,s.coeff P,s.one] with i hd h ho
  change (s.poly i P).coeff (s.poly i P).natDegree = 1
  rw [hd,h,coeff_natDegree,hp.leadingCoeff,ho]

theorem poly_zero : ∀ᶠ i in s.large, s.poly i 0 = 0 := by
  filter_upwards [s.coeff 0,s.zero] with i h hz
  ext j
  rw [h,coeff_zero,hz,coeff_zero]

theorem poly_one : ∀ᶠ i in s.large, s.poly i 1 = 1 := by
  filter_upwards [s.coeff 1,s.zero,s.one] with i h hz ho
  ext j
  rw [h,coeff_one,coeff_one]
  split <;> assumption

theorem poly_add (P Q : K[X]) :
    ∀ᶠ i in s.large, s.poly i (P+Q) = s.poly i P + s.poly i Q := by
  let d := max P.natDegree Q.natDegree
  have hh := eventually_all.mpr (fun j : Fin (d+1) => s.add (P.coeff j) (Q.coeff j))
  filter_upwards [s.coeff (P+Q),s.coeff P,s.coeff Q,hh] with i h hp hq he
  apply (ext_iff_natDegree_le ((s.degree_le i _).trans (natDegree_add_le P Q))
    ((natDegree_add_le ..).trans (max_le_max (s.degree_le i P) (s.degree_le i Q)))).mpr
  intro j hj
  rw [h,coeff_add,coeff_add,hp,hq]
  exact he ⟨j,Nat.lt_succ_of_le hj⟩

theorem poly_mul (P Q : K[X]) :
    ∀ᶠ i in s.large, s.poly i (P*Q) = s.poly i P * s.poly i Q := by
  let d := P.natDegree + Q.natDegree
  have hh (j : Fin (d+1)) : ∀ᶠ i in s.large, s.e i ((P*Q).coeff j) =
      ∑ k ∈ Finset.antidiagonal j.val, s.e i (P.coeff k.1) * s.e i (Q.coeff k.2) := by
    rw [coeff_mul]
    have ht := (eventually_all_finite (Finset.antidiagonal j.val).finite_toSet).mpr
      (fun k _ => s.mul (P.coeff k.1) (Q.coeff k.2))
    filter_upwards [s.sum (Finset.antidiagonal j.val)
      (fun k => P.coeff k.1 * Q.coeff k.2),ht] with i h ht'
    exact h.trans (Finset.sum_congr rfl ht')
  filter_upwards [s.coeff (P*Q),s.coeff P,s.coeff Q,eventually_all.mpr hh] with i h hp hq he
  apply (ext_iff_natDegree_le ((s.degree_le i _).trans natDegree_mul_le)
    (natDegree_mul_le.trans (Nat.add_le_add (s.degree_le i P) (s.degree_le i Q)))).mpr
  intro j hj
  simp only [h,coeff_mul,hp,hq]
  simpa only [coeff_mul] using he ⟨j,Nat.lt_succ_of_le hj⟩

theorem coprime {P Q : K[X]} (hc : IsCoprime P Q) :
    ∀ᶠ i in s.large, IsCoprime (s.poly i P) (s.poly i Q) := by
  obtain ⟨a,b,h⟩ := hc
  filter_upwards [s.poly_mul a P,s.poly_mul b Q,s.poly_add (a*P) (b*Q),s.poly_one]
    with i ha hb he ho
  exact ⟨s.poly i a,s.poly i b,by rw [← ha,← hb,← he,h,ho]⟩

end DML.Specialization.Tests
