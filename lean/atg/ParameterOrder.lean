module

public import InitialMonomial
public import ParameterCancel

/-! Exact multiplication and power rules for maximal-ideal order on
a two-dimensional regular local ring. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

variable {R : Type} [CommRing R] [IsLocalRing R] {x y : R}
    (he : maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y})

include he in
theorem exists_initial {a : R} {n : ℕ} (ha : a ∈ maximalIdeal R ^ n)
    (hn : a ∉ maximalIdeal R ^ (n+1)) : Initial x y a n := by
  have hx : x ∈ maximalIdeal R := he.ge (Ideal.mem_sup_left (Ideal.subset_span rfl))
  have hy : y ∈ maximalIdeal R := he.ge (Ideal.mem_sup_right (Ideal.subset_span rfl))
  induction n generalizing a with
  | zero =>
    rw [zero_add,pow_one] at hn
    exact Initial.one x y (notMem_maximalIdeal.mp hn)
  | succ n ih =>
    obtain ⟨b,c,hb,he'⟩ := parameter_split he n ha
    by_cases hc : IsUnit c
    · refine ⟨0,n+1,c,a,by omega,hc,ha,by simp,?_⟩
      rw [he',add_sub_cancel_right]
      exact dvd_mul_right _ _
    have hd : a - x*b ∈ maximalIdeal R ^ (n+1+1) := by
      rw [he',add_sub_cancel_left,pow_succ']
      exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr hc) (Ideal.pow_mem_pow hy _)
    refine (ih hb ?_).raise hx hd
    intro hm
    apply hn
    have hh := Ideal.mul_mem_mul hx hm
    rw [← pow_succ'] at hh
    exact (sub_add_cancel a (x*b)) ▸ add_mem hd hh

variable [IsDomain R] (hx : Prime x) (hne : ¬ x ∣ y)
include he hx hne

theorem cancel_many (p n : ℕ) {a : R} (h : x^p * a ∈ maximalIdeal R ^ (p+n)) :
    a ∈ maximalIdeal R ^ n := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    apply ih
    rw [pow_succ',mul_assoc,Nat.succ_add] at h
    exact cancel_parameter hx hne he _ h

theorem Initial.exact_order {a : R} {n : ℕ} (h : Initial x y a n) :
    a ∉ maximalIdeal R ^ (n+1) := by
  obtain ⟨p,q,u,b,rfl,hu,_,ha,hd⟩ := h
  intro hit
  have hm : x^p*b ∈ maximalIdeal R ^ (p+(q+1)) := by
    rw [← Nat.add_assoc]
    simpa only [sub_sub_cancel] using sub_mem hit ha
  have hb := cancel_many he hx hne p _ hm
  apply pure_power_order hx hne he q hu
  have h₁ : b - u * y^q ∈ Ideal.span {x} := Ideal.mem_span_singleton.mpr hd
  exact (sub_sub_cancel b (u*y^q)) ▸ sub_mem (Ideal.mem_sup_right hb) (Ideal.mem_sup_left h₁)

omit he hx hne in
theorem surface_power_order {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R] (hd : embeddingDim R = 2)
    {a : R} {n : ℕ} (ha : a ∉ maximalIdeal R ^ (n+1)) (m : ℕ) :
    a^m ∉ maximalIdeal R ^ (n*m+1) := by
  obtain ⟨u,v,hu,_,hne,he⟩ := regular_pair hd
  have hm : u ∈ maximalIdeal R := he.ge (Ideal.mem_sup_left (Ideal.subset_span rfl))
  induction n with
  | zero =>
    rw [zero_add,pow_one] at ha
    rw [zero_mul,zero_add,pow_one]
    exact notMem_maximalIdeal.mpr ((notMem_maximalIdeal.mp ha).pow m)
  | succ n ih =>
    by_cases hb : a ∈ maximalIdeal R ^ (n+1)
    · exact Initial.exact_order he hu hne ((exists_initial he hb ha).pow hm m)
    exact fun h => ih hb (Ideal.pow_le_pow_right
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.le_succ n))) h)

end DML.Ramification
