module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DML.Eigen
open Set

private def pairMon {A : Type} [CommRing A] (P Q : A) (n : ℕ) (i : Fin (n+1)) : A :=
  P ^ (i:ℕ) * Q ^ (n - i)

private theorem pair_pow_le {A : Type} [CommRing A] (P Q : A) (n : ℕ) :
    (Ideal.span {P,Q})^n ≤ Ideal.span (Set.range (pairMon P Q n)) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : A) ∈ Ideal.span (Set.range (pairMon P Q 0)) := by
      apply Ideal.subset_span
      exact ⟨0, by simp [pairMon]⟩
    exact le_top.trans_eq ((Ideal.eq_top_iff_one _).mpr h1).symm
  | succ n ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih le_rfl).trans ?_
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨a,⟨i,rfl⟩,b,hb,rfl⟩
    rcases (Set.mem_insert_iff.mp hb) with hb | hb
    · subst b
      apply Ideal.subset_span
      refine ⟨⟨i.val+1, by omega⟩,?_⟩
      have hi : n+1-(i.val+1) = n-i.val := by omega
      simp only [pairMon, hi, pow_succ]
      ring
    · rw [Set.mem_singleton_iff] at hb
      subst b
      apply Ideal.subset_span
      refine ⟨⟨i.val, by omega⟩,?_⟩
      have hi : n+1-i.val = (n-i.val)+1 := by omega
      simp only [pairMon, hi, pow_succ]
      ring

set_option backward.isDefEq.respectTransparency false in
private theorem pair_layer {A : Type} [CommRing A] (P Q : A) (n : ℕ) :
    ∃ f : (Fin (n+1) → A ⧸ Ideal.span {P,Q}) →ₗ[A]
        A ⧸ (Ideal.span {P,Q})^(n+1),
      ∀ a ∈ (Ideal.span {P,Q})^n,
        (Ideal.Quotient.mk _ a) ∈ f.range := by
  classical
  let I : Ideal A := Ideal.span {P,Q}
  change ∃ f : (Fin (n+1) → A ⧸ I) →ₗ[A] A ⧸ I^(n+1),
    ∀ a ∈ I^n, (Ideal.Quotient.mk _ a) ∈ f.range
  have hp : P ∈ I := Ideal.subset_span (by simp)
  have hq : Q ∈ I := Ideal.subset_span (by simp)
  have hm (i : Fin (n+1)) : pairMon P Q n i ∈ I^n := by
    have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow hp i.val)
      (Ideal.pow_mem_pow hq (n-i.val))
    rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)] at hh
    exact hh
  let f₀ (i : Fin (n+1)) : A →ₗ[A] A ⧸ I^(n+1) :=
    (I^(n+1)).mkQ.comp (LinearMap.mulRight A (pairMon P Q n i))
  have hf₀ (i : Fin (n+1)) : I ≤ (f₀ i).ker := by
    intro a ha
    change (Ideal.Quotient.mk _ (a * pairMon P Q n i)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_succ']
    exact Ideal.mul_mem_mul ha (hm i)
  let fᵢ (i : Fin (n+1)) : (A ⧸ I) →ₗ[A] A ⧸ I^(n+1) := I.liftQ (f₀ i) (hf₀ i)
  let f : (Fin (n+1) → A ⧸ I) →ₗ[A] A ⧸ I^(n+1) :=
    ∑ i : Fin (n+1), (fᵢ i).comp (LinearMap.proj i)
  have hf (i : Fin (n+1)) : (Ideal.Quotient.mk (I^(n+1))) (pairMon P Q n i) ∈ f.range := by
    refine ⟨Pi.single i (1 : A ⧸ I),?_⟩
    dsimp [f]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_apply, apply_ite,
      map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (I.liftQ (f₀ i) (hf₀ i)) (Submodule.Quotient.mk 1) = _
    rw [Submodule.liftQ_apply]
    change (Ideal.Quotient.mk _ (1 * pairMon P Q n i)) = _
    rw [one_mul]
  refine ⟨f,?_⟩
  have hle : I^n ≤ (f.range).comap (I^(n+1)).mkQ := by
    refine (pair_pow_le P Q n).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact hf i
  intro a ha
  exact hle ha

set_option backward.isDefEq.respectTransparency false in
theorem pair_powers {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (P Q : A) [FiniteDimensional K (A ⧸ Ideal.span {P,Q})] (n : ℕ) :
    FiniteDimensional K (A ⧸ (Ideal.span {P,Q})^n) ∧
      2 * Module.finrank K (A ⧸ (Ideal.span {P,Q})^n) ≤
        n*(n+1)*Module.finrank K (A ⧸ Ideal.span {P,Q}) := by
  classical
  let I : Ideal A := Ideal.span {P,Q}
  change FiniteDimensional K (A ⧸ I^n) ∧
    2 * Module.finrank K (A ⧸ I^n) ≤ n*(n+1)*Module.finrank K (A ⧸ I)
  have : FiniteDimensional K (A ⧸ I) := inferInstance
  induction n with
  | zero =>
    have : Subsingleton (A ⧸ I^0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; simp⟩
  | succ n ih =>
    have : FiniteDimensional K (A ⧸ I^n) := ih.1
    have hle : I^(n+1) ≤ I^n := Ideal.pow_le_pow_right (Nat.le_succ n)
    let π := (Ideal.Quotient.factorₐ K hle).toLinearMap
    have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hle
    obtain ⟨sec,hsec⟩ := LinearMap.exists_rightInverse_of_surjective π
      (LinearMap.range_eq_top.mpr hπ)
    obtain ⟨f,hf⟩ := pair_layer P Q n
    change ∀ a ∈ I^n, (Ideal.Quotient.mk _ a) ∈ f.range at hf
    let g : (A ⧸ I^n) × (Fin (n+1) → A ⧸ I) →ₗ[K] A ⧸ I^(n+1) :=
      sec.comp (LinearMap.fst K _ _) + (f.restrictScalars K).comp (LinearMap.snd K _ _)
    have hg : Function.Surjective g := by
      intro z
      let z' := z - sec (π z)
      have hz' : π z' = 0 := by
        dsimp [z']
        rw [map_sub, show π (sec (π z)) = π z from DFunLike.congr_fun hsec _, sub_self]
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective z'
      have ha' : a ∈ I^n := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hh := congrArg π ha
        change (Ideal.Quotient.mk (I^n)) a = π z' at hh
        rwa [hz'] at hh
      obtain ⟨b,hb⟩ := hf a ha'
      refine ⟨(π z,b),?_⟩
      change sec (π z) + f b = z
      rw [hb, ha]
      dsimp [z']
      abel
    have : FiniteDimensional K (A ⧸ I^(n+1)) := Module.Finite.of_surjective g hg
    have hb := LinearMap.finrank_le_finrank_of_surjective hg
    rw [Module.finrank_prod, Module.finrank_pi_fintype] at hb
    simp at hb
    refine ⟨inferInstance,?_⟩
    have hi := ih.2
    nlinarith only [hb,hi]

end DML.Eigen
