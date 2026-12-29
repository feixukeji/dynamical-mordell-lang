module

public import ShiftHomogeneous
public import PairColength
public import HyperplaneDivision
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem Axes.restrict_injective_homogeneous {K : Type} [Field K] (u : Axes K)
    {n : ℕ} {P Q : Form K} (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous n)
    (he : u.restrict P = u.restrict Q) : P = Q := by
  let F := FractionRing (Form K)
  let f : Form K →+* F := (algebraMap (Form K) F)
  let g : Poly K →+* F := (MvPolynomial.aeval (fun j =>
    f (X (u.idx j)) / f (X u.i) - f (C (u.c j))) : Poly K →ₐ[K] F).toRingHom
  have hc (c : K) : f (C c) = g (C c) := by
    change f (C c) = (MvPolynomial.aeval _ : Poly K →ₐ[K] F) (C c)
    rw [aeval_C]
    rfl
  have hn : f (X u.i) ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Form K) F)).mpr (X_ne_zero _)
  have hv (j) : g (X j) = f (X (u.idx j)) / f (X u.i) - g (C (u.c j)) := by
    simp only [g, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
    change _ = _ - g (C (u.c j))
    rw [hc]
  apply IsFractionRing.injective (Form K) F
  change f P = f Q
  rw [u.scale hp f g hc hn hv, u.scale hq f g hc hn hv, he]

set_option backward.isDefEq.respectTransparency false in
theorem Axes.homogenize_dvd_of_restrict_dvd {K : Type} [Field K] (u : Axes K)
    {n : ℕ} {P : Form K} (hp : P.IsHomogeneous n) (hP : P ≠ 0)
    {D : Poly K} (hd : D ∣ u.restrict P) :
    u.homogenize D D.totalDegree ∣ P := by
  classical
  obtain ⟨B,hB⟩ := hd
  have hp' : u.restrict P ≠ 0 := by
    intro h
    apply hP
    apply u.restrict_injective_homogeneous hp (isHomogeneous_zero _ _ _)
    simpa using h
  have hd' : D ≠ 0 := fun h => hp' (by rw [h, zero_mul] at hB; exact hB)
  have hb' : B ≠ 0 := fun h => hp' (by rw [h, mul_zero] at hB; exact hB)
  have hn : D.totalDegree + B.totalDegree ≤ n := by
    have hh := (u.degree P).trans (le_of_eq (hp.totalDegree hP))
    rwa [hB, totalDegree_mul_of_isDomain hd' hb'] at hh
  have hb : B.totalDegree ≤ n - D.totalDegree := by omega
  refine ⟨u.homogenize B (n-D.totalDegree), ?_⟩
  apply u.restrict_injective_homogeneous hp
    (show (u.homogenize D D.totalDegree * u.homogenize B (n-D.totalDegree)).IsHomogeneous n by
      have hh := (u.homogenize_degree D le_rfl).mul (u.homogenize_degree B hb)
      simpa [Nat.add_sub_of_le (show D.totalDegree ≤ n by omega)] using hh)
  rw [map_mul, u.restrict_homogenize, u.restrict_homogenize, hB]

theorem Axes.restrict_relPrime {K : Type} [Field K] (u : Axes K)
    {n m : ℕ} {P Q : Form K} (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous m)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : IsRelPrime P Q) :
    IsRelPrime (u.restrict P) (u.restrict Q) := by
  intro D hd he
  have hh : IsUnit (u.homogenize D D.totalDegree) :=
    h (u.homogenize_dvd_of_restrict_dvd hp hP hd)
      (u.homogenize_dvd_of_restrict_dvd hq hQ he)
  have hh' : IsUnit (u.restrict (u.homogenize D D.totalDegree)) := hh.map u.restrict.toRingHom
  rwa [u.restrict_homogenize] at hh'

private theorem affine_common_finite_same_degree {K : Type} [Field K]
    (P Q : Poly K) (e : ℕ) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdP : P.totalDegree = e) (hdQ : Q.totalDegree = e) (h : IsRelPrime P Q) :
    {v : Fin 2 → K | MvPolynomial.eval v P = 0 ∧ MvPolynomial.eval v Q = 0}.Finite := by
  classical
  let I : Ideal (Poly K) := Ideal.span {P,Q}
  have : Module.Finite K (Poly K ⧸ I) := (DML.Eigen.pair_colength P Q e hP hQ hdP hdQ h).1
  let S := {v : Fin 2 → K | MvPolynomial.eval v P = 0 ∧ MvPolynomial.eval v Q = 0}
  have hv (v : S) (a : Poly K) (ha : a ∈ I) : MvPolynomial.eval v.val a = 0 := by
    have hi : I ≤ RingHom.ker (MvPolynomial.eval v.val) := by
      apply Ideal.span_le.mpr
      intro b hb
      rcases hb with rfl|hb
      · exact v.property.1
      · exact (show b = Q from hb) ▸ v.property.2
    exact hi ha
  let φ (v : S) : (Poly K ⧸ I) →ₐ[K] K :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval v.val) (by
      intro a ha
      simpa using hv v a ha)
  have hφ : Function.Injective φ := by
    intro v w hw
    apply Subtype.ext
    funext j
    have hh := DFunLike.congr_fun hw ((Ideal.Quotient.mk I) (MvPolynomial.X j))
    simpa [φ, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk] using hh
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ)

private theorem degree_pow_eq {K : Type} [Field K] (P : Poly K) (hP : P ≠ 0) (n : ℕ) :
    (P^n).totalDegree = n * P.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hP) hP, ih]; ring

theorem affine_common_finite {K : Type} [Field K] (P Q : Poly K)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : IsRelPrime P Q) :
    {v : Fin 2 → K | MvPolynomial.eval v P = 0 ∧ MvPolynomial.eval v Q = 0}.Finite := by
  classical
  by_cases hp : P.totalDegree = 0
  · have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp
    have hc : P.coeff 0 ≠ 0 := fun hc => hP (he.trans (by simp [hc]))
    have : {v : Fin 2 → K | MvPolynomial.eval v P = 0 ∧ MvPolynomial.eval v Q = 0} = ∅ := by
      ext v
      rw [he]
      simp [hc]
    rw [this]
    exact Set.finite_empty
  by_cases hq : Q.totalDegree = 0
  · have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq
    have hc : Q.coeff 0 ≠ 0 := fun hc => hQ (he.trans (by simp [hc]))
    have : {v : Fin 2 → K | MvPolynomial.eval v P = 0 ∧ MvPolynomial.eval v Q = 0} = ∅ := by
      ext v
      rw [he]
      simp [hc]
    rw [this]
    exact Set.finite_empty
  have hf := affine_common_finite_same_degree (P ^ Q.totalDegree) (Q ^ P.totalDegree)
    (P.totalDegree * Q.totalDegree) (pow_ne_zero _ hP) (pow_ne_zero _ hQ)
    (by rw [degree_pow_eq P hP, mul_comm]) (by rw [degree_pow_eq Q hQ])
    ((h.pow_left).pow_right)
  refine hf.subset ?_
  intro v hv
  exact ⟨by rw [map_pow,hv.1,zero_pow hq], by rw [map_pow,hv.2,zero_pow hp]⟩

end DML.ProjectivePlane
