import GeometricQuadratic
import LinearRows
import GenericAxes
import SectionForms
import MovingSupport
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification
attribute [local instance] integral
open scoped DML.ProjectivePlane

private theorem axes_sum {K : Type} [Field K] (u : Axes K) (F : Fin 3 → K) :
    (∑ k, F k) = F u.i + ∑ j, F (u.idx j) := by
  classical
  let : Fintype {k : Fin 3 // k = u.i} := Subtype.fintype _
  have h := Fintype.sum_subtype_add_sum_subtype (fun k : Fin 3 => k = u.i) F
  have h1 : (∑ k : {k : Fin 3 // k = u.i}, F k) = F u.i := by
    rw [Fintype.sum_unique]
    exact congrArg F (default : {k : Fin 3 // k = u.i}).property
  have h2 : (∑ k : {k : Fin 3 // k ≠ u.i}, F k) = ∑ j, F (u.idx j) :=
    (u.e.sum_comp (fun k => F k.val)).symm
  change (∑ k : {k : Fin 3 // k = u.i}, F k) +
    (∑ k : {k : Fin 3 // k ≠ u.i}, F k) = ∑ k, F k at h
  rw [h1,h2] at h
  exact h.symm

private theorem restrict_row {K : Type} [Field K] (u : Axes K) (a : Fin 3 → K) :
    u.restrict (linForm a) =
      C (a u.i + ∑ j, a (u.idx j) * u.c j) +
        ∑ j, C (a (u.idx j)) * X j := by
  classical
  have hh : u.restrict (linForm a) = ∑ k, C (a k) * u.affineVar k := by
    simp [Axes.restrict, linForm]
  rw [hh]
  have he : (∑ k, C (a k) * u.affineVar k) =
      C (a u.i) + ∑ j, C (a (u.idx j)) * (X j + C (u.c j)) := by
    have hx := axes_sum u (fun k => a k)
    clear hx
    -- Reindex the polynomial sum in the same way.
    let : Fintype {k : Fin 3 // k = u.i} := Subtype.fintype _
    have h := Fintype.sum_subtype_add_sum_subtype (fun k : Fin 3 => k = u.i)
      (fun k => C (a k) * u.affineVar k)
    have h1 : (∑ k : {k : Fin 3 // k = u.i}, C (a k) * u.affineVar k) = C (a u.i) := by
      rw [Fintype.sum_unique]
      have he := (default : {k : Fin 3 // k = u.i}).property
      rw [he, u.var_self, mul_one]
    have h2 : (∑ k : {k : Fin 3 // k ≠ u.i}, C (a k) * u.affineVar k) =
        ∑ j, C (a (u.idx j)) * (X j + C (u.c j)) := by
      rw [← u.e.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [show u.affineVar (u.e j).val = _ from u.var_idx j]
    change (∑ k : {k : Fin 3 // k = u.i}, C (a k) * u.affineVar k) +
      (∑ k : {k : Fin 3 // k ≠ u.i}, C (a k) * u.affineVar k) =
      ∑ k, C (a k) * u.affineVar k at h
    rw [h1,h2] at h
    exact h.symm
  rw [he]
  simp only [mul_add, Finset.sum_add_distrib, map_add, map_sum, map_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem axis_ray {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (u : Axes K) (hu : u.Centered p) (_hc : IsClosed {p})
    (l : Line K) (hpl : p ∈ l.carrier) {s : (space K).Raw}
    (hs : (hyperplane K).Reg s) (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) :
    ∃ i j : Fin 2, ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
      ∃ α : K, ∃ b : ((space K).Os p)ˣ,
      (space K).toFn p (s p) = (space K).toFn p b.val *
        (u.coords i - algebraMap K (space K).Fn α * u.coords j) := by
  classical
  have := integral K
  obtain ⟨P,hP,hPs⟩ := section_form hu 1 s (by simpa using hs)
  obtain ⟨a,ha⟩ := exists_linear_row P hP
  have ha' : PSpace.poly (linForm a) = s := ha ▸ hPs
  let c := a u.i + ∑ j, a (u.idx j) * u.c j
  have hres : u.restrict (linForm a) =
      C c + ∑ j, C (a (u.idx j)) * X j := restrict_row u a
  have hc0 : c = 0 := by
    by_contra hn
    have hh : constantCoeff (u.restrict (linForm a)) ≠ 0 := by
      rw [hres]
      simpa using hn
    have hh' := (hu.2 (linForm a) (linForm_homogeneous a)).mp hh
    rw [ha'] at hh'
    exact (he p).mpr hpl hh'
  have hres' : u.restrict (linForm a) = ∑ j, C (a (u.idx j)) * X j := by
    simpa [hc0] using hres
  have hab : a (u.idx 0) ≠ 0 ∨ a (u.idx 1) ≠ 0 := by
    by_contra! hh
    have hr0 : u.restrict (linForm a) = 0 := by simp [hres', Fin.sum_univ_two, hh.1, hh.2]
    have hp0 : linForm a = 0 := u.restrict_injective_homogeneous (linForm_homogeneous a)
      (isHomogeneous_zero _ _ _) (by simpa using hr0)
    have hs0 : s = 0 := by rw [← ha', hp0, map_zero]
    apply l.proper
    apply eq_univ_of_forall
    intro z
    apply (he z).mp
    rw [hs0]
    exact not_isUnit_zero
  have aux (i j : Fin 2) (hij : i ≠ j) (hi : a (u.idx i) ≠ 0)
      (ho : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
      ∃ α : K, ∃ b : ((space K).Os p)ˣ,
      (space K).toFn p (s p) = (space K).toFn p b.val *
        (u.coords i - algebraMap K (space K).Fn α * u.coords j) := by
    have hsum : u.restrict (linForm a) =
        C (a (u.idx i)) * X i + C (a (u.idx j)) * X j := by
      rw [hres', Fin.sum_univ_two]
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
    let A := a (u.idx i)
    let B := a (u.idx j)
    let b : ((space K).Os p)ˣ := (hu.1.mul ((isUnit_iff_ne_zero.mpr hi).map
      ((base K).spOs p))).unit
    refine ⟨-B / A, b, ?_⟩
    have hb : (space K).toFn p (b : (space K).Os p) =
        Axes.xGen K u.i * algebraMap K (space K).Fn A *
          LineBundle.coeff (hyperplane K) p := by
      change (space K).toFn p (coord K u.i p * (base K).spOs p A) = _
      rw [map_mul, ((PSpace.reg_relX (Sp K) u.i) p).toFn,
        (base K).toFn_spOs]
      change LineBundle.coeff (hyperplane K) p * Axes.xGen K u.i *
        algebraMap K (space K).Fn A = _
      ring
    rw [((hs) p).toFn, ← ha', Axes.generic_value hu _ (linForm_homogeneous a), hsum,
      hb]
    simp only [map_add, map_mul, aeval_C, aeval_X, pow_one]
    have hA : algebraMap K (space K).Fn A ≠ 0 := (map_ne_zero _).mpr hi
    dsimp [A, B] at *
    rw [map_div₀, map_neg]
    field_simp
    ring
  rcases hab with hi | hj
  · obtain ⟨α,b,hb⟩ := aux 0 1 (by decide) hi (Or.inl ⟨rfl,rfl⟩)
    exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,α,b,hb⟩
  · obtain ⟨α,b,hb⟩ := aux 1 0 (by decide) hj (Or.inr ⟨rfl,rfl⟩)
    exact ⟨1,0,Or.inr ⟨rfl,rfl⟩,α,b,hb⟩

end DML.ProjectivePlane
