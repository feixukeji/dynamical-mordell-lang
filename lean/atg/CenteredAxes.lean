module

public import ShiftHomogeneous
public import StalkCoefficients
public import PlaneGeometry
public import Mathlib.Order.Fin.SuccAboveOrderIso

/-! Choose an affine chart with any prescribed closed point as
origin. Nonvanishing there is a constant-coefficient test. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral

abbrev coord (K : Type) [Field K] (i : Fin 3) := PSpace.relX (Sp K) i

namespace Axes

def Centered (u : Axes K) (p : space K) : Prop :=
  IsUnit (coord K u.i p) ∧ ∀ {n : ℕ} (P : Form K), P.IsHomogeneous n →
    (constantCoeff (u.restrict P) ≠ 0 ↔ IsUnit (PSpace.poly P p))

theorem exists_centered [IsAlgClosed K] (p : space K) (hc : IsClosed {p}) :
    ∃ u : Axes K, u.Centered p := by
  obtain ⟨i,hi⟩ := (PSpace.generates_relX (Sp K) (Fin 3)).exists_isUnit p
  obtain ⟨σ,_,hσ⟩ := exists_stalk_coefficient_retraction (base K) p hc
  let e : Fin 2 ≃ {j : Fin 3 // j ≠ i} :=
    i.succAboveOrderIso.toEquiv.trans (Equiv.subtypeEquivRight (by intro j; simp))
  let g : Form K →+* K :=
    σ.comp ((Pi.evalRingHom _ p).comp (PSpace.poly (R := K) (ι := Fin 3)))
  let u : Axes K := ⟨i,e,fun j => g (X (e j).val) / g (X i)⟩
  have hC (a : K) : g (C a) = a := by
    change σ (PSpace.poly (C a : Form K) p) = a
    rw [PSpace.poly_C]
    exact hσ a
  have hg : g (X u.i) ≠ 0 := by
    change σ (PSpace.poly (X i : Form K) p) ≠ 0
    rw [PSpace.poly_X]
    exact (hi.map σ).ne_zero
  refine ⟨u,hi,?_⟩
  intro n P hP
  have h : g P = g (X u.i) ^ n * constantCoeff (u.restrict P) :=
    u.at_origin hP g hC hg (fun _ => rfl)
  rw [← isUnit_map_iff σ, isUnit_iff_ne_zero]
  change _ ↔ g P ≠ 0
  rw [h,mul_ne_zero_iff]
  exact ⟨fun hn => ⟨pow_ne_zero _ hg,hn⟩,fun h => h.2⟩

abbrev xGen (K : Type) [Field K] (j : Fin 3) :=
  (space K).atGen (coord K j)

def coords (u : Axes K) : Fin 2 → (space K).Fn :=
  u.affine (base K).spFn (xGen K)

theorem Centered.gen_ne {u : Axes K} {p : space K} (hc : u.Centered p) :
    xGen K u.i ≠ 0 := by
  have hn : coord K u.i ≠ 0 := fun he => hc.1.ne_zero (congrFun he p)
  exact (gen_unit_of_ne (PSpace.reg_relX (Sp K) u.i) hn).ne_zero

end Axes

end DML.ProjectivePlane
