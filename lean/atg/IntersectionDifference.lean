import SurfaceIntersectionPairing

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)

def sectionDifference (B L M : X.Line) : ℤ :=
  hd π (B*L*M) - hd π (B*M) - (hd π (B*L) - hd π B)

theorem sectionDifference_mul (B L N M : X.Line) :
    sectionDifference π B (L*N) M =
      sectionDifference π B L M + sectionDifference π (B*L) N M := by
  simp only [sectionDifference,mul_assoc]
  ring

theorem sectionDifference_one (B M : X.Line) : sectionDifference π B 1 M = 0 := by
  simp [sectionDifference]

def IntersectionDifference (A L M : X.Line) (c : ℤ) : Prop :=
  ∀ B : X.Line, ∀ᶠ n : ℤ in atTop, sectionDifference π (A^n*B) L M = c

namespace IntersectionDifference

theorem mul {A L N M : X.Line} {c e : ℤ}
    (hL : IntersectionDifference π A L M c) (hN : IntersectionDifference π A N M e) :
    IntersectionDifference π A (L*N) M (c+e) := by
  intro B
  filter_upwards [hL B,hN (B*L)] with n h₁ h₂
  rw [sectionDifference_mul,mul_assoc,h₁,h₂]

theorem one (A M : X.Line) : IntersectionDifference π A 1 M 0 :=
  fun _ => Eventually.of_forall fun _ => sectionDifference_one π _ _

theorem inv {A L M : X.Line} {c : ℤ}
    (h : IntersectionDifference π A L M c) : IntersectionDifference π A L⁻¹ M (-c) := by
  intro B
  filter_upwards [h (B*L⁻¹)] with n hn
  have he := sectionDifference_mul π (A^n*B) L⁻¹ L M
  rw [inv_mul_cancel,sectionDifference_one,mul_assoc,hn] at he
  omega

theorem zpow {A L M : X.Line} {c : ℤ} (h : IntersectionDifference π A L M c) (n : ℤ) :
    IntersectionDifference π A (L^n) M (n*c) := by
  induction n using Int.induction_on with
  | zero => exact by simpa using one π A M
  | succ n ih =>
    rw [zpow_add,zpow_one,add_mul,one_mul]
    exact mul π ih h
  | pred n ih =>
    rw [zpow_sub,zpow_one,sub_mul,one_mul,sub_eq_add_neg]
    exact mul π ih (inv π h)

theorem congr {A L N M : X.Line} {c : ℤ}
    (h : IntersectionDifference π A L M c) (he : L.Isomorphic N) :
    IntersectionDifference π A N M c := by
  intro B
  filter_upwards [h B] with n hn
  have hh := (LineBundle.Isomorphic.refl (A^n*B)).mul he
  unfold sectionDifference at hn ⊢
  rw [← hd_congr π (hh.mul (.refl M)), ← hd_congr π hh]
  exact hn

end IntersectionDifference

end DML.Ramification
