module

public import Main
public import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-! The polarized height step of §3 over number fields. The error
and backward bound are independent of the extension and depth.
Finiteness uses a fixed number field. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π]
include π

theorem height_difference {L : X.Line} {a b : X → ℝ} (ha : IsWeil L a) (hb : IsWeil L b) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      C ≤ a x.support - b x.support := by
  have h := heightSpec.div ha hb
  rw [div_eq_mul_inv,mul_inv_cancel] at h
  obtain ⟨C,hc⟩ := heightSpec.lower π h (LineBundle.reg_one _)
  exact ⟨C,fun x => hc x isUnit_one⟩

variable [AlgebraicGeometry.IsIntegral X] (f : X ⟶ X) {H : X.Line} {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H ^ d))
include hp

theorem polarized_height :
    ∃ h : X → ℝ, IsWeil H h ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        |h (f.pt x).support - d * h x.support| ≤ C := by
  obtain ⟨h,hh⟩ := heightSpec.exists_height π H
  have h₁ := heightSpec.iso (heightSpec.pull hh f) hp
  have h₂ := heightSpec.pow hh d
  obtain ⟨a,ha⟩ := height_difference π h₁ h₂
  obtain ⟨b,hb⟩ := height_difference π h₂ h₁
  refine ⟨h,hh,max 0 (max (-a) (-b)),le_max_left _ _,?_⟩
  intro F _ _ x
  rw [Scheme.pt.support_pt,abs_le]
  have hl := ha x
  have hu := hb x
  constructor <;> linarith [le_max_right (0:ℝ) (max (-a) (-b)), le_max_left (-a) (-b),
    le_max_right (-a) (-b)]

theorem backward_height (hd : 1 < d) :
    ∃ h : X → ℝ, IsWeil H h ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (n : ℕ),
        h x.support ≤ max C (h ((f.pt^[n]) x).support) := by
  obtain ⟨h,hh,C,hc,hf⟩ := polarized_height π f hp
  refine ⟨h,hh,C,hc,?_⟩
  intro F _ _ x n
  induction n generalizing x with
  | zero => exact le_max_right _ _
  | succ n ih =>
    rw [iterate_succ_apply]
    by_cases hx : h x.support ≤ C
    · exact hx.trans (le_max_left _ _)
    have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hlow := (abs_le.mp (hf x)).1
    exact (show h x.support ≤ h (f.pt x).support by nlinarith).trans (ih (f.pt x))

theorem finite_backward_points (hd : 1 < d) (ha : H.IsAmple)
    {F : Type} [Field F] [NumberField F] (y : X.pt F) :
    {x : X.pt F | ∃ n : ℕ, (f.pt^[n]) x = y}.Finite := by
  obtain ⟨h,hh,C,_,hb⟩ := backward_height π f hp hd
  refine (heightSpec.northcott π hh ha (F := F) (max C (h y.support))).subset ?_
  rintro x ⟨n,rfl⟩
  exact hb x n

end DML
