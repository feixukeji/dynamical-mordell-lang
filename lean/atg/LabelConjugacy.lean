import MovingScale
import TwoLabelArithmetic

/-! Fibrewise nonzero rescalings preserve positive return
times of the zero section of a labelled polynomial map. -/
namespace DML.ProjectivePlane
open Function
variable {K L : Type} [Field K]

theorem label_conjugacy (F G : K × L → K × L) (c : L → K)
    (hc : ∀ p, c p ≠ 0)
    (h : Semiconj (fun x : K × L => (c x.2*x.1,x.2)) F G) (n : ℕ) (p : L) :
    F^[n] (0,p) = (0,p) ↔ G^[n] (0,p) = (0,p) := by
  let T : K × L → K × L := fun x => (c x.2*x.1,x.2)
  have hi : Injective T := by
    rintro ⟨x,p⟩ ⟨y,q⟩ he
    have he' : p = q := congrArg Prod.snd he
    subst q
    have e : c p*x = c p*y := congrArg Prod.fst he
    exact Prod.ext (mul_left_cancel₀ (hc _) e) rfl
  have hz : T (0,p) = (0,p) := by simp [T]
  have he := h.iterate_right n (0,p)
  change T (F^[n] (0,p)) = G^[n] (T (0,p)) at he
  rw [hz] at he
  rw [← he]
  exact ⟨fun hh => (congrArg T hh).trans hz,fun hh => hi (hh.trans hz.symm)⟩

theorem label_embedding {F : Type} [Field F] (ι : K →+* F)
    {M : Type} (π : L → M) (hπ : Injective π)
    (P : K × L → K × L) (Q : F × M → F × M)
    (h : Semiconj (fun x : K × L => (ι x.1,π x.2)) P Q)
    (n : ℕ) (p : L) :
    P^[n] (0,p) = (0,p) ↔ Q^[n] (0,π p) = (0,π p) := by
  let T : K × L → F × M := fun x => (ι x.1,π x.2)
  have hi : Injective T := by
    rintro ⟨x,p⟩ ⟨y,q⟩ e
    exact Prod.ext (ι.injective (congrArg Prod.fst e)) (hπ (congrArg Prod.snd e))
  have hz : T (0,p) = (0,π p) := by simp [T]
  have he := h.iterate_right n (0,p)
  change T (P^[n] (0,p)) = Q^[n] (T (0,p)) at he
  rw [hz] at he
  rw [← he]
  exact ⟨fun hh => (congrArg T hh).trans hz,fun hh => hi (hh.trans hz.symm)⟩

end DML.ProjectivePlane
