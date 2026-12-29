module

public import ExceptionalCycles

/-! A single positive iterate fixes the entire finite exceptional set
pointwise with no additional inverse branches. The set is unchanged. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function

variable {X : Scheme.{0}} (f : X ⟶ X)

theorem singleton_return {x : X} {a : ℕ} (he : (⇑f)^[a] x = x)
    (hu : ∀ y, (⇑f)^[a] y = x → y = x) (m : ℕ) (y : X) :
    (⇑f)^[a*m] y = x ↔ y = x := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,iterate_add_apply,ih]
    exact ⟨hu _,fun h => by rw [h,he]⟩

theorem exceptional_power (n : ℕ) (hn : 0 < n) :
    exceptionalPoints (morphismIterate f n) = exceptionalPoints f := by
  have eq (k : ℕ) (z : X) :
      (⇑(morphismIterate f n))^[k] z = (⇑f)^[n*k] z := by
    rw [← iterate_apply,iterate_mul_hom,iterate_apply]
  ext z
  constructor
  · rintro ⟨hc,k,hk,he,hu⟩
    exact ⟨hc,n*k,Nat.mul_pos hn hk,(eq k z).symm.trans he,
      fun y hy => hu y ((eq k y).trans hy)⟩
  rintro ⟨hc,a,ha,he,hu⟩
  have h (y) : (⇑(morphismIterate f n))^[a] y = z ↔ y = z := by
    rw [eq,Nat.mul_comm n a]
    exact singleton_return f he hu n y
  exact ⟨hc,a,ha,(h z).mpr rfl,fun y => (h y).mp⟩

theorem common_return (h : (exceptionalPoints f).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ exceptionalPoints (morphismIterate f n),
      (⇑(morphismIterate f n)) ⁻¹' {z} = {z} := by
  classical
  let E := exceptionalPoints f
  let _ := h.fintype
  choose a ha he hu using fun z : E => z.property.2
  let n := ∏ z : E, a z
  have hn : 0 < n := Finset.prod_pos fun z _ => ha z
  refine ⟨n,hn,?_⟩
  rw [exceptional_power f n hn]
  intro z hz
  let w : E := ⟨z,hz⟩
  obtain ⟨m,hm⟩ := (show a w ∣ n from Finset.dvd_prod_of_mem a (Finset.mem_univ w))
  ext y
  rw [mem_preimage,mem_singleton_iff,mem_singleton_iff,iterate_apply,hm]
  exact singleton_return f (he w) (hu w) m y

theorem failure_power (bad : ¬ SchemeDML f) {n : ℕ} (hn : 0 < n) :
    ¬ SchemeDML (morphismIterate f n) := by
  intro h
  apply bad
  intro x Y hY
  apply Visits.of_classes hn
  intro i
  have hh := h ((⇑f)^[i.val] x) Y hY
  rwa [show ⇑(morphismIterate f n) = (⇑f)^[n] from funext (iterate_apply f n)] at hh

end DML.Ramification
