import ZeroDirection

/-! The residual polynomial is obtained from the actual pullback.
No periodicity hypothesis is imposed on its constant coefficient. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
open OAI.NumberTheory.Transcendence.MixedTate
variable (w : MarkedWitness f l d) {p : space K} (hz : p ∈ w.c.centres l.carrier 0)
    (m : Line K) (hne : l.carrier ≠ m.carrier) (hmp : p ∈ m.carrier)
    {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier)

include hf hd hp hl hz hne hmp ht he

theorem MarkedWitness.residue_cycle {a b : (space K).Os p} (ha : IsUnit a)
    (heq : f.rawMap t p = a*t p^d + w.s p*b)
    (σ : (space K).Os p →+* K) [IsLocalHom σ] (hσ : ∀ k, σ ((base K).spOs p k) = k) :
    let P : K → K := fun x => (σ a*x + σ b)^d / σ (w.u.val p)
    ∃ n : ℕ, 0 < n ∧ P^[n] 0 = 0 ∧ ∀ i, ∀ z : w.c.E i, w.c.ν i z = p →
      ∃ k : ℕ, BranchValue (w.c.ν i) w.s t d z (P^[k] 0) := by
  intro P
  have hfin : (P ⁻¹' {0}).Finite := by
    apply (Set.finite_singleton (-σ b / σ a)).subset
    intro x hx
    change (σ a*x + σ b)^d / σ (w.u.val p) = 0 at hx
    have hnum := (div_eq_zero_iff.mp hx).resolve_right ((w.u.isUnit.apply p).map σ).ne_zero
    have hx' := eq_zero_of_pow_eq_zero hnum
    exact (eq_div_iff (ha.map σ).ne_zero).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hx')
  apply w.periodic_value hf hd hp l hl hz m hne hmp ht he P hfin
  intro i z h x y hx hy
  have hlp : p ∈ l.carrier := by obtain ⟨z',hz',rfl⟩ := hz; exact hz'
  have hv : z ∈ w.c.places l.carrier (i+1) := show w.c.ν (i+1) z ∈ l.carrier from h.symm ▸ hlp
  have hv' : w.c.step i z ∈ w.c.places l.carrier i :=
    (w.c.places_image hl i).le (mem_image_of_mem _ hv)
  have := (w.c.curves (i+1)).smooth.smooth
  have := (w.c.base (i+1)).isDomain_os z
  have hn := (reg_ne_zero_iff (w.regular.pull (w.c.ν (i+1))) z).mp
    (w.c.section_nonzero w.equation w.off (i+1))
  exact branch_value_step hf (w.c.ν (i+1)) (w.c.ν i) (w.c.step i) (w.c.comm i) z
    (w.c.place_isClosed w.off l.closed _ _ hv') (w.maximal p hz).1 h w.power hn heq σ hσ hx hy

theorem MarkedWitness.residue_obstruction :
    ∃ a b : (space K).Os p, IsUnit a ∧ f.rawMap t p = a*t p^d + w.s p*b ∧
      ∃ σ : (space K).Os p →+* K, IsLocalHom σ ∧ (∀ k, σ ((base K).spOs p k) = k) ∧
        let P : K → K := fun x => (σ a*x + σ b)^d / σ (w.u.val p)
        ∃ n : ℕ, 0 < n ∧ P^[n] 0 = 0 ∧ ∀ i, ∀ z : w.c.E i, w.c.ν i z = p →
          ∃ k : ℕ, BranchValue (w.c.ν i) w.s t d z (P^[k] 0) := by
  have hpl : p ∈ l.carrier := by obtain ⟨z,h,rfl⟩ := hz; exact h
  obtain ⟨hc,_,_,hs,_⟩ := w.maximal p hz
  obtain ⟨a,ha,hh⟩ := transverse_mod_line hf hp l m hne hl hc hpl hmp hs w.regular ht w.equation he
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hh
  have heq : f.rawMap t p = a*t p^d + w.s p*b := by rw [← hb,add_sub_cancel]
  obtain ⟨σ,hs',hσ⟩ := exists_stalk_coefficient_retraction (base K) p hc
  exact ⟨a,b,ha,heq,σ,hs',hσ,w.residue_cycle hf hd hp l hl hz m hne hmp ht he ha heq σ hσ⟩

end DML.ProjectivePlane
