import BranchBalanced
import DegreeMultiplicity

/-! Two successive sharp transverse bounds on the same branch
prevent that step from increasing the plane degree. -/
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

private theorem assoc_remove_power {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {a b : R} {n : ℕ} (hn : 0 < n) (h : Associated (a^n) (b^n)) : Associated a b := by
  have aux {x y : R} (hd : x ∣ y) (hh : Associated (x^n) (y^n)) : Associated x y := by
    obtain ⟨c,rfl⟩ := hd
    by_cases hx : x = 0
    · rw [hx,zero_mul]
    obtain ⟨v,hv⟩ := hh
    rw [mul_pow] at hv
    have hunit : IsUnit (c^n) := (mul_left_cancel₀ (pow_ne_zero n hx) hv) ▸ v.isUnit
    exact ⟨((isUnit_pow_iff hn.ne').mp hunit).unit,rfl⟩
  exact (ValuationRing.dvd_total a b).elim (fun hh => aux hh h) (fun hh => (aux hh h.symm).symm)

include hf hd hp hl in
theorem MarkedWitness.adjacent (w : MarkedWitness f l d) (m : Line K)
    (hne : l.carrier ≠ m.carrier) {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ p, ¬ IsUnit (t p) ↔ p ∈ m.carrier)
    (i : ℕ) (z : w.c.E (i+1)) (hz : z ∈ w.c.places l.carrier (i+1))
    (hm : w.c.ν (i+1) z ∈ m.carrier)
    (hlen : localLength (w.c.step i) z = (coverDegree (w.c.step i) : ℕ∞))
    (hsrc : Associated ((w.c.ν (i+1)).rawMap w.s z) (((w.c.ν (i+1)).rawMap t z)^d))
    (htgt : Associated ((w.c.ν i).rawMap w.s (w.c.step i z))
      (((w.c.ν i).rawMap t (w.c.step i z))^d)) :
    coverDegree (w.c.step i) ∣ d := by
  let c := w.c
  let u := c.step i
  have hcent : c.ν (i+1) z ∈ c.centres l.carrier 0 := by
    rw [← w.constant (i+1)]
    exact mem_image_of_mem _ hz
  obtain ⟨hc,_,_,hs,_⟩ := w.maximal _ hcent
  have hz' := c.place_isClosed w.off l.closed _ z hz
  have := (c.curves (i+1)).smooth.smooth
  have := (c.base (i+1)).isDomain_os z
  have := branch_dvr (c.curves (i+1)).smooth z hz'
  have hn := (reg_ne_zero_iff (w.regular.pull (c.ν (i+1))) z).mp
    (c.section_nonzero w.equation w.off (i+1))
  have hrel := congrArg (fun g => Scheme.Hom.rawMap g w.s) (c.comm i)
  rw [Scheme.Hom.comp_rawMap (c.step i) (c.ν i),Scheme.Hom.comp_rawMap (c.ν (i+1)) f,
    RingHom.comp_apply,RingHom.comp_apply,w.power,map_mul,map_pow] at hrel
  have hh := htgt.map (u.mapOs z)
  rw [map_pow] at hh
  have hpow : Associated (u.mapOs z ((c.ν i).rawMap w.s (u z)))
      (((c.ν (i+1)).rawMap w.s z)^d) := by
    apply Associated.symm
    refine ⟨(((w.u.isUnit.map (c.ν (i+1)).rawMap).apply z)).unit,?_⟩
    rw [mul_comm]
    exact (congrFun hrel z).symm
  have hac := assoc_remove_power (by omega : 0 < d) (hh.symm.trans hpow)
  have hpos := localLength_pos (w.c.step i) z
  rw [hlen] at hpos
  exact (c.curves (i+1)).balanced_bound (c.curves i) f u (c.comm i) z hf hz' hc
    (by exact_mod_cast hpos) (by omega) hlen w.power
    (transverse_mod_line hf hp l m hne hl hc hz hm hs w.regular ht w.equation he)
    hn hsrc hac (line_pair_germs l m hne hc hz hm w.regular ht w.equation he)

end DML.ProjectivePlane
