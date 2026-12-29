import RayOrderStep
import SlowAttraction

/-! At two consecutive transverse passages the order of a line
equation is preserved. At the third point it doubles. Such a
three-cycle cannot have maximal attraction. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension Function
variable [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
variable {q w : space K} {m : Line K}

include hf hp

theorem triangle_ray_step {r : Line K}
    (h₁ : f p = q) (h₂ : f q = w) (h₃ : f w = p)
    (hs : Sole f p) (ht : Sole f q) (hw : IsClosed {w})
    (hn : ¬ FullAt f p) (hn' : ¬ FullAt f q) (ho : FullAt f w)
    (hl : (⇑f) ⁻¹' r.carrier = l.carrier)
    (hm : (⇑f) ⁻¹' l.carrier = m.carrier)
    (hlm : l.carrier ≠ m.carrier) (hrm : r.carrier ≠ m.carrier)
    (hpl : p ∈ l.carrier) (hqm : q ∈ m.carrier) (hwm : w ∈ m.carrier)
    (n : ℕ) : morphismIterate f (3*n) p = p ∧ RayOrderAt (morphismIterate f (3*n)) p l (2^n) := by
  induction n with
  | zero =>
    rw [mul_zero,pow_zero,morphismIterate]
    exact ⟨rfl,ray_begin hs.1 hpl⟩
  | succ n ih =>
    let g := morphismIterate f (3*n)
    have hgp : g p = p := ih.1
    have hgq : (g ≫ f) p = q := by rw [Scheme.Hom.comp_apply,hgp,h₁]
    have hgw : ((g ≫ f) ≫ f) p = w := by rw [Scheme.Hom.comp_apply,hgq,h₂]
    have hpos : 0 < 2^n := by positivity
    have ha := ih.2.transverse hf hp hpos (by rw [ih.1]; exact hs)
      (by rw [ih.1]; exact hn) hl (by rw [ih.1,h₁]; exact hqm) hrm
    have hb := ha.transverse hf hp hpos (by rw [hgq]; exact ht) (by rw [hgq]; exact hn')
      hm (by rw [hgq,h₂]; exact hwm) hlm
    have hc := hb.double hf hp hs.1 (by rw [hgw]; exact hw) (by rw [hgw]; exact ho) hm
    rw [Nat.mul_succ,pow_succ]
    change (((g ≫ f) ≫ f) ≫ f) p = p ∧ RayOrderAt (((g ≫ f) ≫ f) ≫ f) p l (2^n*2)
    exact ⟨by rw [Scheme.Hom.comp_apply,hgw,h₃],hc⟩

theorem triangle_excluded (h₁ : f p = q) (h₂ : f q = w) (h₃ : f w = p)
    (hmax : p ∈ maximalCycles f 2) (ht : Sole f q) (hw : IsClosed {w})
    (hn : ¬ FullAt f p) (hn' : ¬ FullAt f q)
    (hl : SingleLine f l) (hm : SingleLine f m)
    (hlm : l.carrier ≠ m.carrier)
    (hpl : p ∈ l.carrier) (hqm : q ∈ m.carrier)
    (hwl : w ∈ l.carrier) (hwm : w ∈ m.carrier) : False := by
  have hs := sole_of_exceptional (maximal_subset f 2 hmax)
  have ho := single_cross_full hf hp hl hm hlm hw hwl hwm
  have hpw : p ≠ w := fun e => hn (e.symm ▸ ho)
  have hpm : p ∉ m.carrier := fun h => hn (single_cross_full hf hp hl hm hlm hs.1 hpl h)
  obtain ⟨r,hr⟩ := hl
  obtain ⟨t,ht'⟩ := hm
  have hpr : p ∈ r.carrier := h₃ ▸ (show f w ∈ r.carrier from hr.ge hwl)
  have hpt : p ∈ t.carrier := h₃ ▸ (show f w ∈ t.carrier from ht'.ge hwm)
  have hwt : w ∈ t.carrier := h₂ ▸ (show f q ∈ t.carrier from ht'.ge hqm)
  have htl := Line.pair_unique t l hs.1 hpw hpt hwt hpl hwl
  rw [htl] at ht'
  have hrm : r.carrier ≠ m.carrier := fun e => hpm (e.le hpr)
  apply slow_quadratic_three f hf hp hmax
  intro n
  exact (triangle_ray_step hf hp h₁ h₂ h₃ hs ht hw hn hn' ho hr ht' hlm hrm hpl
    hqm hwm n).2.defect

end DML.ProjectivePlane
