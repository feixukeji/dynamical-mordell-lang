import MovingMultiplicity
import MovingTransverse
import MovingBoundaryPower
import CurveExceptions

/-! On two exchanged lines a boundary centre and its image determine
a common transverse line. -/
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
    (l m : Line K) (hl : (⇑f) ⁻¹' l.carrier = m.carrier) (hm : (⇑f) ⁻¹' m.carrier = l.carrier)
open OAI.NumberTheory.Transcendence.MixedTate

include hf hd hp hl hm in
theorem swap_step (c : NormalizedChain (base K) f) (i : ℕ) (z : c.E (i+1))
    (hz : IsClosed {z}) (hc : c.ν (i+1) z ∈ exceptionalPoints f)
    (hbig : d < coverDegree (c.step i))
    (hlen : localLength (c.step i) z = (coverDegree (c.step i):ℕ∞))
    (hi : 1 < c.deg (hyperplane K) i) (hj : 1 < c.deg (hyperplane K) (i+1))
    (hs : c.places l.carrier (i+1) = {z}) (hn : c.ν (i+1) z ∉ m.carrier)
    (ht : ∃ w, c.places m.carrier i = {w}) :
    c.places m.carrier i = {c.step i z} ∧
    (c.deg (hyperplane K) (i+1)).toNat ≤ d * (localLength (c.ν (i+1)) z).toNat ∧
    (c.deg (hyperplane K) i).toNat ≤ d * (localLength (c.ν i) (c.step i z)).toNat ∧
    ((c.deg (hyperplane K) (i+1)).toNat < d * (localLength (c.ν (i+1)) z).toNat ∨
      (c.deg (hyperplane K) i).toNat < d * (localLength (c.ν i) (c.step i z)).toNat) := by
  let p := c.ν (i+1) z
  have hpl : p ∈ l.carrier := hs.ge (mem_singleton _)
  have hfp : f p ∈ m.carrier := hm.ge hpl
  have hfp' : f p ∉ l.carrier := fun hh => hn (hl.le hh)
  have hne : p ≠ f p := by intro e; exact hfp' (e ▸ hpl)
  obtain ⟨hfc,hfs⟩ := exceptional_next_fibre f hc
  have htarget : c.ν i (c.step i z) = f p := by
    rw [← Scheme.Hom.comp_apply,c.comm,Scheme.Hom.comp_apply]
  obtain ⟨w,hw⟩ := ht
  have hw' : c.step i z = w := hw.le (show c.ν i (c.step i z) ∈ m.carrier from htarget.symm ▸ hfp)
  subst w
  obtain ⟨r,hr,hr'⟩ := Line.through hc.1 hfc hne
  have hlr : l.carrier ≠ r.carrier := fun e => hfp' (e.ge hr')
  have hmr : m.carrier ≠ r.carrier := fun e => hn (e.ge hr)
  obtain ⟨s,h₁,e₁⟩ := l.equation
  obtain ⟨s',h₂,e₂⟩ := m.equation
  obtain ⟨t,h₃,e₃⟩ := r.equation
  have hpow := moving_boundary_power hf hd hp l m hm hc.1 h₁ h₂ e₁ e₂
  have htrans := moving_transverse_mod_line hf hp l m r hl hm hlr hmr hc.1 hpl hr hr' hfs
    h₁ h₃ e₁ e₃
  exact ⟨hw,moving_multiplicity hf hd hp c i z hz hc.1 (htarget.symm ▸ hfc) hbig hlen hi hj
    l m r hlr hmr hs hw hr (htarget.symm ▸ hr') h₁ h₂ h₃ e₁ e₂ e₃ hpow htrans⟩

end DML.ProjectivePlane
