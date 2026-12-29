module

public import GeneratedSamples

/-! Section 3: the geometric degrees of the actual backward layers
of a polarized arithmetic candidate tend to infinity over a finitely
generated field of characteristic zero. Only finitely many visits on the first layer are needed for
each proposed degree bound. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Function Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Equations DML.Ramification

variable (t : ArithmeticCandidate) [IsProjective t.r.c.π]
    {H : t.r.c.X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (t.r.c.f.lineMap H).Isomorphic (H^d))
include ha hd hp

theorem finite_degree_layers (B : ℕ) :
    {l | weight ((geomProj t.r.c.π).lineMap H) (t.layerPoint l) ≤ B}.Finite := by
  classical
  have := IsProjective.isProper t.r.c.π
  obtain ⟨m,s,hs,ind⟩ := large_system t.r.c.π t.r.c.dim ha B
  obtain ⟨g⟩ := Specialization.geometric_tests t.fg
  obtain ⟨C,hC⟩ := t.generated_samples g ha hp hd s hs (m*B+1)
  obtain ⟨S,hS,hsmall⟩ := g.finite_equations (m*B+2) C
  let T (c) := (t.r.c.X.unitOpen (combination t.r.c.π s c) : Set t.r.c.X)ᶜ
  let J (c) := {l | (t.r.c.chain.layer l).carrier ⊆ T c}
  have hfin : (⋃ c ∈ S \ {0}, J c).Finite := by
    apply (hS.sdiff (t := {0})).biUnion
    intro c hc
    exact t.r.c.finite_contained (t.r.c.X.unitOpen _).isOpen.isClosed_compl
      (proper_cut (reg_combination _ s hs c) (ind c hc.2))
  apply hfin.subset
  intro l hl
  obtain ⟨p,hp',hpz,hpi,hheight⟩ := hC l
  obtain ⟨u,hu,huz,hui⟩ := t.rational_samples l (m*B+1)
  have he := compare_samples t.r.c.π s hs (t.layerPoint l) (t.layerPoint_height l)
    hl (t.layerPoint_closure l) u hu huz hui p hp' hpz hpi
  obtain ⟨c,hc,hn,hsol⟩ := hsmall _ _ (Nat.lt_succ_self _) hheight he
  exact mem_iUnion₂.mpr ⟨c,⟨hc,hn⟩,cut_layer t.r.c.π s hs _ (t.layerPoint_height l)
    hl (t.layerPoint_closure l) u hu huz hui hsol⟩

theorem layer_degree_growth :
    Tendsto (fun l => weight ((geomProj t.r.c.π).lineMap H) (t.layerPoint l)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have h := (t.finite_degree_layers ha hd hp B.toNat).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at h
  filter_upwards [h] with l hl
  change ¬ weight ((geomProj t.r.c.π).lineMap H) (t.layerPoint l) ≤ ↑B.toNat at hl
  exact le_trans (by omega : B ≤ ↑B.toNat) (lt_of_not_ge hl).le

end DML.ArithmeticCandidate
