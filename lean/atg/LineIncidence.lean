module

public import PencilVanishing
public import LineEquation

/-! Coordinate lines as closed sets cut out by hyperplane sections.
Two distinct closed points determine their line uniquely as a subset. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane.Line
open AlgebraicGeometry CategoryTheory Set TopologicalSpace IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem equation_of_closed (l : Line K) {s : (space K).Raw}
    (hs : (hyperplane K).Reg s)
    (he : ∀ p : space K, IsClosed {p} → (¬ IsUnit (s p) ↔ p ∈ l.carrier)) :
    ∀ p : space K, ¬ IsUnit (s p) ↔ p ∈ l.carrier := by
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  let Z := ((space K).unitOpen s : Set (space K))ᶜ
  have hc : IsClosed Z := ((space K).unitOpen s).isOpen.isClosed_compl
  have h : Z ∩ closedPoints (space K) = l.carrier ∩ closedPoints (space K) := by
    ext p
    have hp : p ∈ Z ↔ ¬ IsUnit (s p) := not_congr hs.mem_unitOpen
    exact ⟨fun h => ⟨(he p h.2).mp (hp.mp h.1),h.2⟩,
      fun h => ⟨hp.mpr ((he p h.2).mpr h.1),h.2⟩⟩
  have eq : Z = l.carrier := by
    have h' := congrArg closure h
    rwa [JacobsonSpace.closure_inter_closedPoints_eq_closure hc.isLocallyClosed,
      JacobsonSpace.closure_inter_closedPoints_eq_closure l.closed.isLocallyClosed,
      hc.closure_eq,l.closed.closure_eq] at h'
  intro p
  rw [← eq]
  exact (not_congr hs.mem_unitOpen).symm

theorem equation (l : Line K) :
    ∃ s : (space K).Raw, (hyperplane K).Reg s ∧
      ∀ p : space K, ¬ IsUnit (s p) ↔ p ∈ l.carrier := by
  obtain ⟨s,hs,he⟩ := exists_equation_relMat l.A l.inj
  exact ⟨s,hs,l.equation_of_closed hs he⟩

theorem of_combination (c : Fin 3 → K) (hc : c ≠ 0) :
    ∃ l : Line K, ∀ p : space K,
      ¬ IsUnit (DML.Equations.combination (base K) (PSpace.relX (Sp K)) c p) ↔ p ∈ l.carrier := by
  obtain ⟨A,hA,he⟩ := combination_zero_locus c hc
  exact ⟨⟨A,hA⟩,equation_of_closed _
    (DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _) he⟩

omit [IsAlgClosed K] in
theorem contained (l m : Line K) {s : (space K).Raw}
    (he : ∀ p : space K, ¬ IsUnit (s p) ↔ p ∈ m.carrier)
    (f : space K ⟶ space K) (hz : (l.incl ≫ f).rawMap s = 0) :
    range (l.incl ≫ f) ⊆ m.carrier := by
  rintro _ ⟨z,rfl⟩
  exact (he _).mp (fun h => (((l.incl ≫ f).isUnit_rawMap s z).mpr h).ne_zero (congrFun hz z))

variable [CharZero K]

theorem subset_of_pair (l m : Line K) {p q : space K} (hp : IsClosed {p}) (hne : p ≠ q)
    (hl : p ∈ l.carrier) (hl' : q ∈ l.carrier)
    (hm : p ∈ m.carrier) (hm' : q ∈ m.carrier) : l.carrier ⊆ m.carrier := by
  obtain ⟨z,rfl⟩ := hl
  obtain ⟨w,rfl⟩ := hl'
  obtain ⟨s,hs,he⟩ := m.equation
  have := l.closed_immersion
  have := integral_source K
  have hn : w ≠ z := fun e => hne (congrArg l.incl e.symm)
  have h₁ : ¬ IsUnit (l.incl.rawMap s z) :=
    fun h => (he _).mpr hm ((l.incl.isUnit_rawMap _ _).mp h)
  have h₂ : ¬ IsUnit (l.incl.rawMap s w) :=
    fun h => (he _).mpr hm' ((l.incl.isUnit_rawMap _ _).mp h)
  have hz := IntegralFibers.reflects_closed l.incl z hp
  have ho : l.incl.rawMap s z ∈ maximalIdeal ((source K).Os z)^1 := by
    rw [pow_one]
    exact mem_nonunits_iff.mpr h₁
  have hzero := section_zero_of_order_and_nonunit (lineBase K) (source_smooth K) _ 1
    (by rw [l.degree_one, Nat.cast_one] : Numerical.degree (l.incl.lineMap (hyperplane K)) = (↑(1:ℕ) : ℤ))
    (hs.pull l.incl) hz hn ho h₂
  rintro _ ⟨v,rfl⟩
  exact (he _).mp (fun h => ((l.incl.isUnit_rawMap s v).mpr h).ne_zero (congrFun hzero v))

theorem pair_unique (l m : Line K) {p q : space K} (hp : IsClosed {p}) (hne : p ≠ q)
    (hl : p ∈ l.carrier) (hl' : q ∈ l.carrier)
    (hm : p ∈ m.carrier) (hm' : q ∈ m.carrier) : l.carrier = m.carrier :=
  Subset.antisymm (subset_of_pair l m hp hne hl hl' hm hm')
    (subset_of_pair m l hp hne hm hm' hl hl')

end DML.ProjectivePlane.Line
