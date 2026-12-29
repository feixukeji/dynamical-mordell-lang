import GeometricQuadratic

/-! Points with a singleton forward fibre need not be periodic.
The incidence arguments also apply to intersections of two
completely ramified source lines. -/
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

def Sole (f : space K ⟶ space K) (p : space K) : Prop :=
  IsClosed {p} ∧ (⇑f) ⁻¹' {f p} = {p}

def FullAt (f : space K ⟶ space K) (p : space K) : Prop :=
  localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2

def SingleLine (f : space K ⟶ space K) (l : Line K) : Prop :=
  ∃ m : Line K, (⇑f) ⁻¹' m.carrier = l.carrier

omit [IsAlgClosed K] [CharZero K] [IsDominant f] in
theorem sole_of_exceptional (h : p ∈ exceptionalPoints f) : Sole f p :=
  ⟨h.1,(exceptional_next_fibre f h).2⟩

omit [IsAlgClosed K] [CharZero K] [IsDominant f] [IsFinite f] in
theorem Sole.eq {y : space K} (h : Sole f p) (he : f y = f p) : y = p :=
  h.2.le he

omit [IsAlgClosed K] [CharZero K] [IsDominant f] [IsFinite f] in
theorem full_fibre_iff : FullAt f p ↔ fibreIdeal f p ≤ maximalIdeal ((space K).Os p)^2 := by
  change (fibreIdeal (morphismIterate f 1) p ≤ _) ↔ _
  rw [show morphismIterate f 1 = f by simp [morphismIterate]]

omit [IsAlgClosed K] [CharZero K] [IsFinite f] [IsDominant f] in
theorem line_preimage_le (f : space K ⟶ space K) (l m : Line K)
    (h : ∀ z : space K, IsClosed {z} → f z ∈ m.carrier → z ∈ l.carrier) :
    (⇑f) ⁻¹' m.carrier ⊆ l.carrier := by
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  have he := m.closed.preimage f.continuous
  have eq := (JacobsonSpace.closure_inter_closedPoints_eq_closure he.isLocallyClosed).trans
    he.closure_eq
  rw [← eq]
  exact closure_minimal (fun z hz => h z hz.2 hz.1) l.closed

omit [IsDominant f] in
include hp in
theorem FullAt.line_image (hs : Sole f p) (h : FullAt f p) (hl : p ∈ l.carrier) :
    ∃ m : Line K, f p ∈ m.carrier ∧ f '' l.carrier = m.carrier := by
  have := l.closed_immersion
  obtain ⟨z,rfl⟩ := hl
  have hz := IntegralFibers.reflects_closed l.incl z hs.1
  obtain ⟨w,hw,hcl⟩ := Line.second_point z hz
  have hne : f (l.incl w) ≠ f (l.incl z) := fun e => hw (l.incl.isEmbedding.injective (hs.eq e))
  have hq : IsClosed {f (l.incl w)} :=
    image_closed f (by simpa using l.incl.isClosedMap _ hcl)
  obtain ⟨m,hm,hq'⟩ := Line.through (image_closed f hs.1) hq hne.symm
  obtain ⟨s,hreg,heq⟩ := m.equation
  have h₁ := (heq _).mpr hm
  have h₂ := (heq _).mpr hq'
  have hv := line_vanishing f hp l hz hw h hreg h₁ h₂
  exact ⟨m,hm,line_image_eq f l m (l.contained m heq f hv)⟩

omit [IsDominant f] in
include hp in
theorem FullAt.join {q : space K} (hs : Sole f p) (h : FullAt f p)
    (ht : Sole f q) (hne : p ≠ q) (hl : p ∈ l.carrier) (hq : q ∈ l.carrier) :
    SingleLine f l := by
  obtain ⟨m,hm,him⟩ := h.line_image hp hs hl
  have hqm : f q ∈ m.carrier := him.le (mem_image_of_mem _ hq)
  refine ⟨m,Subset.antisymm (line_preimage_le f l m ?_)
    (fun z hz => him.le (mem_image_of_mem _ hz))⟩
  intro z hz hz'
  by_cases ep : p = z
  · rwa [← ep]
  obtain ⟨r,hr,hr'⟩ := Line.through hs.1 hz ep
  obtain ⟨t,hpt,e⟩ := h.line_image hp hs hr
  have hfp : f p ≠ f z := fun he => ep (hs.eq he.symm).symm
  have eq := Line.pair_unique t m (image_closed f hs.1) hfp hpt
    (e.le (mem_image_of_mem _ hr')) hm hz'
  obtain ⟨a,ha,ea⟩ := e.ge (eq.ge hqm)
  exact (Line.pair_unique r l hs.1 hne hr ((ht.eq ea) ▸ ha) hl hq).le hr'

end DML.ProjectivePlane
