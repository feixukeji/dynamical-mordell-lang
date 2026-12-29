module
public import HorizontalDegree
public import WanderingPrime

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

private def lineGen {K : Type} [Field K] (l : Line K) : space K :=
  l.incl (genericPoint (source K))

private theorem lineGen_closure {K : Type} [Field K] (l : Line K) :
    closure {lineGen l} = l.carrier := by
  have := Line.integral_source K
  have := l.closed_immersion
  have h := (genericPoint_spec (source K)).image l.incl.continuous
  rw [image_univ, l.incl.isClosedMap.isClosed_range.closure_eq] at h
  exact h

private theorem lineGen_height {K : Type} [Field K] (l : Line K) :
    Order.height (lineGen l) = 1 := by
  have := Line.integral_source K
  have := l.closed_immersion
  unfold lineGen
  rw [l.incl.height_of_isClosedImmersion]
  have h := Scheme.dim_eq_height (x := genericPoint (source K))
    (fun w => genericPoint_specializes w)
  exact WithBot.coe_eq_coe.mp (h.symm.trans (Line.source_dim K))

theorem lines_union_closed {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (Z : Set (space K)) (hz : IsClosed Z) (hne : Z ≠ Set.univ)
    (P : Line K → Prop) (hP : ∀ l, P l → l.carrier ⊆ Z) :
    IsClosed (⋃ (l : Line K) (_ : P l), l.carrier) := by
  classical
  have := integral K
  have := LocallyOfFiniteType.isLocallyNoetherian (base K)
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  have hg : genericPoint (space K) ∉ Z := by
    intro h
    apply hne
    exact Set.eq_univ_of_forall fun z => (genericPoint_specializes z).mem_closed hz h
  have hf := finite_primes_in (base K) (surface K) hz hg
  let T : Set (space K) := {x | ∃ l : Line K, P l ∧ lineGen l = x}
  have ht : T.Finite := hf.subset (by
    rintro x ⟨l,hl,rfl⟩
    exact ⟨hP l hl (show lineGen l ∈ l.carrier from ⟨_,rfl⟩), lineGen_height l⟩)
  have he : (⋃ (l : Line K) (_ : P l), l.carrier) = ⋃ x ∈ T, closure {x} := by
    ext z
    constructor
    · intro h
      obtain ⟨l,hl,hz'⟩ := Set.mem_iUnion₂.mp h
      exact Set.mem_iUnion₂.mpr ⟨lineGen l, ⟨l,hl,rfl⟩, (lineGen_closure l).ge hz'⟩
    · intro h
      obtain ⟨x,⟨l,hl,rfl⟩,hx⟩ := Set.mem_iUnion₂.mp h
      exact Set.mem_iUnion₂.mpr ⟨l,hl,(lineGen_closure l).le hx⟩
  rw [he]
  exact ht.isClosed_biUnion (fun _ _ => isClosed_closure)

theorem line_union_through_closed {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (Z : Set (space K)) (hz : IsClosed Z) (hne : Z ≠ Set.univ) (p : space K) :
    IsClosed (⋃ (l : Line K) (_ : p ∈ l.carrier ∧ l.carrier ⊆ Z), l.carrier) :=
  lines_union_closed Z hz hne _ (fun _ h => h.2)

theorem line_closed_point_in_open {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (l : Line K) (p : space K) (hp : p ∈ l.carrier)
    (W : Set (space K)) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ y : space K, y ≠ p ∧ IsClosed {y} ∧ y ∈ l.carrier ∩ W := by
  classical
  have := Line.integral_source K
  have := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have := l.closed_immersion
  obtain ⟨z,rfl⟩ := hp
  have hzW : z ∈ (⇑l.incl) ⁻¹' W := hpW
  have ho : IsOpen ((⇑l.incl) ⁻¹' W) := hW.preimage l.incl.continuous
  have hex : ∃ t : source K, t ≠ z ∧ IsClosed {t} ∧ l.incl t ∈ W := by
    by_cases hz : IsClosed {z}
    · have hgen : genericPoint (source K) ≠ z := by
        intro he
        have hh := Scheme.dim_eq_height (x := genericPoint (source K))
          (fun t => genericPoint_specializes t)
        rw [Line.source_dim, he, height_zero_of_closed hz] at hh
        exact one_ne_zero (WithBot.coe_eq_coe.mp hh)
      have hg := (genericPoint_specializes z).mem_open ho hzW
      obtain ⟨t, ⟨ht,htz⟩, htc⟩ := nonempty_inter_closedPoints
        (show (((⇑l.incl) ⁻¹' W) ∩ {z}ᶜ).Nonempty from ⟨_,hg,hgen⟩)
        (ho.inter hz.isOpen_compl).isLocallyClosed
      exact ⟨t,htz,htc,ht⟩
    · obtain ⟨t,ht,htc⟩ := nonempty_inter_closedPoints
        (show ((⇑l.incl) ⁻¹' W).Nonempty from ⟨z,hzW⟩) ho.isLocallyClosed
      exact ⟨t,fun he => hz (he ▸ htc),htc,ht⟩
  obtain ⟨t,ht,htc,htW⟩ := hex
  exact ⟨l.incl t,fun he => ht (l.incl.isEmbedding.injective he),
    by simpa using l.incl.isClosedMap _ htc,⟨⟨_,rfl⟩,htW⟩⟩

end DML.ProjectivePlane
