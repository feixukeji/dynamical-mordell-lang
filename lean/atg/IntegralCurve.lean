module

public import Remaining
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry

/-! Finiteness of the images of integral sections on a punctured curve.
The generic field of an integral model may be a finitely generated
extension of the field of definition. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MixedTate

variable {K L A : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A L] [IsFractionRing A L]
    {C M : Scheme.{0}} (π : C ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]
    {D : Set C} (hD : IsClosed D)
    (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]

def complement (h : IsClosed D) : C.Opens := ⟨Dᶜ,h.isOpen_compl⟩

def sectionValue
    (e : pullback m (Sp.map (algebraMap A L)) ≅
      pullback ((complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (z : Sp L) (s : sectionsOf m) : C :=
  (sectionBC s (Sp.map (algebraMap A L)) ≫ e.hom ≫ pullback.fst _ _ ≫ (complement hD).ι) z

theorem finite_section_values
    (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    (hc : topologicalKrullDim C = 1) (hne : D ≠ univ) (hg : GeomLogGeneral π D)
    (e : pullback m (Sp.map (algebraMap A L)) ≅
      pullback ((complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (z : Sp L) :
    (range (sectionValue π hD m e z)).Finite := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.jacobsonSpace π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have prop := (exceptional_valid π hD hne).props hg
  have hf := (finite_closed_curve hc prop.closed prop.ne_univ).1
  have hsec := (integralFiniteness hK π D hD hne hg hL).2 m e he
  apply (hf.union (hsec.image (sectionValue π hD m e z))).subset
  rintro _ ⟨s,rfl⟩
  by_cases h : sectionValue π hD m e z s ∈ exceptional π D
  · exact .inl h
  · refine Or.inr ⟨s,?_,rfl⟩
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z]
    exact h

/-- At most finitely many times can admit such integral lifts. The map
down from the normalization need only be defined on these point values. -/
theorem Candidate.finite_integral_times (c : Candidate K)
    (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    (hc : topologicalKrullDim C = 1) (hne : D ≠ univ) (hg : GeomLogGeneral π D)
    (e : pullback m (Sp.map (algebraMap A L)) ≅
      pullback ((complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (z : Sp L)
    (down : C → c.X) :
    {n : ℕ | ∃ s, down (sectionValue π hD m e z s) = (⇑c.f)^[n] c.x}.Finite := by
  have hf := finite_section_values π hD m hK hL hc hne hg e he z
  exact ((hf.image down).preimage c.distinct.injOn).subset fun _ hn => by
    obtain ⟨s,hs⟩ := hn
    exact ⟨_,mem_range_self s,hs⟩

end DML
