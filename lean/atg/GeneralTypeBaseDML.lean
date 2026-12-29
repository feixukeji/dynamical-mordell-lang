import OpenModel
import ClosedVisit
import RationalVertices

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim X ≤ 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] [GeometricallyIntegral ρ]
    (db : topologicalKrullDim B = 1) (hg : GeomLogGeneral ρ ∅)
    (p : X ⟶ B) [IsDominant p] (hp : p ≫ ρ = π)
    (f : X ⟶ X) (hf : f ≫ π = π)
    (fg : (⊤ : IntermediateField ℚ K).FG)

include dim db hg hp hf fg

theorem general_type_base_dml : SchemeDML f := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f π
  have : IsProper (p ≫ ρ) := by rw [hp]; infer_instance
  have : IsProper p := IsProper.of_comp p ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  intro x Y hY
  by_contra bad
  obtain ⟨m,hm,hbad⟩ := closed_tail dim f hY bad
  let y := (⇑f)^[m] x
  apply hbad
  refine (points_of_fg (π := π) (fun t => IsClosed {t} → Visits f t Y) ?_ y) hm
  intro L _ _ hL u hu z hz
  let E := exceptional ρ ∅
  have hE := (exceptional_valid ρ isClosed_empty empty_ne_univ).props hg
  have hfin := (integralFiniteness fg ρ ∅ isClosed_empty empty_ne_univ hg hL).1 rfl
  let S := (E ∪ ((fun a : Sp L ⟶ B => a z) ''
    {a : Sp L ⟶ B | a ≫ ρ = Sp.map (algebraMap K L) ∧ range a ⊆ Eᶜ})) ∩
      {b : B | IsClosed {b}}
  have hSfin : S.Finite := (((finite_closed_curve db hE.closed hE.ne_univ).1).union
    (hfin.image fun a => a z)).subset inter_subset_left
  have hSclosed : IsClosed S := by
    have he : S = ⋃ b ∈ S, ({b} : Set B) := by ext b; simp
    rw [he]
    exact hSfin.isClosed_biUnion fun b hb => hb.2
  have hSproper : S ≠ univ := by
    intro e
    have hh : IsClosed {genericPoint B} := (show genericPoint B ∈ S by rw [e]; exact mem_univ _).2
    have he := Scheme.dim_eq_height (x := genericPoint B) (fun z => genericPoint_specializes z)
    rw [db, Ramification.height_zero_of_closed hh] at he
    exact (by decide : (1 : WithBot ℕ∞) ≠ 0) he
  have hzn (n : ℕ) : IsClosed {((⇑f)^[n] (u z))} := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [iterate_succ_apply']
      simpa using f.isClosedMap _ ih
  have horb (n : ℕ) : p ((⇑f)^[n] (u z)) ∈ S := by
    let a := u ≫ morphismIterate f n ≫ p
    have ha : a ≫ ρ = Sp.map (algebraMap K L) := by
      dsimp [a]
      rw [Category.assoc,Category.assoc,hp,iterate_over f π hf,hu]
    have he : a z = p ((⇑f)^[n] (u z)) := by
      simp only [a,Scheme.Hom.comp_apply,iterate_apply]
    rw [← he]
    refine ⟨?_,?_⟩
    · by_cases ht : a z ∈ E
      · exact Or.inl ht
      · refine Or.inr ⟨a,⟨ha,?_⟩,rfl⟩
        rintro _ ⟨t,rfl⟩
        rwa [Subsingleton.elim t z]
    · rw [he]
      simpa using p.isClosedMap _ (hzn n)
  apply nondense_dml dim f.continuous _ hY
  intro full
  have hs : hull f (u z) ⊆ (⇑p) ⁻¹' S := hull_subset (hSclosed.preimage p.continuous) horb
  have hpS : range (⇑p) ⊆ S := by
    rintro _ ⟨t,rfl⟩
    exact hs (full.ge (mem_univ t))
  apply hSproper
  apply eq_univ_of_univ_subset
  rw [← p.denseRange.closure_range]
  exact closure_minimal hpS hSclosed

end DML
