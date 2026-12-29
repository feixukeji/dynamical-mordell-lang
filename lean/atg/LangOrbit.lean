module

public import DML.Schemes
public import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralSections
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties

/-! Finite rational points off a proper closed locus exclude a dense
nonperiodic orbit over a fixed finitely generated field. -/
@[expose] public section
open AlgebraicGeometry CategoryTheory Function Set Filter
open OAI.NumberTheory.Vojta.Geometry

namespace DML

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    {X : Scheme.{0}} {π : X ⟶ Sp K}

omit [CharZero K] in
theorem eventually_in_exceptional
    (f : X ⟶ X) (hf : f ≫ π = π) (u : Sp L ⟶ X) (hu : u ≫ π = Sp.map (algebraMap K L))
    (z : Sp L) (E : Set X)
    (hfin : {a : Sp L ⟶ X | a ≫ π = Sp.map (algebraMap K L) ∧ Set.range a ⊆ Eᶜ}.Finite)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] (u z))) :
    ∀ᶠ n in atTop, (⇑f)^[n] (u z) ∈ E := by
  let a : ℕ → (Sp L ⟶ X) := Nat.rec u (fun _ v => v ≫ f)
  have hπ (n : ℕ) : a n ≫ π = Sp.map (algebraMap K L) := by
    induction n with
    | zero => exact hu
    | succ i ih =>
      change (a i ≫ f) ≫ π = _
      rw [Category.assoc,hf,ih]
  have ha (n : ℕ) : a n z = (⇑f)^[n] (u z) := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',← ih]
      exact Scheme.Hom.comp_apply _ _ _
  have hai : Function.Injective a := fun i j h => hi (by dsimp only; rw [← ha, ← ha, h])
  have h := (hfin.preimage hai.injOn).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at h
  filter_upwards [h] with n hn
  by_contra hn'
  apply hn
  refine ⟨hπ n, ?_⟩
  rintro _ ⟨w,rfl⟩
  rw [Subsingleton.elim w z, ha]
  exact hn'

theorem general_type_of_inputs
    (exc : ExceptionalLocusTheorem) (fin : IntegralFinitenessTheorem)
    (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    [GeometricallyIntegral π] [IsProjective π]
    (hgt : GeomLogGeneral π ∅) (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π)
    (u : Sp L ⟶ X) (hu : u ≫ π = Sp.map (algebraMap K L))
    (z : Sp L) {Y : Set X} (hY : IsClosed Y) : Visits f (u z) Y := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := IsProjective.isProper π
  have : AlgebraicGeometry.IsNoetherian X :=
    { LocallyOfFiniteType.isLocallyNoetherian π, QuasiCompact.compactSpace_of_compactSpace π with }
  have props := (exc π isClosed_empty (Set.empty_ne_univ (α := X))).props hgt
  have hfin := (fin hK π ∅ isClosed_empty Set.empty_ne_univ hgt hL).1 rfl
  by_contra hb
  have he := eventually_in_exceptional f hf u hu z _ hfin (Visits.injective_of_not hb)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  apply hb
  apply Visits.of_shift N
  apply nondense_dml hdim f.continuous _ hY
  intro hall
  apply props.ne_univ
  apply eq_univ_of_univ_subset
  rw [← hall]
  apply hull_subset props.closed
  intro n
  rw [← iterate_add_apply]
  exact hN _ (by omega)

end DML
