module
public import Mathlib.FieldTheory.RatFunc.Luroth

@[expose] public noncomputable section
namespace DML.Eigen

set_option backward.isDefEq.respectTransparency false in
theorem simple_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (L : IntermediateField K F) (hL : L ≠ ⊥) (j : L →ₐ[K] RatFunc K)
    (φ : F →ₐ[K] F) (hφ : ∀ x ∈ L, φ x ∈ L) :
    ∃ r : F, r ∈ L ∧ r ∉ (⊥ : IntermediateField K F) ∧
      L = IntermediateField.adjoin K {r} ∧ φ r ∈ IntermediateField.adjoin K {r} := by
  classical
  let E := j.fieldRange
  have hE : E ≠ ⊥ := by
    intro he
    apply hL
    apply le_antisymm _ bot_le
    intro a ha
    have hj : j (⟨a,ha⟩ : L) ∈ E := ⟨⟨a,ha⟩, rfl⟩
    rw [he] at hj
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hj
    have hh : algebraMap K L c = (⟨a,ha⟩ : L) := by
      apply (RingHom.injective j.toRingHom)
      simpa using hc
    exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hh⟩
  let g := RatFunc.Luroth.generator E
  let r₀ : L := j.equivFieldRange.symm ⟨g, RatFunc.Luroth.generator_mem⟩
  have hr₀ : j r₀ = g := by
    exact congrArg Subtype.val (j.equivFieldRange.apply_symm_apply _)
  have htop : IntermediateField.adjoin K {r₀} = ⊤ := by
    apply IntermediateField.map_injective j
    rw [IntermediateField.adjoin_map, Set.image_singleton, hr₀,
      ← RatFunc.Luroth.eq_adjoin_generator, ← j.fieldRange_eq_map]
  let r : F := r₀
  have hr : r ∈ L := r₀.property
  have hgen : L = IntermediateField.adjoin K {r} := by
    apply le_antisymm
    · intro a ha
      have hh : (⟨a,ha⟩ : L) ∈ IntermediateField.adjoin K {r₀} := htop ▸ trivial
      have hm : a ∈ IntermediateField.map L.val (IntermediateField.adjoin K {r₀}) :=
        ⟨⟨a,ha⟩,hh,rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
      exact hm
    · exact IntermediateField.adjoin_simple_le_iff.mpr hr
  have hnot : r ∉ (⊥ : IntermediateField K F) := by
    intro hr'
    apply hL
    rw [hgen]
    exact le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hr') bot_le
  exact ⟨r, hr, hnot, hgen, hgen ▸ hφ _ hr⟩

end DML.Eigen
