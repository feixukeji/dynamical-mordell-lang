import LineRamification
import RadialParameters

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

private theorem pair_generates {K R : Type} [Field K] [CommRing R]
    [IsRegularLocalRing R] (ι : K →+* R) (σ : R →+* K) [IsLocalHom σ]
    (hι : ∀ a, σ (ι a) = a) (hd : embeddingDim R = 2)
    {x y : R} (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hxy : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → ι a * x + ι b * y ∉ maximalIdeal R ^ 2) :
    maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y} := by
  classical
  have hs (z : R) : z - ι (σ z) ∈ maximalIdeal R := subtract_constant ι σ hι z
  have hres : Function.Surjective (fun a : K => residue R (ι a)) := by
    intro b
    obtain ⟨z,rfl⟩ := residue_surjective b
    refine ⟨σ z, ?_⟩
    have h := (residue_eq_zero_iff _).mpr (hs z)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  let z : Fin 2 → maximalIdeal R := ![⟨x,hx⟩,⟨y,hy⟩]
  have hi : LinearIndependent (ResidueField R) (fun i => jet R (z i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    choose c hc using fun i => hres (g i)
    have hg' : (∑ i, ι (c i) * (z i).val) ∈ maximalIdeal R ^ 2 := by
      have hh : jet R (∑ i, (ι (c i)) • z i) = 0 := by
        rw [map_sum]
        calc
          _ = ∑ i, g i • jet R (z i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul, ← hc i]
            exact (IsScalarTower.algebraMap_smul (ResidueField R) (ι (c i)) _).symm
          _ = 0 := hg
      have hh' := ((maximalIdeal R).toCotangent_eq_zero _).mp hh
      change (↑(∑ i, ι (c i) • z i) : R) ∈ maximalIdeal R ^ 2 at hh'
      simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hh'
    have hc0 : c 0 = 0 ∧ c 1 = 0 := by
      by_contra! h
      apply hxy (c 0) (c 1) (by tauto)
      simpa [Fin.sum_univ_two, z] using hg'
    intro i
    fin_cases i
    · simpa [hc0.1] using (hc 0).symm
    · simpa [hc0.2] using (hc 1).symm
  have hker := IsRegularLocalRing.ker_eq_span (residue R) residue_surjective z
    (fun i => (residue_eq_zero_iff _).mpr (z i).property) hi
  have hc : Nat.card (Fin 2) = (RingHom.ker (residue R)).cotangentRank := by
    rw [show RingHom.ker (residue R) = maximalIdeal R from
      Ideal.ext fun t => residue_eq_zero_iff t]
    have ht : (maximalIdeal R).cotangentImage = ⊤ := by
      apply top_unique
      intro v _
      obtain ⟨a,rfl⟩ := (maximalIdeal R).toCotangent_surjective v
      exact Ideal.mem_cotangentImage.mpr ⟨a,a.property,rfl⟩
    rw [Ideal.cotangentRank,ht,finrank_top]
    change Nat.card (Fin 2) = embeddingDim R
    simpa using hd.symm
  specialize hker hc
  rw [show RingHom.ker (residue R) = maximalIdeal R from
    Ideal.ext fun t => residue_eq_zero_iff t] at hker
  rw [hker]
  have hr : range (fun i => (z i).val) = {x,y} := by
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [z]
    · intro ht
      rcases ht with rfl | ht
      · exact ⟨0,rfl⟩
      · exact ⟨1,ht.symm⟩
  rw [hr, Ideal.span_insert]


private theorem raw_zero_on_line {K : Type} [Field K] [IsAlgClosed K]
    (m : Line K) {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier) : m.incl.rawMap t = 0 := by
  have := Line.integral_source K
  have hr := ht.pull m.incl
  have hg : (source K).atGen (m.incl.rawMap t) = 0 := by
    let _ := (source K).fieldGeneric
    have hn : ¬ IsUnit (m.incl.rawMap t (genericPoint (source K))) :=
      fun h => (he _).mpr (mem_range_self _) ((m.incl.isUnit_rawMap _ _).mp h)
    have hz : m.incl.rawMap t (genericPoint (source K)) = 0 :=
      not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hn)
    have hh := (hr (genericPoint (source K))).toFn
    rw [hz, map_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left
      ((m.incl.lineMap (hyperplane K)).coeff_ne_zero _)
  apply hr.eq_of_atGen_eq (LineBundle.reg_zero _)
  simpa using hg

set_option backward.isDefEq.respectTransparency false in
private theorem combo_not_square {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (l m : Line K) (hne : l.carrier ≠ m.carrier) {p : space K}
    (hc : IsClosed {p}) (hl : p ∈ l.carrier) (hm : p ∈ m.carrier)
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (he' : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier)
    {α β : K} (hα : α ≠ 0) :
    (base K).spOs p α * s p + (base K).spOs p β * t p ∉
      maximalIdeal ((space K).Os p)^2 := by
  obtain ⟨z,hz⟩ := hm
  subst p
  have hzero := raw_zero_on_line m ht he'
  have ht0 : m.incl.mapOs z (t (m.incl z)) = 0 := by
    rw [← Scheme.Hom.rawMap_apply, hzero]
    rfl
  have hs' := line_section_not_square m l hne.symm hc (mem_range_self z) hl rfl hs he
  intro h
  let ψ := m.incl.mapOs z
  have hh : ψ ((base K).spOs (m.incl z) α) * ψ (s (m.incl z)) ∈
      maximalIdeal ((source K).Os z)^2 := by
    have hh' := Ideal.mem_map_of_mem ψ h
    rw [Ideal.map_pow] at hh'
    have hle := pow_le_pow_left' (map_maximalIdeal_le ψ) 2
    have hh'' := hle hh'
    rw [map_add, map_mul, map_mul, ht0, mul_zero, add_zero] at hh''
    exact hh''
  have hu : IsUnit (ψ ((base K).spOs (m.incl z) α)) :=
    ((isUnit_iff_ne_zero.mpr hα).map ((ψ).comp ((base K).spOs (m.incl z))))
  apply hs'
  exact (show ψ (s (m.incl z)) ∈ maximalIdeal ((source K).Os z)^2 from
    ((Ideal.unit_mul_mem_iff_mem _ hu).mp hh))

set_option backward.isDefEq.respectTransparency false in
theorem line_pair_germs {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (l m : Line K) (hne : l.carrier ≠ m.carrier) {p : space K}
    (hc : IsClosed {p}) (hl : p ∈ l.carrier) (hm : p ∈ m.carrier)
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (he' : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier) :
    maximalIdeal ((space K).Os p) = Ideal.span {s p} ⊔ Ideal.span {t p} := by
  classical
  obtain ⟨σ,hσ,hι⟩ := exists_stalk_coefficient_retraction (base K) p hc
  have := hσ
  have := (base K).isRegularLocalRing p
  have hx : s p ∈ maximalIdeal ((space K).Os p) := mem_nonunits_iff.mpr ((he p).mpr hl)
  have hy : t p ∈ maximalIdeal ((space K).Os p) := mem_nonunits_iff.mpr ((he' p).mpr hm)
  apply pair_generates ((base K).spOs p) σ hι (plane_embedding_dim hc) hx hy
  intro α β h
  rcases h with h | h
  · exact combo_not_square l m hne hc hl hm hs ht he he' h
  · rw [add_comm]
    exact combo_not_square m l hne.symm hc hm hl ht hs he' he h

end DML.ProjectivePlane
