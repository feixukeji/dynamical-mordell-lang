module

public import LinearPencil
public import LineIncidence

/-! A section defining a different incident line has order one on the given line. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem line_section_not_square (l m : Line K) (hne : l.carrier ≠ m.carrier)
    {p : space K} (hp : IsClosed {p}) (hl : p ∈ l.carrier) (hm : p ∈ m.carrier)
    {z : source K} (hz : l.incl z = p)
    {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (he : ∀ w : space K, ¬ IsUnit (s w) ↔ w ∈ m.carrier) :
    l.incl.rawMap s z ∉ maximalIdeal ((source K).Os z)^2 := by
  classical
  have := l.closed_immersion
  have := Line.integral_source K
  have := IsProjective.of_isClosedImmersion l.incl
  have := IsProjective.comp l.incl (base K)
  have hpz : IsClosed {z} := IntegralFibers.reflects_closed l.incl z (hz.symm ▸ hp)
  let t := l.incl.rawMap s
  have ht : (l.incl.lineMap (hyperplane K)).Reg t := hs.pull l.incl
  have hzero : t ≠ 0 := by
    intro ht0
    have hsub : l.carrier ⊆ m.carrier := by
      rintro w ⟨v,rfl⟩
      exact (he _).mp (fun hu => ((l.incl.isUnit_rawMap s v).mpr hu).ne_zero
        (congrFun ht0 v))
    obtain ⟨w,hw,hwne,_⟩ := l.second_image hp hl
    exact hne (Line.pair_unique l m hp hwne.symm hl hw hm (hsub hw))
  have hdeg := l.degree_one
  have hf := finiteZeros (lineBase K) (by rw [Line.source_dim]) ht hzero
  have hdz := degree_eq_zeros (lineBase K) (Line.source_dim K) ht hzero
  rw [hdeg] at hdz
  intro hsq
  have := (Line.source_smooth K).smooth
  have := (lineBase K).isRegularLocalRing z
  have := (lineBase K).isDomain_os z
  have hdim := (lineBase K).rdim_eq z
  rw [(Line.source_smooth K).rdim, height_zero_of_closed hpz, zero_add,
    Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((source K).Os z)
    (Nat.cast_injective (R := ℕ∞) hdim.symm)
  have hv : (2 : ℕ∞) ≤ vanishing t z := by
    change (↑(2 : ℕ) : ℕ∞) ≤ vanishing t z
    rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal ((source K).Os z) 2,
      vanishing, Module.length_quotient, Module.length_quotient]
    exact Order.coheight_anti ((Ideal.span_singleton_le_iff_mem _).mpr hsq)
  have hv' : 2 ≤ (vanishing t z).toNat :=
    ENat.toNat_le_toNat hv (hf.length z).ne
  have hle : (vanishing t z).toNat ≤ zeros t := by
    change _ ≤ ∑ᶠ w : source K, (vanishing t w).toNat
    exact single_le_finsum z (hf.finite.subset (fun w hw h => hw (congrArg ENat.toNat h)))
      (fun _ => Nat.zero_le _)
  have hz' : zeros t = 1 := by exact_mod_cast hdz.symm
  omega

theorem section_not_square (l m : Line K) (hne : l.carrier ≠ m.carrier)
    {p : space K} (hp : IsClosed {p}) (hl : p ∈ l.carrier) (hm : p ∈ m.carrier)
    {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (he : ∀ w : space K, ¬ IsUnit (s w) ↔ w ∈ m.carrier) :
    s p ∉ maximalIdeal ((space K).Os p)^2 := by
  obtain ⟨z,hz⟩ := hl
  intro hs2
  apply line_section_not_square l m hne hp ⟨z,hz⟩ hm hz hs he
  have hh := IsLocalRing.map_maximalIdeal_le (l.incl.mapOs' z p hz)
  have hh' := pow_le_pow_left' hh 2
  rw [← Ideal.map_pow] at hh'
  have := hh' (Ideal.mem_map_of_mem (l.incl.mapOs' z p hz) hs2)
  change l.incl.mapOs' z p hz (s p) ∈ _ at this
  subst p
  exact this

end DML.ProjectivePlane
