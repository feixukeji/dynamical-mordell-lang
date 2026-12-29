module

public import FiniteExceptional
import PeriodicLength

/-! A dominant endomorphism preserving an ample class is an isomorphism. -/
@[expose] public noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

private theorem unit_weight_bound {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) (hp : (f.lineMap H).Isomorphic H) :
    coverDegree f ≤ 4 := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have : IsProjective (f ≫ π) := by rw [hf]; infer_instance
  obtain ⟨v,hv⟩ := function_basis f
  obtain ⟨m,s,hs,hn,ht⟩ := (ha.big.eventually_ratios 1 (finite_range v)).exists
  have he : Eff (H^m) := by
    have hs' : (H^m).Reg s := by simpa using hs
    exact eff_iff_atGen.mpr ⟨s,hs',hn⟩
  obtain ⟨C,hC⟩ := quadratic_sections π dim (H^m)
  have step (n : ℕ) : (coverDegree f : ℤ) * hd π ((H^m)^n) ≤
      hd π ((H^m)^(n+1)) := by
    have h := section_growth π f (M := H^m * 1) v hv s hn
      (fun i => ht _ (mem_range_self _)) ((H^m)^n)
    rw [hf,mul_one,map_pow,map_pow,hd_congr π ((LineBundle.Isomorphic.refl _).mul ((hp.pow m).pow n)), ← pow_succ'] at h
    exact h
  have mono (n : ℕ) : hd π ((H^m)^(n+1)) ≤ hd π ((H^m)^(1+2*n)) := by
    have h := hd_le_mul π (he.pow n) ((H^m)^(n+1))
    have heq : n + 1 + n = 1 + 2*n := by omega
    rwa [← pow_add, heq] at h
  have h := top_rate (fun n => hd π ((H^m)^n)) _ 2 1 C (by decide)
    (by rw [pow_zero]; exact (eff_iff_hd π).mp eff_one)
    (fun n => (step n).trans (mono n)) hC
  exact h

theorem unit_weight_iso {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) (hp : (f.lineMap H).Isomorphic H) : IsIso f := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have h := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [h.rdim,h.rdim])
  have hi (n : ℕ) : ((morphismIterate f n).lineMap H).Isomorphic H := by
    induction n with
    | zero => simp [morphismIterate, Scheme.Hom.id_lineMap, LineBundle.Isomorphic.refl]
    | succ n ih =>
      rw [morphismIterate, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
      exact (hp.pull (morphismIterate f n)).trans ih
  have := (finite_flat_iterate f 3).1
  let := iterate_dominant f 3
  have he := unit_weight_bound π dim (morphismIterate f 3)
    (iterate_over f π hf 3) ha (hi 3)
  rw [degree_iterate f 3] at he
  have hb : coverDegree f ≤ 1 := by
    by_contra! hbig
    have hh : 2^3 ≤ coverDegree f ^ 3 := Nat.pow_le_pow_left hbig 3
    omega
  exact degree_one_iso (normal_of_smooth π) f hb

end DML.Picard
