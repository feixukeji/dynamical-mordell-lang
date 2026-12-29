import DivisorFrame
import ContractReturn

/-! Pullback along a surjective birational morphism to a smooth
surface reflects line bundle isomorphisms. -/
noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f]

theorem map_line_coeff (L : Y.Line) (x : X) :
    (f.lineMap L).coeff x = f.mapFn (L.coeff (f x)) := by
  obtain ⟨u,hu⟩ := L.exists_frame (f x)
  have ht := hu.pull f
  have h := ht.toFn
  rw [f.atGen_rawMap] at h
  have he := hu.toFn
  rw [Scheme.Hom.rawMap_apply,← f.mapFn_toFn,he,map_mul] at h
  have hn : Y.atGen u.val ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    have hu' : IsUnit (show Y.Os (f x) from u.val (f x)) := u.isUnit.apply _
    exact ((map_ne_zero_iff _ (Y.toFn_injective _)).mpr hu'.ne_zero) he
  exact mul_right_cancel₀ ((map_ne_zero f.mapFn).mpr hn) h.symm

theorem localUnit_descent (x : X) [ValuationRing (Y.Os (f x))]
    {a : Y.Fn} (h : LocalUnit x (f.mapFn a)) :
    LocalUnit (f x) a := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,c,hc,he⟩ := IsFractionRing.div_surjective (Y.Os (f x)) a
  rw [Y.algebraMap_fn] at he
  have hc' := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hcn : Y.toFn (f x) c ≠ 0 := (map_ne_zero_iff _ (Y.toFn_injective _)).mpr hc'
  have hrel := (div_eq_iff hcn).mp he
  have h' : f.mapOs x b = u.val * f.mapOs x c := by
    apply X.toFn_injective x
    rw [map_mul,← f.mapFn_toFn,← f.mapFn_toFn,hu,hrel,map_mul]
  have hinj : Function.Injective (f.mapOs x) := by
    intro r t h
    apply Y.toFn_injective (f x)
    apply f.mapFn.injective
    rw [f.mapFn_toFn,f.mapFn_toFn,h]
  have h₁ : c ∣ b := by
    rcases ValuationRing.dvd_total c b with h|h
    · exact h
    obtain ⟨r,hr⟩ := h
    have hb : b ≠ 0 := fun hh => hc' (by rw [hr,hh,zero_mul])
    have hunit : IsUnit (f.mapOs x r) := by
      apply IsUnit.of_mul_eq_one u.val
      apply mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hb)
      rw [mul_one,← mul_assoc,← map_mul,← hr,h',mul_comm]
    obtain ⟨v,hv⟩ := (IsUnit.of_map (f.mapOs x) r hunit).exists_right_inv
    exact ⟨v,by rw [hr,mul_assoc,hv,mul_one]⟩
  obtain ⟨r,hr⟩ := h₁
  have hunit : IsUnit r := by
    apply IsUnit.of_map (f.mapOs x)
    have heq : f.mapOs x r = u.val := by
      apply mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hc')
      rw [← map_mul,← hr,h',mul_comm]
    rw [heq]
    exact u.isUnit
  refine ⟨hunit.unit,?_⟩
  rw [← he]
  apply (eq_div_iff hcn).mpr
  rw [hr,map_mul,mul_comm]
  rfl

variable {K : Type} [Field K] (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ]
    (dim : topologicalKrullDim Y = 2)

include ρ dim in
omit [IsProjective ρ] in
theorem birat_picard_injective (hb : Birat f) [AlgebraicGeometry.Surjective f]
    {L M : Y.Line} (h : (f.lineMap L).Isomorphic (f.lineMap M)) : L.Isomorphic M := by
  obtain ⟨u,hu⟩ := h
  have hr : (f.lineMap (M/L)).Reg u.val := by
    rw [map_div]
    exact principal_mul_eq_iff.mp hu
  obtain ⟨a,ha⟩ := hb.bijective_mapFn.surjective (X.atGen u.val)
  have hne : a ≠ 0 := by
    intro e
    rw [e,map_zero] at ha
    exact (u.isUnit.map X.atGen).ne_zero ha.symm
  apply frame_iso ρ dim hne
  intro y hy
  obtain ⟨x,rfl⟩ := f.surjective y
  have := dvr_prime (rank_two ρ dim) (f x) hy
  apply localUnit_descent f x
  rw [map_mul,ha,← map_line_coeff,← (hr x).toFn]
  exact LocalUnit.of_unit (u.isUnit.apply x)

end DML.Picard
