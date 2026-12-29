module

public import MaximalTangent
public import CriticalProjection

/-! A periodic point of maximal attraction has no second inverse branch.
The singleton condition in the definition of maximalCycles is thus automatic. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Filter Topology Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

variable {X : Scheme.{0}}

theorem MaximalAttraction.no_gap {f : X ⟶ X} {z : X} {d : ℕ}
    (h : MaximalAttraction f z d) {b C : ℝ} (hb : 1 ≤ b) (hlt : b < d)
    (hu : ∀ k : ℕ, (attract f z k : ℝ) ≤ C * b^k) : False := by
  obtain ⟨t,hbt,ht⟩ := exists_between hlt
  have hb' := zero_lt_one.trans_le hb
  have ht' := hb'.trans hbt
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb'.le ht'.le)
    ((div_lt_one ht').mpr hbt)).const_mul C
  rw [mul_zero] at hsmall
  obtain ⟨k,hk,hk',hh⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((h.eventually (eventually_gt_nhds ht)).and
      (hsmall.eventually (eventually_lt_nhds zero_lt_one)))).exists
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos ht' k)] at hh
  exact hk'.not_ge ((Real.rpow_le_rpow (Nat.cast_nonneg _) ((hu k).trans hh.le)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (Real.pow_rpow_inv_natCast ht'.le hk.ne'))

variable {K : Type} [Field K] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f] {z : X}
    (hz : IsClosed {z}) {d : ℕ} (hd : 1 < d) (hr : coverDegree f ≤ d^2)

omit [IsFinite f] [IsDominant f] [AlgebraicGeometry.IsIntegral X] in
theorem fixed_fibre_length (hf : f z = z) (k : ℕ) :
    localLength (morphismIterate f (k+1)) z =
      localLength (morphismIterate f k) z * localLength f z := by
  rw [iterate_first]
  change Module.length (X.Os z) (X.Os z ⧸ Extension.fibreIdeal (f ≫ morphismIterate f k) z) = _
  rw [Extension.fibre_comp]
  exact ((show (f.mapOs z).Flat from Flat.stalkMap f z).length_map _).trans
    (by change localLength (morphismIterate f k) (f z) * localLength f z = _
        rw [hf])

include π dim hz hd hr

theorem maximal_full_length (hf : f z = z) (h : MaximalAttraction f z d) :
    (localLength f z).toNat = d^2 := by
  have hle := (length_degree π f z (image_closed f hz)).1
  have he : (localLength f z).toNat ≤ d^2 :=
    (show (localLength f z).toNat ≤ coverDegree f by
      simpa using ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans hr
  apply he.antisymm
  by_contra! hlt
  have ht : ((localLength f z).toNat : ℝ) < (d:ℝ)^2 := by exact_mod_cast hlt
  have hc : ContinuousAt (fun b : ℝ => b^2) (d:ℝ) := by fun_prop
  have hh := ((continuousAt_const.eventually_lt hc ht).and
    (eventually_gt_nhds (by exact_mod_cast hd : (1:ℝ) < d))).filter_mono
      (nhdsWithin_le_nhds (s := Iio (d:ℝ)))
  obtain ⟨b,⟨hb,hb'⟩,hbd⟩ := (hh.and eventually_mem_nhdsWithin).exists
  let u (k : ℕ) := (localLength (morphismIterate f k) z).toNat
  have hu (k : ℕ) : u (k+1) = u k * (localLength f z).toNat := by
    unfold u
    rw [fixed_fibre_length f hf,ENat.toNat_mul]
  have hv (k n : ℕ) (hn : n+n < attract f z k) : n*n ≤ u k := by
    have hlen := surface_length (rank_two π dim) z hz n
      ((localIdeal_le_attract π dim f hz hf hr k).trans (Ideal.pow_le_pow_right hn.le))
    have := iterate_dominant f k
    obtain ⟨_,_⟩ := finite_flat_iterate f k
    change _ ≤ localLength (morphismIterate f k) z at hlen
    rw [← ENat.natCast_toNat (finite_local_length (morphismIterate f k) π z hz)] at hlen
    unfold u
    exact_mod_cast hlen
  obtain ⟨C,_,hC⟩ := sqrt_stride (attract f z) u Nat.one_pos hu hv hb'.le (by simpa using hb.le)
  exact h.no_gap hb'.le hbd hC

theorem maximal_singleton (hf : f z = z) (h : MaximalAttraction f z d) :
    (⇑f) ⁻¹' {z} = {z} := by
  have he := maximal_full_length π dim f hz hd hr hf h
  refine Set.Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr hf)
  by_contra hne
  have ht := strict_cycle_length f π hz (a := 1) hf ⟨y,hy,hne⟩
  rw [show morphismIterate f 1 = f by simp [morphismIterate],pow_one,he] at ht
  exact ht.not_ge hr

end DML.Ramification
