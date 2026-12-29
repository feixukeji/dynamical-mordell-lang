import CurveExceptions
import TameDerivative

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing Function IsDiscreteValuationRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

private theorem curve_ideal_le {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) (d : ℕ)
    (h : Module.length R (R ⧸ I) = d) : I ≤ IsLocalRing.maximalIdeal R ^ d := by
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  by_contra hn
  have hle : IsLocalRing.maximalIdeal R ^ d ≤ I := by
    have hh := le_total (e I) (e (IsLocalRing.maximalIdeal R ^ d))
    exact hh.elim (fun h => (hn (e.le_iff_le.mp h)).elim) (fun h => e.le_iff_le.mp h)
  have hlt : IsLocalRing.maximalIdeal R ^ d < I := lt_of_le_of_ne hle (fun e => hn e.ge)
  have hh := Order.coheight_add_one_le hlt
  rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, h] at hh
  have hh' : d + 1 ≤ d := by exact_mod_cast hh
  omega

theorem jacobian_order_of_length {K : Type} [Field K] [CharZero K]
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] {π : C ⟶ Sp K}
    (h : SmoothN π 1) (u : C ⟶ C) (hu : u ≫ π = π) (z : C)
    (hz : IsClosed {z}) (huz : IsClosed {u z}) {d : ℕ} (hd : 0 < d)
    (hlen : localLength u z = d) :
    h.jacobian h hu z ∈ IsLocalRing.maximalIdeal (C.Os z) ^ (d-1) := by
  classical
  have := h.smooth
  have := π.isRegularLocalRing z
  have e := π.rdim_eq z
  rw [h.rdim, height_zero_of_closed hz, zero_add, Scheme.coheight_of_regular] at e
  have : IsDiscreteValuationRing (C.Os z) := dvr_of_embedding_dim _
    (by exact_mod_cast e.symm)
  obtain ⟨b,hb,hb'⟩ := curve_parameter (u z) huz h
  have hi : (IsLocalRing.maximalIdeal (C.Os (u z))).map (u.mapOs z) ≤ IsLocalRing.maximalIdeal (C.Os z)^d :=
    curve_ideal_le _ d hlen
  have hb0 : b 0 ∈ IsLocalRing.maximalIdeal (C.Os (u z)) := hb' ▸ Ideal.subset_span (mem_singleton _)
  have hmem : u.mapOs z (b 0) ∈ IsLocalRing.maximalIdeal (C.Os z)^d :=
    hi (Ideal.mem_map_of_mem _ hb0)
  let D := diffVolume h z (u.mapOs z ∘ b) 0
  have hh := (diff_rule h z (u.mapOs z ∘ b) 0).powers (IsLocalRing.maximalIdeal (C.Os z)) (d-1)
    (show u.mapOs z (b 0) ∈ IsLocalRing.maximalIdeal (C.Os z) ^ (d-1+1) by simpa [Nat.sub_add_cancel hd] using hmem)
  rw [diff_chain h h u hu z b 0 (b 0)] at hh
  have hunit : IsUnit (u.mapOs z (diffVolume h (u z) b 0 (b 0))) := by
    apply IsUnit.map
    simpa [diffVolume, Function.update_eq_self] using h.volume_chart hb
  exact (Ideal.mul_unit_mem_iff_mem _ hunit).mp hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem curve_exceptional_few_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] (π : C ⟶ Sp K)
    [IsProjective π] (h : SmoothN π 1) (u : C ⟶ C) [IsFinite u] [IsDominant u]
    (hu : u ≫ π = π) {d : ℕ} (hd : 1 < d) (hdeg : coverDegree u = d)
    {a b c : C} (ha : a ∈ exceptionalPoints u) (hb : b ∈ exceptionalPoints u)
    (hc : c ∈ exceptionalPoints u) : a = b ∨ a = c ∨ b = c := by
  classical
  have := h.smooth
  have : Flat u := u.flat_of_smooth_lqf π π (fun x => by rw [h.rdim, h.rdim])
  have hdim : topologicalKrullDim C = 1 := dim_curve h
  let J := h.jacobian h hu
  have hreg : (canonical π / u.lineMap (canonical π)).Reg J := h.reg_jacobian h hu
  have hn : J ≠ 0 := fun hh => jacobian_ne_zero h h u hu (genericPoint C) (congrFun hh _)
  have hdeg' : degree (canonical π / u.lineMap (canonical π)) ≤ (2:ℤ) * (d-1) := by
    rw [degree_div π hdim, flat_projection π hdim π hdim u hu, hdeg]
    have hh := canonical_floor h
    have hd' : (0:ℤ) ≤ (d:ℤ)-1 := by omega
    nlinarith
  have hzero : zeros J ≤ 2*(d-1) := by
    rw [degree_eq_zeros π hdim hreg hn] at hdeg'
    have he : (d:ℤ)-1 = (↑(d-1):ℤ) := by omega
    rw [he] at hdeg'
    exact_mod_cast hdeg'
  have hf := finiteZeros π hdim.le hreg hn
  have hpos (z : C) (hz : z ∈ exceptionalPoints u) : d-1 ≤ (vanishing J z).toNat := by
    have hh := exceptional_next_fibre u hz
    have hl := singleton_length π u z hh.1 hh.2
    rw [hdeg] at hl
    have hz' : IsClosed {z} := hz.1
    have hj := jacobian_order_of_length h u hu z hz' hh.1 (by omega : 0 < d) hl
    have := π.isRegularLocalRing z
    have e := π.rdim_eq z
    rw [h.rdim, height_zero_of_closed hz', zero_add, Scheme.coheight_of_regular] at e
    have := dvr_of_embedding_dim (C.Os z) (by exact_mod_cast e.symm)
    have hv := (val_pow_mem (J z) (d-1)).mp hj
    let t := (addVal (C.Os z) (J z)).toNat
    have ht : addVal (C.Os z) (J z) = (t:ℕ∞) :=
      (ENat.natCast_toNat (mt addVal_eq_top_iff.mp (jacobian_ne_zero h h u hu z))).symm
    have he : vanishing J z = (t:ℕ∞) := by
      change Module.length (C.Os z) ((C.Os z) ⧸ Ideal.span {J z}) = _
      rw [span_of_val _ ht, length_quotient_pow_maximalIdeal]
    rw [ht] at hv
    rw [he, ENat.toNat_natCast]
    exact_mod_cast hv
  let F : C → ℕ := fun z => (vanishing J z).toNat
  have hF : Function.HasFiniteSupport F := by
    apply hf.finite.subset
    intro z hz
    change F z ≠ 0 at hz
    change vanishing J z ≠ 0
    intro he
    exact hz (by simp [F, he])
  by_contra! hne
  obtain ⟨hab,hac,hbc⟩ := hne
  have hd0 : 0 < d-1 := by omega
  have hsub : ({a,b,c} : Finset C) ⊆ hF.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    all_goals apply (Set.Finite.mem_toFinset hF).mpr
    · exact Nat.ne_of_gt (hd0.trans_le (hpos _ ha))
    · exact Nat.ne_of_gt (hd0.trans_le (hpos _ hb))
    · exact Nat.ne_of_gt (hd0.trans_le (hpos _ hc))
  have hlow : 3*(d-1) ≤ ∑ z ∈ hF.toFinset, F z := calc
    3*(d-1) = ∑ _z ∈ ({a,b,c} : Finset C), (d-1) := by simp [hab,hac,hbc]
    _ ≤ ∑ z ∈ ({a,b,c} : Finset C), F z := by
      apply Finset.sum_le_sum
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hpos _ ha
      · exact hpos _ hb
      · exact hpos _ hc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
  have he : zeros J = ∑ z ∈ hF.toFinset, F z := by
    change (∑ᶠ z, F z) = _
    exact finsum_eq_sum F hF
  omega

end DML.Ramification
