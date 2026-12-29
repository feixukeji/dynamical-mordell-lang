import CurveRamificationOrder
import OriginalMarkedChain

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane
open scoped ENat

private theorem marked_ideal_le {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) (d : ℕ)
    (h : Module.length R (R ⧸ I) = d) : I ≤ maximalIdeal R ^ d := by
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  by_contra hn
  have hle : maximalIdeal R ^ d ≤ I := by
    have hh := le_total (e I) (e (maximalIdeal R ^ d))
    exact hh.elim (fun h => (hn (e.le_iff_le.mp h)).elim) (fun h => e.le_iff_le.mp h)
  have hlt : maximalIdeal R ^ d < I := lt_of_le_of_ne hle (fun e => hn e.ge)
  have hh := Order.coheight_add_one_le hlt
  rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, h] at hh
  have hh' : d + 1 ≤ d := by exact_mod_cast hh
  omega

set_option backward.isDefEq.respectTransparency false in
theorem jacobian_order_of_local_length {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Sp K} {q : Y ⟶ Sp K} (h : SmoothN π 1) (v : SmoothN q 1)
    (u : Y ⟶ X) (hu : u ≫ π = q) (z : Y)
    (hz : IsClosed {z}) (huz : IsClosed {u z}) {d : ℕ} (hd : 0 < d)
    (hlen : localLength u z = d) :
    h.jacobian v hu z ∈ maximalIdeal (Y.Os z) ^ (d-1) := by
  have := v.smooth
  have := q.isRegularLocalRing z
  have := q.isDomain_os z
  have e := q.rdim_eq z
  rw [v.rdim, height_zero_of_closed hz, zero_add, Scheme.coheight_of_regular] at e
  have : IsDiscreteValuationRing (Y.Os z) := dvr_of_embedding_dim _ (by exact_mod_cast e.symm)
  obtain ⟨b,hb,hb'⟩ := curve_parameter (u z) huz h
  have hi : (maximalIdeal (X.Os (u z))).map (u.mapOs z) ≤ maximalIdeal (Y.Os z)^d :=
    marked_ideal_le _ d hlen
  have hb0 : b 0 ∈ maximalIdeal (X.Os (u z)) := hb' ▸ Ideal.subset_span (mem_singleton _)
  have hmem := hi (Ideal.mem_map_of_mem (u.mapOs z) hb0)
  have hh := (diff_rule v z (u.mapOs z ∘ b) 0).powers (maximalIdeal (Y.Os z)) (d-1)
    (show u.mapOs z (b 0) ∈ maximalIdeal (Y.Os z) ^ (d-1+1) by
      simpa only [Nat.sub_add_cancel hd] using hmem)
  rw [diff_chain h v u hu z b 0 (b 0)] at hh
  have hunit : IsUnit (u.mapOs z (diffVolume h (u z) b 0 (b 0))) := by
    apply IsUnit.map
    simpa [diffVolume, Function.update_eq_self] using h.volume_chart hb
  exact (Ideal.mul_unit_mem_iff_mem _ hunit).mp hh

theorem jacobian_nonunit_of_local_length {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Sp K} {q : Y ⟶ Sp K} (h : SmoothN π 1) (v : SmoothN q 1)
    (u : Y ⟶ X) (hu : u ≫ π = q) (z : Y)
    (hz : IsClosed {z}) (huz : IsClosed {u z}) {d : ℕ} (hd : 1 < d)
    (hlen : localLength u z = d) : ¬ IsUnit (h.jacobian v hu z) := by
  have hh := jacobian_order_of_local_length h v u hu z hz huz (by omega : 0 < d) hlen
  exact fun hu => (mem_nonunits_iff.mp
    ((Ideal.pow_le_self (by omega : d-1 ≠ 0)) hh)) hu

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem marked_canonical_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X}
    (c : NormalizedChain π f) {D : Set X} (h : c.MarkedLow D) (i : ℕ)
    (hi : (c.places D i).ncard = 2) : degree (canonical (c.base i)) = -2 := by
  have := (c.curves i).integral
  have := (c.curves i).projective
  have hlo := canonical_floor (c.curves i).smooth
  have hhi := (h i).2.2
  change degree (canonical (c.base i)) + ((c.places D i).ncard : ℤ) ≤ 0 at hhi
  rw [hi] at hhi
  change -2 ≤ degree (canonical (c.base i)) at hlo
  omega

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem marked_ramification {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} (hf : f ≫ π = π)
    {D : Set X} (hD : IsClosed D) (c : NormalizedChain π f) (h : c.MarkedLow D)
    (hoff : ∀ i, c.x i ∉ D) (i : ℕ)
    (hi : (c.places D i).ncard = 2) (hj : (c.places D (i+1)).ncard = 2)
    {e : ℕ} (he : 1 < e) (hdeg : coverDegree (c.step i) = e)
    (hlen : ∀ z ∈ c.places D (i+1), localLength (c.step i) z = (e:ℕ∞)) :
    degree (canonical (c.base i)) = -2 ∧
      degree (canonical (c.base (i+1))) = -2 ∧
      ∀ z : c.E (i+1), z ∉ c.places D (i+1) → (c.step i).EtaleAt z := by
  classical
  have hdi := marked_canonical_degree c h i hi
  have hdj := marked_canonical_degree c h (i+1) hj
  refine ⟨hdi, hdj, ?_⟩
  have := (c.curves i).integral
  have := (c.curves (i+1)).integral
  have := (c.curves i).projective
  have := (c.curves (i+1)).projective
  have ht := (c.curves i).smooth
  have hs := (c.curves (i+1)).smooth
  have : Smooth (c.base i) := ht.smooth
  have : Smooth (c.base (i+1)) := hs.smooth
  have hu : c.step i ≫ c.base i = c.base (i+1) := by
    unfold NormalizedChain.base
    rw [← Category.assoc, c.comm, Category.assoc, hf]
  have : Flat (c.step i) := (c.step i).flat_of_smooth_lqf (c.base (i+1)) (c.base i)
    (fun z => by rw [ht.rdim, hs.rdim])
  let J := ht.jacobian hs hu
  have hreg : (canonical (c.base (i+1)) / (c.step i).lineMap (canonical (c.base i))).Reg J :=
    ht.reg_jacobian hs hu
  have hn : J ≠ 0 := fun hh => jacobian_ne_zero ht hs (c.step i) hu (genericPoint _) (congrFun hh _)
  have hzero : zeros J = 2 * (e-1) := by
    have hh := degree_eq_zeros (c.base (i+1)) (dim_curve hs) hreg hn
    rw [degree_div (c.base (i+1)) (dim_curve hs),
      flat_projection (c.base i) (dim_curve ht) (c.base (i+1)) (dim_curve hs)
        (c.step i) hu, hdeg, hdi, hdj] at hh
    have heq : (↑(zeros J) : ℤ) = 2 * ((e:ℤ)-1) := by linarith
    exact_mod_cast (show (↑(zeros J) : ℤ) = ↑(2*(e-1)) by
      rw [heq, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ e)]; norm_num)
  have hfz := finiteZeros (c.base (i+1)) (dim_curve hs).le hreg hn
  let F : c.E (i+1) → ℕ := fun z => (vanishing J z).toNat
  have hF : Function.HasFiniteSupport F := by
    apply hfz.finite.subset
    intro z hz
    change F z ≠ 0 at hz
    change vanishing J z ≠ 0
    intro heq
    exact hz (by simp [F, heq])
  have hsum : ∑ z ∈ hF.toFinset, F z = 2 * (e-1) := by
    rw [← hzero]
    change _ = ∑ᶠ z, F z
    exact (finsum_eq_sum F hF).symm
  have hpos (z : c.E (i+1)) (hz : z ∈ c.places D (i+1)) : e-1 ≤ F z := by
    have hz' := c.place_isClosed hoff hD (i+1) z hz
    have huz : IsClosed {c.step i z} := by simpa using (c.step i).isClosedMap _ hz'
    have hh := jacobian_order_of_local_length ht hs (c.step i) hu z hz' huz
      (by omega : 0 < e) (hlen z hz)
    have := (c.base (i+1)).isRegularLocalRing z
    have := (c.base (i+1)).isDomain_os z
    have hemb := (c.base (i+1)).rdim_eq z
    rw [hs.rdim, height_zero_of_closed hz', zero_add, Scheme.coheight_of_regular] at hemb
    have := dvr_of_embedding_dim _ (show embeddingDim ((c.E (i+1)).Os z) = 1 by exact_mod_cast hemb.symm)
    change e-1 ≤ (vanishing J z).toNat
    have hv : ((e-1:ℕ):ℕ∞) ≤ vanishing J z := by
      change _ ≤ Module.length _ (_ ⧸ Ideal.span {J z})
      rw [Module.length_quotient, ← IsDiscreteValuationRing.coheight_pow_maximalIdeal
        (((c.E (i+1)).Os z)) (e-1)]
      exact Order.coheight_anti (Ideal.span_singleton_le_iff_mem _ |>.mpr hh)
    exact_mod_cast (ENat.toNat_le_toNat hv (hfz.length z).ne)
  intro z hz
  apply etale_of_det ht hs (c.step i) hu z
  by_contra hnunit
  have hzpos : 0 < F z := ENat.toNat_pos
    (fun hh => hnunit ((vanishing_eq_zero z).mp hh)) (hfz.length z).ne
  obtain ⟨a,b,hab,hab'⟩ := Set.ncard_eq_two.mp hj
  have ha : a ∈ c.places D (i+1) := hab' ▸ by simp
  have hb : b ∈ c.places D (i+1) := hab' ▸ by simp
  have hsub : ({z,a,b} : Finset _) ⊆ hF.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (Set.Finite.mem_toFinset hF).mpr hzpos.ne'
    · exact (Set.Finite.mem_toFinset hF).mpr (by
        exact Nat.ne_of_gt ((by omega : 0 < e-1).trans_le (hpos _ ha)))
    · exact (Set.Finite.mem_toFinset hF).mpr (by
        exact Nat.ne_of_gt ((by omega : 0 < e-1).trans_le (hpos _ hb)))
  have hza : z ≠ a := fun hh => hz (hh ▸ ha)
  have hzb : z ≠ b := fun hh => hz (hh ▸ hb)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := F) hsub (by intros; omega)
  rw [hsum] at hh
  simp [hza,hzb,hab] at hh
  have := hpos a ha
  have := hpos b hb
  omega

set_option backward.isDefEq.respectTransparency false in
theorem marked_jacobian_locus {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} (hf : f ≫ π = π)
    {D : Set X} (hD : IsClosed D) (c : NormalizedChain π f) (h : c.MarkedLow D)
    (hoff : ∀ i, c.x i ∉ D) (i : ℕ)
    (hi : (c.places D i).ncard = 2) (hj : (c.places D (i+1)).ncard = 2)
    {e : ℕ} (he : 1 < e) (hdeg : coverDegree (c.step i) = e)
    (hlen : ∀ z ∈ c.places D (i+1), localLength (c.step i) z = (e:ℕ∞))
    (hu : c.step i ≫ c.base i = c.base (i+1)) :
    ∀ z : c.E (i+1), ¬ IsUnit ((c.curves i).smooth.jacobian
      (c.curves (i+1)).smooth hu z) ↔ z ∈ c.places D (i+1) := by
  intro z
  have hout := (marked_ramification hf hD c h hoff i hi hj he hdeg hlen).2.2
  constructor
  · intro hn
    by_contra hz
    exact hn ((c.curves i).smooth.isUnit_jacobian (c.curves (i+1)).smooth hu (hout z hz))
  · intro hz
    have hz' := c.place_isClosed hoff hD (i+1) z hz
    have huz : IsClosed {c.step i z} := by simpa using (c.step i).isClosedMap _ hz'
    exact jacobian_nonunit_of_local_length (c.curves i).smooth (c.curves (i+1)).smooth
      (c.step i) hu z hz' huz he (hlen z hz)

end DML.Ramification
