module

public import FibreLength
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular

/-! A uniform order bound for the reduced equation of any prime curve,
including all singular points. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

theorem smooth_equation {R S : Type} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] (φ : R →+* S)
    (hf : Surjective φ) {a : R} (ha : a ≠ 0) (he : RingHom.ker φ = Ideal.span {a}) :
    a ∉ maximalIdeal R ^ 2 := by
  intro h
  have hk : RingHom.ker φ ≤ maximalIdeal R ^ 2 := by
    rw [he,Ideal.span_singleton_le_iff_mem]; exact h
  have hz : (RingHom.ker φ).cotangentImage = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Ideal.mem_cotangentImage.mp hv
    exact ((maximalIdeal R).toCotangent_eq_zero x).mpr (hk hx)
  have hd := embeddingDim_eq φ hf
  rw [Ideal.cotangentRank,hz,finrank_bot,zero_add] at hd
  apply ha
  apply IsRegularLocalRing.injective_of_embeddingDim_le φ hf hd.le
  rw [map_zero]
  exact (show a ∈ RingHom.ker φ from he.ge (Ideal.subset_span rfl))

theorem finite_order {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {a : R} (ha : a ≠ 0) : ∃ n : ℕ, a ∉ maximalIdeal R ^ n := by
  by_contra! h
  have he : a ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at he
  exact ha he

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π]
    (h : SmoothN π 2) {x : X} (hx : Order.height x = 1)
include h hx

omit [CharZero K] [IsProjective π] in
theorem prime_smooth_order (z : locus x) (hz : (incl x ≫ π).SmoothAt z) :
    primeEquation x (incl x z) ∉ maximalIdeal (X.Os (incl x z)) ^ 2 := by
  have := h.smooth
  have := π.isRegularLocalRing (incl x z)
  have := hz.isRegularLocalRing
  apply smooth_equation ((incl x).mapOs z)
    (SurjectiveOnStalks.stalkMap_surjective (incl x) z) (prime_equation_ne h hx _)
  rw [← (incl x).stalk_ker]
  exact (cuts_cartier (prime_cartier h x hx)).stalk _

theorem prime_order_bound :
    ∃ N : ℕ, ∀ z : X, primeEquation x z ∉ maximalIdeal (X.Os z) ^ N := by
  have := h.smooth
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  let q := incl x ≫ π
  have := LocallyOfFiniteType.jacobsonSpace q
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  let T := (q.smoothLocus : Set (locus x))ᶜ
  obtain ⟨a,ha⟩ := q.dense_smoothLocus_of_perfectField.nonempty
  have hf : T.Finite := (finite_closed_curve (locus_dim x hx) q.smoothLocus.isOpen.isClosed_compl
    (fun he => (he.ge (mem_univ a)) ha)).1
  choose n hn using fun z : X => finite_order (prime_equation_ne h hx z)
  obtain ⟨N,hN⟩ := ((hf.image (incl x)).image n).bddAbove
  refine ⟨max N 2,?_⟩
  intro z hz
  by_cases hc : z ∈ closure {x}
  · obtain ⟨y,rfl⟩ := (locus_range x).ge hc
    by_cases hy : y ∈ q.smoothLocus
    · exact prime_smooth_order h hx y ⟨q.fpAt _,Scheme.Hom.mem_smoothLocus.mp hy⟩
        (Ideal.pow_le_pow_right (le_max_right ..) hz)
    exact hn _ (Ideal.pow_le_pow_right
      ((hN (mem_image_of_mem n (mem_image_of_mem (incl x) (show y ∈ T from hy)))).trans
        (le_max_left ..)) hz)
  exact mem_nonunits_iff.mp
    ((Ideal.pow_le_self (by omega : max N 2 ≠ 0)) hz) ((prime_equation_unit h hx z).mpr hc)

end DML.Ramification
