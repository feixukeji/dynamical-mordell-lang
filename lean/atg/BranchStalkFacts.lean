module

public import StalkCoefficients
public import DvrBound

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing IsDiscreteValuationRing
open OAI.NumberTheory.Vojta.Geometry

theorem residue_lifts {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] (p : X) (hc : IsClosed {p}) (a : X.Os p) :
    ∃ k : K, a - π.spOs p k ∈ maximalIdeal (X.Os p) := by
  obtain ⟨σ,hσ,he⟩ := exists_stalk_coefficient_retraction π p hc
  have := hσ
  refine ⟨σ a,?_⟩
  rw [← maximalIdeal_comap σ]
  change σ (a - π.spOs p (σ a)) ∈ maximalIdeal K
  simp [map_sub,he]

theorem branch_dvr {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} (h : SmoothN π 1)
    (p : X) (hc : IsClosed {p}) : IsDiscreteValuationRing (X.Os p) := by
  have := h.smooth
  have := π.isRegularLocalRing p
  have := π.isDomain_os p
  apply dvr_of_embedding_dim
  have he := π.rdim_eq p
  rw [h.rdim, height_zero_of_closed hc, zero_add, Scheme.coheight_of_regular] at he
  exact Nat.cast_injective (R := ℕ∞) he.symm

theorem branch_index {S R : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (G : S →+* R)
    {p : S} (hp : Irreducible p) {e : ℕ}
    (he : Module.length R (R ⧸ (maximalIdeal S).map G) = (e : ℕ∞)) :
    addVal R (G p) = (e : ℕ∞) := by
  have hm : (maximalIdeal S).map G = Ideal.span {G p} := by
    rw [hp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hn : G p ≠ 0 := by
    intro hz
    rw [hm, hz, Ideal.span_singleton_eq_bot.mpr rfl, Module.length_quotient] at he
    have hh := (Order.coheight_anti (show (⊥ : Ideal R) ≤ maximalIdeal R ^ (e+1) from bot_le))
    rw [coheight_pow_maximalIdeal, he] at hh
    have hh' : e + 1 ≤ e := by exact_mod_cast hh
    omega
  let n := (addVal R (G p)).toNat
  have hv : addVal R (G p) = (n : ℕ∞) :=
    (ENat.natCast_toNat (mt addVal_eq_top_iff.mp hn)).symm
  rw [hm, span_of_val _ hv, length_quotient_pow_maximalIdeal] at he
  have : n = e := ENat.natCast_inj.mp he
  simpa [this] using hv

end DML.Ramification
