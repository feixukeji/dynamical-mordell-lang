module

public import ParameterOrder

/-! Compare the depth of a fixed wandering prime to the attraction order.
Two successive pullbacks cut an isolated intersection. A fixed power of
the maximal ideal lies in their sum, independently of the iterate. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped ENat

theorem ideal_power_order {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hd : embeddingDim R = 2) {J : Ideal R} {n N : ℕ}
    (h : J^N ≤ maximalIdeal R ^ (n*N+1)) : J ≤ maximalIdeal R ^ (n+1) := by
  intro a ha
  exact of_not_not fun hn => surface_power_order hd hn N (h (Ideal.pow_mem_pow ha _))

variable {X : Scheme.{0}} {K : Type} [Field K] [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} (h : SmoothN π 2)
    (f : X ⟶ X) {x z : X} (hx : Order.height x = 1) (hf : f z = z)

include h hx hf in
theorem pulled_crossing {m k : ℕ} (hm : m < depth f x z k) :
    ((crossing f x 1).comap (morphismIterate f k)).stalk z ≤ maximalIdeal (X.Os z)^m := by
  have hv := below_depth f hm
  have h1 : (⇑f)^[1] z = z := hf
  have he := order_persists (morphismIterate f 1) ((iterate_apply f 1 z).trans h1) hv
  change ((morphismIterate f 1).rawMap.comp (morphismIterate f k).rawMap)
    (primeEquation x) z ∈ _ at he
  rw [← Scheme.Hom.comp_rawMap,iterate_add_hom,Nat.add_comm 1 k] at he
  rw [crossing,stalk_comap,stalk_sup,Ideal.map_sup,← stalk_comap,← stalk_comap,
    ← comap_comp,iterate_add_hom,replaces_equation f x k h hx,replaces_equation f x (k+1) h hx]
  exact sup_le (by rw [Ideal.span_singleton_le_iff_mem]; exact hv)
    (by rw [Ideal.span_singleton_le_iff_mem]; exact he)

include h hx hf in
theorem crossing_order (hz : IsClosed {z}) {N : ℕ}
    (hN : maximalIdeal (X.Os z)^N ≤ (crossing f x 1).stalk z)
    (k n : ℕ) (hm : n*N+1 < depth f x z k) :
    (maximalIdeal (X.Os (morphismIterate f k z))).map ((morphismIterate f k).mapOs z)
      ≤ maximalIdeal (X.Os z)^(n+1) := by
  have := h.smooth
  have := π.isRegularLocalRing z
  have := π.isDomain_os z
  have e := π.rdim_eq z
  rw [h.rdim,height_zero_of_closed hz,zero_add,Scheme.coheight_of_regular] at e
  have he : morphismIterate f k z = z := (iterate_apply f k z).trans (iterate_fixed hf k)
  have h' : maximalIdeal (X.Os (morphismIterate f k z))^N ≤
      (crossing f x 1).stalk (morphismIterate f k z) := by rwa [he]
  apply ideal_power_order (Nat.cast_injective (R := ℕ∞) e.symm) (N := N)
  have hh := pulled_crossing h f hx hf hm
  rw [stalk_comap] at hh
  rw [← Ideal.map_pow]
  exact (Ideal.map_mono h').trans hh

omit [AlgebraicGeometry.IsIntegral X] in
include h hx in
theorem crossing_exponent [IsFinite f] (hne : f x ≠ x) (z : X) :
    ∃ N : ℕ, maximalIdeal (X.Os z)^N ≤ (crossing f x 1).stalk z := by
  have := h.smooth
  have := π.isRegularLocalRing z
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hfin := crossing_finite π f hx (a := 1) hne z
  exact ⟨_,power_of_length _ _ (ENat.natCast_toNat hfin.ne).ge⟩

end DML.Ramification
