module

public import CurveTrace

/-! At a point on a periodic curve, restrict to its normalization. The
curve need not be smooth, and the returning map need not be unramified. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped ENat

variable {K : Type} [Field K] {X C : Scheme.{0}}
    {q : C ⟶ Sp K} [IsProjective q] (w : SmoothN q 1)

omit [IsProjective q] in
include w in
theorem length_ge_order {z : C} (hz : IsClosed {z}) (I : C.IdealSheafData)
    (n : ℕ) (h : I.stalk z ≤ maximalIdeal (C.Os z)^n) : n ≤ I.colength z := by
  have := w.smooth
  have := q.isRegularLocalRing z
  have := q.isDomain_os z
  have e := q.rdim_eq z
  rw [w.rdim,height_zero_of_closed hz,zero_add,Scheme.coheight_of_regular] at e
  have := dvr_of_embedding_dim (C.Os z) (Nat.cast_injective (R := ℕ∞) e.symm)
  rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (C.Os z),
    colength,Module.length_quotient,Module.length_quotient]
  exact Order.coheight_anti h

theorem repeated_map (g : C ⟶ C) (j : C ⟶ X) (f : X ⟶ X) {a : ℕ}
    (he : g ≫ j = j ≫ morphismIterate f a) (k : ℕ) :
    morphismIterate g k ≫ j = j ≫ morphismIterate f (a*k) := by
  rw [← iterate_mul_hom]
  exact iterate_compatible j he k

variable [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} (h : SmoothN π 2)
    (f : X ⟶ X) [IsFinite f] {x y : X} (hx : Order.height x = 1)
    (hi : NonReturning f x) (hy : Order.height y = 1)
    (c : CurveModel π y) (g : c.C ⟶ c.C) [IsDominant g]
    {a : ℕ} (ha : 0 < a) (he : g ≫ c.map = c.map ≫ morphismIterate f a)

def traceIdeal (x : X) (m : ℕ) : c.C.IdealSheafData :=
  ((incl x).ker.comap (morphismIterate f m)).comap c.map

include hx hi hy ha h in
omit [AlgebraicGeometry.IsIntegral X] in
theorem trace_proper (hp : (⇑f)^[a] y = y) (m : ℕ) :
    genericPoint c.C ∉ (traceIdeal f c x m).support := by
  have := h.smooth
  rw [traceIdeal,support_comap,support_comap]
  intro hh
  change morphismIterate f m (c.map (genericPoint c.C)) ∈ (incl x).ker.support at hh
  rw [c.generic,iterate_apply,(incl x).mem_support_ker,locus_range] at hh
  have eq := prime_eq_of_mem hx ((height_iterate π f y m).trans hy) hh
  apply hi a ha
  rw [← eq,← iterate_add_apply,Nat.add_comm,iterate_add_apply,hp]

include h hx he in
omit [IsFinite f] [IsDominant g] in
theorem depth_trace_le {z : c.C} (hz : IsClosed {z}) (m k : ℕ)
    (ht : ((traceIdeal f c x m).comap (morphismIterate g k)).colength z ≠ ⊤) :
    depth f x (c.map z) (m+a*k) ≤ traceLength g (traceIdeal f c x m) z k + 1 := by
  let n := traceLength g (traceIdeal f c x m) z k + 1
  by_contra! hn
  have hmem := below_depth f hn
  have hbig : (n : ℕ∞) ≤ ((traceIdeal f c x m).comap (morphismIterate g k)).colength z := by
    apply length_ge_order c.smooth hz
    rw [traceIdeal,← comap_comp,repeated_map g c.map f he,comap_comp,← comap_comp (incl x).ker,
      iterate_add_hom,Nat.add_comm (a*k) m,stalk_comap,replaces_equation f x _ h hx,
      Ideal.map_span,image_singleton,Ideal.span_singleton_le_iff_mem]
    have hh := Ideal.mem_map_of_mem (c.map.mapOs z) hmem
    rw [Ideal.map_pow] at hh
    exact Ideal.pow_right_mono (map_maximalIdeal_le _) _ hh
  have hl := ENat.toNat_le_toNat hbig ht
  rw [ENat.toNat_natCast] at hl
  exact Nat.not_succ_le_self _ hl

end DML.Ramification
