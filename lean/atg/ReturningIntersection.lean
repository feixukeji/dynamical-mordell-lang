module

public import SurfaceColength

/-! The intersection of a nonperiodic prime curve and a positive inverse
iterate has zero-dimensional support. The two equations measure multiplicity
at periodic points through a single intersection length. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped ENat

variable {K : Type} [Field K] {X : Scheme.{0}}

def crossing (f : X ⟶ X) (x : X) (a : ℕ) : X.IdealSheafData :=
  (incl x).ker ⊔ (incl x).ker.comap (morphismIterate f a)

theorem crossing_mem (f : X ⟶ X) (x : X) (a : ℕ) {z : X}
    (hz : z ∈ (crossing f x a).support) :
    z ∈ closure {x} ∧ (⇑f)^[a] z ∈ closure {x} := by
  rw [mem_support_iff_stalk_ne_top,crossing,stalk_sup] at hz
  rw [← locus_range,← (incl x).mem_support_ker,← (incl x).mem_support_ker,← iterate_apply]
  constructor
  · exact (mem_support_iff_stalk_ne_top _).mpr (fun he => hz (by rw [he,top_sup_eq]))
  · have he := (mem_support_iff_stalk_ne_top ((incl x).ker.comap (morphismIterate f a))).mpr
      (fun h => hz (by rw [h,sup_top_eq]))
    rw [support_comap] at he
    exact he

theorem prime_eq_of_mem {x y : X} (hx : Order.height x = 1)
    (hy : Order.height y = 1) (h : y ∈ closure {x}) : y = x := by
  have hl : y ≤ x := specializes_iff_mem_closure.mpr h
  by_contra bad
  have hh : y < x := lt_iff_le_not_ge.mpr ⟨hl,fun he =>
    bad ((show y ⤳ x from he).antisymm hl).eq⟩
  have he := Order.height_strictMono hh (by rw [hy]; simp)
  rw [hx,hy] at he
  exact lt_irrefl _ he

theorem crossing_finite (π : X ⟶ Sp K) [LocallyOfFiniteType π] [IsLocallyNoetherian X]
    (f : X ⟶ X) [IsFinite f] {x : X} (hx : Order.height x = 1) {a : ℕ}
    (ha : (⇑f)^[a] x ≠ x) (z : X) :
    (crossing f x a).colength z < ⊤ := by
  apply colength_lt_top_of_forall
  intro hz
  apply colength_lt_top
  refine ⟨hz,?_⟩
  intro y hy hle
  by_contra hn
  have hlt := lt_iff_le_not_ge.mpr ⟨hle,hn⟩
  obtain ⟨h₁,h₂⟩ := crossing_mem f x a hy
  have h0 : y ≤ x := specializes_iff_mem_closure.mpr h₁
  have hpos := (show (0 : ℕ∞) ≤ Order.height z from bot_le).trans_lt
    (Order.height_strictMono hlt (π.height_lt_top _))
  have h1 : Order.height y = 1 :=
    (Order.height_mono h0 |>.trans_eq hx).antisymm (Order.one_le_iff_pos.mpr hpos)
  obtain rfl := prime_eq_of_mem hx h1 h₁
  exact ha (prime_eq_of_mem h1 ((height_iterate π f y a).trans h1) h₂)

theorem colength_pull (f : X ⟶ X) [Flat f] (I : X.IdealSheafData) (z : X) :
    (I.comap f).colength z = I.colength (f z) * localLength f z := by
  rw [colength,stalk_comap]
  exact (show (f.mapOs z).Flat from Flat.stalkMap f z).length_map _

theorem iterate_left (f : X ⟶ X) (a k : ℕ) :
    morphismIterate f a ≫ morphismIterate f k =
      morphismIterate f k ≫ morphismIterate f a := by
  rw [iterate_add_hom,iterate_add_hom,Nat.add_comm]

theorem replaces_equation (f : X ⟶ X) (x : X) (k : ℕ)
    {π : X ⟶ Sp K} [AlgebraicGeometry.IsIntegral X] (h : SmoothN π 2)
    (hx : Order.height x = 1) (z : X) :
    ((incl x).ker.comap (morphismIterate f k)).stalk z =
      Ideal.span {(morphismIterate f k).rawMap (primeEquation x) z} := by
  rw [stalk_comap,(cuts_cartier (prime_cartier h x hx)).stalk,Ideal.map_span,
    image_singleton,Scheme.Hom.rawMap_apply]

theorem order_persists (f : X ⟶ X) {x : X} (h : f x = x) {s : X.Raw} {n : ℕ}
    (hs : s x ∈ maximalIdeal (X.Os x)^n) : f.rawMap s x ∈ maximalIdeal (X.Os x)^n := by
  rw [Scheme.Hom.rawMap_apply]
  have he : s (f x) ∈ maximalIdeal (X.Os (f x))^n := by rwa [h]
  have hm := Ideal.mem_map_of_mem (f.mapOs x) he
  rw [Ideal.map_pow] at hm
  exact Ideal.pow_right_mono (map_maximalIdeal_le _) _ hm

theorem crossing_lower {π : X ⟶ Sp K} [AlgebraicGeometry.IsIntegral X] (h : SmoothN π 2)
    (f : X ⟶ X) {x : X} (hx : Order.height x = 1) {z : X} (hz : IsClosed {z})
    {a : ℕ} (ha : (⇑f)^[a] z = z) (k n : ℕ)
    (hv : (morphismIterate f k).rawMap (primeEquation x) z ∈ maximalIdeal (X.Os z)^(n+n)) :
    (n : ℕ∞) * n ≤ ((crossing f x a).comap (morphismIterate f k)).colength z := by
  have he := order_persists (morphismIterate f a) ((iterate_apply f a z).trans ha) hv
  change ((morphismIterate f a).rawMap.comp (morphismIterate f k).rawMap)
    (primeEquation x) z ∈ _ at he
  rw [← Scheme.Hom.comp_rawMap,iterate_add_hom,Nat.add_comm a k] at he
  apply surface_length h z hz
  rw [crossing,stalk_comap,stalk_sup,Ideal.map_sup,← stalk_comap,← stalk_comap,
    ← comap_comp,iterate_add_hom,replaces_equation f x k h hx,replaces_equation f x (k+a) h hx]
  exact sup_le (by rw [Ideal.span_singleton_le_iff_mem]; exact hv)
    (by rw [Ideal.span_singleton_le_iff_mem]; exact he)

end DML.Ramification
