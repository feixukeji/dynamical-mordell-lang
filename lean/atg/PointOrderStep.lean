module

public import BranchOrderComparison
public import LinePlaces
public import PlaceGrowth

/-! On the stable tail, if the ambient point ideal to power d
is generated up to inclusion by the pulled point ideal and the
boundary section, the branch multiplicities cannot lose a positive
fraction of the degree. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
open IsLocalRing OAI.NumberTheory.Transcendence.MixedTate
open scoped ENat

theorem point_ratio_step {d e a b s t m n C : ℕ}
    (hd : 0 < d) (ha : a ≤ C*m) (hs : d*a ≤ C*s)
    (he : e*a = d*b) (ht : e*s = d*t)
    (ho : min (m*e) t ≤ d*n) :
    b ≤ C*n ∧ d*b ≤ C*t := by
  have hbt : d*b ≤ C*t := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*(d*b) = e*(d*a) := by rw [← he]; ring
      _ ≤ e*(C*s) := Nat.mul_le_mul_left _ hs
      _ = d*(C*t) := by rw [mul_left_comm,ht]; ring
  refine ⟨Nat.le_of_mul_le_mul_left ?_ hd,hbt⟩
  rw [mul_left_comm d C]
  refine le_trans ?_ (Nat.mul_le_mul_left C ho)
  rcases le_total (m*e) t with h|h
  · rw [min_eq_left h,← he,← mul_assoc,mul_comm e]
    exact Nat.mul_le_mul_right _ ha
  rwa [min_eq_right h]

namespace NormalizedChain

variable {f : X ⟶ X} (c : NormalizedChain π f) {H : X.Line} {s : X.Raw}
    {D : Set X} (hs : H.Reg s) (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ D)
    (hoff : ∀ i, c.x i ∉ D)

include hs he hoff

omit [IsAlgClosed K] [CharZero K] in
theorem local_finite_at_place (i : ℕ) (z : c.E i) (hz : z ∈ c.places D i) :
    localLength (c.ν i) z ≠ ⊤ := by
  have := IsProjective.isProper (c.base i)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.base i)
  have hfin := finiteZeros (c.base i) (dim_curve (c.curves i).smooth).le
    (hs.pull (c.ν i)) (c.section_nonzero he hoff i)
  have hle : Ideal.span {((c.ν i).rawMap s) z} ≤ DML.Extension.fibreIdeal (c.ν i) z :=
    (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr ((he _).mpr hz)))
  apply ne_top_of_le_ne_top (hfin.length z).ne
  change Module.length _ (_ ⧸ DML.Extension.fibreIdeal _ _) ≤
    Module.length _ (_ ⧸ Ideal.span {_})
  erw [Module.length_quotient,Module.length_quotient]
  exact Order.coheight_anti hle

omit [CharZero K] [IsAlgClosed K] in
omit hs he in
theorem place_isClosed (hD : IsClosed D) (i : ℕ) (z : c.E i) (hz : z ∈ c.places D i) :
    IsClosed {z} := by
  have := IsProjective.isProper (c.base i)
  have : IsNoetherian (c.E i) := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.base i)
  have : JacobsonSpace (c.E i) := LocallyOfFiniteType.jacobsonSpace (c.base i)
  have hne : c.places D i ≠ univ := fun e => hoff i ((c.curves i).generic ▸
      (show c.ν i (genericPoint _) ∈ D from e.ge (mem_univ _)))
  exact (finite_closed_curve (dim_curve (c.curves i).smooth)
    (hD.preimage (c.ν i).continuous) hne).2 hz

omit [CharZero K] [IsAlgClosed K] in
theorem point_order_step (hD : IsClosed D)
    {d : ℕ} (hideal : ∀ x ∈ D, IsClosed {x} →
      maximalIdeal (X.Os x)^d ≤ DML.Extension.fibreIdeal f x ⊔ Ideal.span {s x})
    (i : ℕ) (z : c.E (i+1)) (hz : z ∈ c.places D (i+1)) :
    min ((localLength (c.ν i) (c.step i z)).toNat * (localLength (c.step i) z).toNat)
      (vanishing ((c.ν (i+1)).rawMap s) z).toNat ≤
      d * (localLength (c.ν (i+1)) z).toNat := by
  have hi := (c.curves i).smooth
  have hj := (c.curves (i+1)).smooth
  have := hi.smooth
  have := hj.smooth
  have := (c.base (i+1)).isRegularLocalRing z
  have := (c.base (i+1)).isDomain_os z
  have hc := c.place_isClosed hoff hD (i+1) z hz
  have hdim := (c.base (i+1)).rdim_eq z
  rw [hj.rdim,height_zero_of_closed hc,zero_add,Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((c.E (i+1)).Os z) (by exact_mod_cast hdim.symm)
  have : Flat (c.step i) := (c.step i).flat_of_smooth_lqf (c.base (i+1)) (c.base i)
    (fun y => by rw [hi.rdim,hj.rdim])
  have hn := (reg_ne_zero_iff (hs.pull (c.ν (i+1))) z).mp (c.section_nonzero he hoff _)
  have hcl : IsClosed {c.ν (i+1) z} := by simpa using (c.ν (i+1)).isClosedMap _ hc
  have h := branch_order_min (c.ν (i+1)) f z hn ((he _).mpr hz) (hideal _ hz hcl)
  rw [← c.comm,fibre_length_comp] at h
  have hf := c.local_finite_at_place hs he hoff (i+1) z hz
  have hh := ENat.toNat_le_toNat h (by rw [← ENat.natCast_toNat hf,← Nat.cast_mul]; exact ENat.natCast_ne_top _)
  rw [ENat.toNat_mul,ENat.toNat_natCast] at hh
  rcases le_total (localLength (c.ν i) (c.step i z) * localLength (c.step i) z)
    (vanishing ((c.ν (i+1)).rawMap s) z) with hl|hl
  · rw [min_eq_left hl,ENat.toNat_mul] at hh
    exact (min_le_left ..).trans hh
  · rw [min_eq_right hl] at hh
    exact (min_le_right ..).trans hh

end NormalizedChain
end DML.Ramification
