module

public import VolumeDerivative

/-! A chart generating the maximal ideal at a closed smooth point.
The cotangent-basis argument uses OpenAI Math's regular local ring
and smooth-coordinate results (Geo/Smooth, Apache 2.0). -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

theorem parameter_basis (R : Type) [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (h : embeddingDim R = n) :
    ∃ z : Fin n → maximalIdeal R,
      LinearIndependent (ResidueField R) (fun i => jet R (z i)) ∧
      maximalIdeal R = Ideal.span (range fun i => (z i).val) := by
  let b := Module.finBasisOfFinrankEq (ResidueField R) (CotangentSpace R) h
  choose z hz using fun i => (maximalIdeal R).toCotangent_surjective (b i)
  have e : (fun i => jet R (z i)) = ⇑b := funext hz
  have hi : LinearIndependent (ResidueField R) (fun i => jet R (z i)) := e.symm ▸ b.linearIndependent
  have htop : (maximalIdeal R).cotangentImage = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨a,rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    exact Ideal.mem_cotangentImage.mpr ⟨a,a.property,rfl⟩
  refine ⟨z,hi,ker_residue.symm.trans (IsRegularLocalRing.ker_eq_span (residue R)
    residue_surjective z (fun i => ker_residue.ge (z i).property) hi ?_)⟩
  rw [ker_residue,Ideal.cotangentRank,htop,finrank_top,finrank_eq_nat_card_basis b]

variable {X : Scheme.{0}} {K : Type} [Field K] [CharZero K] {π : X ⟶ Sp K}
    {n : ℕ} (h : SmoothN π n)

theorem height_zero_of_closed {W : Scheme.{0}} {x : W} (hx : IsClosed {x}) :
    Order.height x = 0 := by
  apply Order.height_eq_zero.mpr
  intro y hy
  have he : y = x := (show x ⤳ y from hy).mem_closed hx rfl
  exact he.symm.le

include h in
theorem closed_chart (x : X) (hx : IsClosed {x}) :
    ∃ z : Fin n → X.Os x, π.Chart x z ∧ maximalIdeal (X.Os x) = Ideal.span (range z) := by
  have := h.smooth
  have := π.isRegularLocalRing x
  have e := π.rdim_eq x
  rw [h.rdim,height_zero_of_closed hx,zero_add,Scheme.coheight_of_regular] at e
  obtain ⟨z,hz,he⟩ := parameter_basis (X.Os x) (Nat.cast_injective (R := ℕ∞) e.symm)
  exact ⟨_,((π.smoothAt x).coord_iff_jet z |>.mpr hz).chart
    (by rw [h.rdim,Nat.card_fin]),he⟩

theorem nat_unit (π : X ⟶ Sp K) (x : X) (d : ℕ) (hd : 0 < d) :
    IsUnit (d : X.Os x) := by
  simpa only [map_natCast] using
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne' : (d : K) ≠ 0)).map (π.spOs x)

end DML.Ramification
