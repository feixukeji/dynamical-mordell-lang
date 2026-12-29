module

public import JacobianMultiplicity
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

/-! The reduced closure of any prime curve on a smooth surface
defines an effective Cartier divisor, even at its singular points. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Vojta.Geometry

theorem principal_kernel {R S : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    [CommRing S] [IsDomain S] (g : R →+* S) (hg : Function.Surjective g)
    (d : ℕ) (hd : d ≤ 1) (hr : ringKrullDim R = ↑(d+1 : ℕ))
    (hs : ringKrullDim S = ↑d) : PrincipalCartier (RingHom.ker g) := by
  let P := RingHom.ker g
  have : P.IsPrime := RingHom.ker_isPrime g
  have hp : P ≠ ⊥ := by
    intro h
    have e := (RingEquiv.ofBijective g ⟨(RingHom.injective_iff_ker_eq_bot g).mpr h,hg⟩).ringKrullDim
    rw [hr,hs] at e
    exact Nat.succ_ne_self d (by exact_mod_cast e)
  have lower : 1 ≤ P.height := (le_add_self : 1 ≤ (⊥ : Ideal R).height + 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hp))
  have upper : P.height ≤ 1 := by
    rcases (le_maximalIdeal (RingHom.ker_ne_top g)).eq_or_lt with eq|lt
    · have : P.IsMaximal := by unfold P; rw [eq]; infer_instance
      let _ := Ideal.Quotient.field P
      have e : ringKrullDim S = 0 :=
        (RingHom.quotientKerEquivOfSurjective hg).ringKrullDim.symm.trans
          (ringKrullDim_eq_zero_of_isField (Field.toIsField (R ⧸ P)))
      have hd0 : d = 0 := by exact_mod_cast hs.symm.trans e
      have hh := P.height_le_ringKrullDim_of_isPrime
      rw [hr,hd0] at hh
      exact WithBot.coe_le_coe.mp hh
    · have ht : (maximalIdeal R).height ≤ 2 := by
        have hh := (maximalIdeal R).height_le_ringKrullDim_of_isPrime
        rw [hr] at hh
        exact WithBot.coe_le_coe.mp (hh.trans (by exact_mod_cast (show d+1 ≤ 2 by omega)))
      by_contra! h
      have h2 : 2 ≤ P.height := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h
      exact (by decide : ¬(2 : ℕ∞)+1 ≤ 2)
        (((add_le_add_left h2 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)).trans ht)
  have := IsRegularLocalRing.uniqueFactorizationMonoid R
  have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (upper.antisymm lower)
  let a := Submodule.IsPrincipal.generator P
  have e : Ideal.span {a} = P := Submodule.IsPrincipal.span_singleton_generator _
  exact ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun he => hp (e.symm.trans (Ideal.span_singleton_eq_bot.mpr he))),e.symm⟩

variable {X C : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {K : Type} [Field K] {π : X ⟶ Sp K} (h : SmoothN π 2)

include h in
theorem curve_cartier [AlgebraicGeometry.IsIntegral C] (i : C ⟶ X)
    [IsClosedImmersion i] (hc : topologicalKrullDim C = 1) : i.ker.IsCartier := by
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨i.ker.fg,fun x => ?_⟩
  by_cases hx : x ∈ range i
  · obtain ⟨y,rfl⟩ := hx
    have := π.isRegularLocalRing (i y)
    have e := π.rdim_eq (i y)
    rw [h.rdim,i.height_of_isClosedImmersion] at e
    have e' : Order.height y + Order.coheight y = 1 :=
      WithBot.coe_eq_coe.mp (((i ≫ π).height_add_coheight y).trans hc)
    have hf : Order.coheight y ≠ ⊤ := ((i ≫ π).coheight_lt_top _).ne
    let d := (Order.coheight y).toNat
    have hd : (d : ℕ∞) = Order.coheight y := ENat.natCast_toNat hf
    have h1 : d ≤ 1 := by exact_mod_cast (hd.le.trans (le_add_self.trans e'.le))
    have h2 : Order.coheight (i y) = ↑(d+1 : ℕ) := by
      apply le_antisymm <;> apply (ENat.add_le_add_iff_left ((i ≫ π).height_lt_top y).ne).mp
      all_goals rw [← e,Nat.cast_add,hd,← add_assoc,e']; decide
    rw [i.stalk_ker]
    apply principal_kernel (i.mapOs y) (SurjectiveOnStalks.stalkMap_surjective i y) d h1
    · rw [← WithBot.coe_natCast,← h2]
      exact ringKrullDim_stalk_eq_coheight _
    · rw [← WithBot.coe_natCast,hd]
      exact ringKrullDim_stalk_eq_coheight _
  · have he := not_ne_iff.mp (mt ((mem_support_iff_stalk_ne_top i.ker).mpr)
      (mt (i.mem_support_ker x).mp hx))
    rw [he]
    exact PrincipalCartier.top

include h in
theorem prime_cartier (x : X) (hx : Order.height x = 1) : (incl x).ker.IsCartier :=
  curve_cartier h (incl x) (locus_dim x hx)

end DML.Ramification
