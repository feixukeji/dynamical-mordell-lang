module

public import WanderingMultiplicity

/-! On a smooth projective surface of numerical rank one every prime
has strictly positive self-intersection. Test its numerical class against
a different curve passing through a closed point of the prime. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) {H : X.Line} (ha : H.IsAmple)
    {x : X} (hx : Order.height x = 1)

include π dim ha hx

theorem intersecting_prime :
    ∃ y : X, Order.height y = 1 ∧ 0 < weight (primeLine x) y := by
  have := IsProjective.isProper π
  have := ha.compactSpace
  obtain ⟨z,hz,hcl⟩ := (isClosed_closure (s := ({x} : Set X))).exists_closed_singleton
    ⟨x,subset_closure rfl⟩
  let U : X.Opens := ⟨{z}ᶜ,hcl.isOpen_compl⟩
  have hm : x ∈ U := by
    intro h
    have e : x = z := h
    exact one_ne_zero (hx.symm.trans (height_zero_of_closed (e.symm ▸ hcl)))
  obtain ⟨n,_,s,hs,hsx,_,hle⟩ := ha.exists_unitOpen_le hm
  have hn : s ≠ 0 := fun e => (hs.mem_unitOpen.mp hsx).ne_zero (congrFun e x)
  have hnu : ¬ IsUnit (s z) := fun h => hle (hs.mem_unitOpen.mpr h) rfl
  have := π.isRegularLocalRing z
  have := normal_of_smooth π z
  obtain ⟨y,hy,_,hn'⟩ := divisor_through hs (gen_unit_of_ne hs hn).ne_zero z hnu
  have h1 := height_dvr π dim y
  refine ⟨y,h1,?_⟩
  have h := rank_two π dim
  have hreg : (primeLine x).Reg (primeEquation x) := (cuts_cartier (prime_cartier h x hx)).reg
  have hnz : (incl y).rawMap (primeEquation x) ≠ 0 := by
    have hh : IsUnit (primeEquation x (incl y (genericPoint (locus y)))) := by
      rw [locus_generic,prime_equation_unit h hx]
      exact fun he => hn' ((prime_eq_of_mem hx h1 he).symm ▸ (hs.mem_unitOpen.mp hsx))
    exact fun e => (((incl y).isUnit_rawMap _ _).mpr hh).ne_zero (congrFun e _)
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl y) π
  obtain ⟨v,hv⟩ := (locus_range y).ge (specializes_iff_mem_closure.mp hy)
  have hnv : ¬ IsUnit ((incl y).rawMap (primeEquation x) v) := by
    rw [(incl y).isUnit_rawMap,hv,prime_equation_unit h hx]
    exact not_not.mpr hz
  have hpos := (finiteZeros (incl y ≫ π) (locus_dim y h1).le (hreg.pull _) hnz).pos v hnv
  rw [weight,degree_eq_zeros (incl y ≫ π) (locus_dim y h1) (hreg.pull _) hnz]
  exact_mod_cast hpos

theorem rank_one_positive (hr : Module.finrank ℝ (NOne X) = 1) :
    0 < weight (primeLine x) x := by
  let test (z : X) (hz : Order.height z = 1) : Test X :=
    ⟨locus z,inferInstance,locus_dim z hz,incl z,inferInstance⟩
  have ht : 0 < (weight H x : ℝ) := by exact_mod_cast weight_pos x π hx ha
  have hn : numClass H ≠ 0 := by
    intro e
    exact ht.ne' (congrFun (congrArg Subtype.val e) (test x hx))
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hr hn (numClass (primeLine x))
  have eq (z : X) (hz : Order.height z = 1) :
      (weight (primeLine x) z : ℝ) = c * weight H z :=
    congrFun (congrArg Subtype.val hc.symm) (test z hz)
  obtain ⟨y,hy,hpos⟩ := intersecting_prime π dim ha hx
  have hh : 0 < c * (weight H y : ℝ) := by rw [← eq y hy]; exact_mod_cast hpos
  have hcp := pos_of_mul_pos_left hh
    (show (0 : ℝ) ≤ weight H y by exact_mod_cast (weight_pos y π hy ha).le)
  have e := (eq x hx).symm ▸ mul_pos hcp ht
  exact_mod_cast e

end DML.Ramification
