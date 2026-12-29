import VerticalCut
import PicardDecomposition

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
theorem closed_point_cartier {K : Type} [Field K] [IsAlgClosed K]
    {B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B] (ρ : B ⟶ Sp K)
    [IsProjective ρ] (hρ : SmoothN ρ 1) (i : Sp K ⟶ B) [IsClosedImmersion i] :
    i.ker.IsCartier := by
  classical
  have := hρ.smooth
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  refine ⟨i.ker.fg, fun x => ?_⟩
  by_cases hx : x ∈ range (⇑i)
  · obtain ⟨z,rfl⟩ := hx
    have hz : IsClosed {i z} := by
      simpa using i.isClosedMap _ (isClosed_singleton : IsClosed {z})
    have := ρ.isRegularLocalRing (i z)
    have := ρ.isDomain_os (i z)
    have he := ρ.rdim_eq (i z)
    rw [hρ.rdim, height_zero_of_closed hz, zero_add, Scheme.coheight_of_regular] at he
    have := dvr_of_embedding_dim (B.Os (i z)) (by exact_mod_cast he.symm)
    obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (B.Os (i z))
    rw [length_at_point i z, ht.maximalIdeal_eq]
    exact ⟨t, mem_nonZeroDivisors_iff_ne_zero.mpr ht.ne_zero, rfl⟩
  · have he : i.ker.stalk x = ⊤ := not_ne_iff.mp
      (mt (mem_support_iff_stalk_ne_top _).mpr (mt (i.mem_support_ker x).mp hx))
    rw [he]
    exact PrincipalCartier.top

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem vertical_prime_line {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [IsDominant p] (i : Sp K ⟶ B) [IsClosedImmersion i]
    [AlgebraicGeometry.IsIntegral (pullback p i : Scheme)]
    (hd : topologicalKrullDim (pullback p i : Scheme) = 1)
    {z : X} (hz : Order.height z = 1) (hzi : p z ∈ range (⇑i)) :
    (p.lineMap (cartierLine i.ker)).Isomorphic (primeLine z) := by
  classical
  have hc := closed_point_cartier ρ hρ i
  have hcut := cuts_cartier hc
  have ht0 : cartierSection i.ker ≠ 0 := by
    intro he
    have hg : genericPoint B ∉ range (⇑i) := by
      rintro ⟨w,hw⟩
      have hwc : IsClosed {i w} := by simpa using i.isClosedMap _ (isClosed_singleton : IsClosed {w})
      have hgt : Order.height (genericPoint B) = 1 := WithBot.coe_eq_coe.mp
        ((Scheme.dim_eq_height (x := genericPoint B) (fun w => genericPoint_specializes w)).symm.trans
          (dim_curve hρ))
      rw [hw] at hwc
      rw [height_zero_of_closed hwc] at hgt
      exact zero_ne_one hgt
    have hu := hcut.isUnit_iff.mpr (show genericPoint B ∉ i.ker.support from by
      rw [i.mem_support_ker]; exact hg)
    rw [he] at hu
    exact not_isUnit_zero hu
  have hci : Cut i (cartierLine i.ker) (cartierSection i.ker) :=
    ⟨hcut, fun b => IsRegular.of_ne_zero ((reg_ne_zero_iff hcut.reg b).mp ht0)⟩
  let j := pullback.fst p i
  let q := pullback.snd p i
  have sq : IsPullback j q p i := .of_hasPullback ..
  have hzr : z ∈ range (⇑j) := by
    change z ∈ range (⇑(pullback.fst p i))
    rw [Scheme.Pullback.range_fst]
    exact hzi
  have hh := vertical_cut_of_pullback π p i j q sq hci hd hz hzr
  have ht := cuts_cartier (prime_cartier (rank_two π dim) z hz)
  exact (hh.toCuts.isomorphic ht (prime_cartier (rank_two π dim) z hz))

end DML.Ramification
