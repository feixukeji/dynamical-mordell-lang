import GenericFibreFrames
import VerticalPicard
import SmoothFibreData

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

private theorem closed_of_minimal {B : Scheme.{0}} {b : B}
    (h : Order.height b = 0) : IsClosed {b} := by
  apply isClosed_of_closure_subset
  intro y hy
  have hyb : y ≤ b := specializes_iff_mem_closure.mpr hy
  have hby := (Order.height_eq_zero.mp h) hyb
  exact mem_singleton_iff.mpr ((show b ⤳ y from hyb).antisymm (show y ⤳ b from hby)).eq.symm

private theorem closed_of_nongeneric {K : Type} [Field K] {B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] (ρ : B ⟶ Sp K) (hρ : SmoothN ρ 1)
    {b : B} (hb : b ≠ genericPoint B) : IsClosed {b} := by
  have hg : Order.height (genericPoint B) = 1 := WithBot.coe_eq_coe.mp
    ((Scheme.dim_eq_height (x := genericPoint B) (fun w => genericPoint_specializes w)).symm.trans
      (dim_curve hρ))
  have hlt : b < genericPoint B := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes b, fun h => hb
      ((show b ⤳ genericPoint B from h).antisymm (genericPoint_specializes b)).eq⟩
  have hh := Order.height_strictMono hlt
    ((Order.height_mono (show b ≤ genericPoint B from genericPoint_specializes b)).trans_lt
      (by rw [hg]; exact ENat.one_lt_top))
  rw [hg] at hh
  exact closed_of_minimal (Order.lt_one_iff.mp hh)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem vertical_prime_pull {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [IsDominant p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π) {z : X} (hz : Order.height z = 1) (hvert : p z ≠ genericPoint B) :
    ∃ N : B.Line, (p.lineMap N).Isomorphic (primeLine z) := by
  classical
  have hbc := closed_of_nongeneric ρ hρ hvert
  have := IsProjective.isProper ρ
  let i := pointOfClosedPoint ρ (p z) hbc
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have hiz : i (IsLocalRing.closedPoint K) = p z := pointOfClosedPoint_apply ..
  let j := pullback.fst p i
  let q := pullback.snd p i
  have sq : IsPullback j q p i := .of_hasPullback ..
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) :=
    GeometricallyIntegral.geometrically_isIntegral i j q sq
  have hd : topologicalKrullDim (pullback p i : Scheme) = 1 := by
    have hp' : Smooth p := inferInstance
    have := hρ.smooth
    have hs : SmoothN q 1 := by
      refine ⟨MorphismProperty.of_isPullback sq (inferInstance : Smooth p), fun y => ?_⟩
      have hh := Scheme.Hom.rdim_comp p ρ (j y)
      have hpd := (rank_two π dim).rdim (j y)
      rw [hp, hpd, hρ.rdim] at hh
      rw [Scheme.Hom.rdim_baseChange sq]
      omega
    exact dim_curve hs
  have hzi : p z ∈ range (⇑i) := ⟨_,hiz⟩
  exact ⟨cartierLine i.ker, vertical_prime_line π dim ρ hρ p i hd hz hzi⟩

section
variable {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
omit [IsProjective π] in
include π dim in
private theorem decompose_frame (T : Finset X) (hT : ∀ x ∈ T, Order.height x = 1)
    (L : X.Line) (a : X.Fn) (ha : a ≠ 0)
    (h : ∀ y : X, Order.height y = 1 → y ∉ T → LocalUnit y (L.coeff y * a)) :
    ∃ F : Finset X, F ⊆ T ∧ ∃ n : X → ℤ, ∃ b : X.Fn, b ≠ 0 ∧
      ∀ y : X, Order.height y = 1 →
        LocalUnit y ((L / ∏ x ∈ F, (primeLine x) ^ (n x)).coeff y * b) := by
  classical
  induction T using Finset.induction_on generalizing L a with
  | empty =>
    refine ⟨∅, by simp, fun _ => 0, a, ha, ?_⟩
    simpa using h
  | @insert x T hx ih =>
    have hx1 : Order.height x = 1 := hT x (Finset.mem_insert_self ..)
    have := dvr_prime (rank_two π dim) x hx1
    obtain ⟨n,hn⟩ := local_strip (prime_parameter π dim hx1)
      (mul_ne_zero (L.coeff_ne_zero x) ha)
    have hne : X.atGen (primeEquation x) ≠ 0 :=
      prime_equation_ne (rank_two π dim) hx1 (genericPoint X)
    let L' := L / (primeLine x)^n
    let a' := a / (X.atGen (primeEquation x))^n
    have h'a : a' ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hne)
    have h' (y : X) (hy : Order.height y = 1) (hyT : y ∉ T) :
        LocalUnit y (L'.coeff y * a') := by
      have hr : (primeLine x).Reg (primeEquation x) :=
        (cuts_cartier (prime_cartier (rank_two π dim) x hx1)).reg
      dsimp [L', a']
      rw [coeff_div, coeff_zpow, div_mul_div_comm, ← mul_zpow, ← (hr y).toFn]
      by_cases he : y = x
      · subst y
        exact hn
      have hy' : y ∉ insert x T := by simpa [Finset.mem_insert, he] using hyT
      have hu : IsUnit (primeEquation x y) :=
        (prime_equation_unit (rank_two π dim) hx1 y).mpr
          (fun hmem => he (prime_eq_of_mem hx1 hy hmem))
      rw [div_eq_mul_inv]
      exact (h y hy hy').mul ((LocalUnit.of_unit hu).zpow n).inv
    obtain ⟨F,hF,m,b,hb,hgood⟩ := ih (fun y hy => hT y (Finset.mem_insert_of_mem hy))
      L' a' h'a h'
    have hxF : x ∉ F := fun hx' => hx (hF hx')
    let m' := Function.update m x n
    have heprod : (∏ y ∈ insert x F, (primeLine y) ^ (m' y)) =
        (∏ y ∈ F, (primeLine y) ^ (m y)) * (primeLine x)^n := by
      rw [Finset.prod_insert hxF]
      simp only [m', Function.update_self]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro y hy
      rw [Function.update_of_ne (show y ≠ x from fun e => hxF (e ▸ hy))]
    refine ⟨insert x F, Finset.insert_subset_insert x hF, m', b, hb, ?_⟩
    intro y hy
    rw [heprod]
    have he : L / ((∏ z ∈ F, (primeLine z) ^ (m z)) * (primeLine x)^n) =
        L' / (∏ z ∈ F, (primeLine z) ^ (m z)) := by
      dsimp [L']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [he]
    exact hgood y hy

end

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_picard_generic_trivial {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [IsDominant p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π)
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)]
    (L : X.Line)
    (hL : ((pullback.fst p (B.fromSpecStalk (genericPoint B))).lineMap L).Isomorphic 1) :
    ∃ N : B.Line, (p.lineMap N).Isomorphic L := by
  classical
  obtain ⟨a,ha,hf⟩ := generic_trivial_frame p L hL
  have hfin := finite_frame π dim L ha
  let T := hfin.toFinset
  have hT (z : X) (hz : z ∈ T) : Order.height z = 1 ∧ p z ≠ genericPoint B := by
    have hh := (Set.Finite.mem_toFinset hfin).mp hz
    exact ⟨hh.1, fun he => hh.2 (generic_horizontal_unit π dim p L a hh.1 he hf)⟩
  have hgood (z : X) (hz : Order.height z = 1) (hzT : z ∉ T) :
      LocalUnit z (L.coeff z * a) := by
    by_contra hn
    exact hzT ((Set.Finite.mem_toFinset hfin).mpr ⟨hz,hn⟩)
  have hTh (z : X) (hz : z ∈ T) : Order.height z = 1 := (hT z hz).1
  obtain ⟨F,hFT,n,b,hb,hb'⟩ := decompose_frame π dim T hTh L a ha hgood
  have he : (∏ z ∈ F, (primeLine z)^(n z)).Isomorphic L :=
    frame_iso π dim hb (fun z hz => hb' z hz)
  have hN (z : X) (hz : z ∈ F) : ∃ N : B.Line, (p.lineMap N).Isomorphic (primeLine z) :=
    vertical_prime_pull π dim ρ hρ p hp (hT z (hFT hz)).1 (hT z (hFT hz)).2
  have ex (z : X) : ∃ N : B.Line, z ∈ F → (p.lineMap N).Isomorphic (primeLine z) := by
    by_cases hz : z ∈ F
    · obtain ⟨N,hN⟩ := hN z hz
      exact ⟨N,fun _ => hN⟩
    · exact ⟨1,fun h => (hz h).elim⟩
  choose N hN using ex
  have prod_iso (G : Finset X) (hG : G ⊆ F) :
      (p.lineMap (∏ z ∈ G, (N z)^(n z))).Isomorphic
        (∏ z ∈ G, (primeLine z)^(n z)) := by
    induction G using Finset.induction_on with
    | empty => simp; exact .refl _
    | @insert z G hz ih =>
      rw [Finset.prod_insert hz, Finset.prod_insert hz, map_mul, map_zpow]
      exact ((hN z (hG (Finset.mem_insert_self ..))).zpow (n z)).mul
        (ih (fun y hy => hG (Finset.mem_insert_of_mem hy)))
  exact ⟨∏ z ∈ F, (N z)^(n z), (prod_iso F le_rfl).trans he⟩

end DML.Picard
