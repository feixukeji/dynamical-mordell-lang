import PicardExcision

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification
open scoped nonZeroDivisors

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
include π dim in
theorem picard_decomposition (L : X.Line) :
    ∃ F : Finset X, (∀ x ∈ F, Order.height x = 1) ∧
      ∃ n : X → ℤ, ((∏ x ∈ F, (primeLine x) ^ (n x))).Isomorphic L := by
  classical
  have hfin := finite_frame π dim L (a := 1) one_ne_zero
  simp only [mul_one] at hfin
  let T := hfin.toFinset
  have ht (x : X) (hx : x ∈ T) : Order.height x = 1 := ((Set.Finite.mem_toFinset hfin).mp hx).1
  have h (y : X) (hy : Order.height y = 1) (hyT : y ∉ T) :
      LocalUnit y (L.coeff y * 1) := by
    rw [mul_one]
    by_contra hn
    apply hyT
    exact (Set.Finite.mem_toFinset hfin).mpr ⟨hy,hn⟩
  obtain ⟨F,hF,n,a,ha,hgood⟩ := decompose_frame π dim T ht L 1 one_ne_zero h
  let M := ∏ x ∈ F, (primeLine x) ^ (n x)
  have he : M.Isomorphic L := by
    apply frame_iso π dim (a := a) ha
    intro y hy
    exact hgood y hy
  exact ⟨F, fun x hx => ht x (hF hx), n, he⟩

end DML.Picard
