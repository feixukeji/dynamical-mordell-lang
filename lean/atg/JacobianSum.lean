module

public import EffectiveQuotient

/-! Both cases of the Jacobian divisor inequality in §7. At a
contracted prime the coefficient is controlled by the multiplicity
of the pulled-back curve at the image point. At every other prime
the ordered preimages supply an étale history. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}

/-- The multiplicity of the pullback of the reduced curve with generic
point x is at most M at every closed point. -/
def MultiplicityBound (x : X) (f : X ⟶ X) (k M : ℕ) : Prop :=
  ∀ z : X, IsClosed {z} →
    (morphismIterate f k).rawMap (primeEquation x) z ∉ maximalIdeal (X.Os z) ^ (M+1)

theorem reflects_closed_iterate (f : X ⟶ X) [IsFinite f] (z : X) (k : ℕ)
    (hc : IsClosed {(⇑f)^[k] z}) : IsClosed {z} := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [iterate_succ_apply'] at hc
    exact ih (IntegralFibers.reflects_closed f _ hc)

variable {K : Type} [Field K] [CharZero K]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Sp K} [IsProjective π] {q : Y ⟶ Sp K}
    (h : SmoothN π 2) (w : SmoothN q 2)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    {x : X} (hx : x ∈ primes f) {n d : ℕ}
    (hn : Late f x n) (hd : Few f ((⇑f)^[n] x) d)
    (k : ℕ) (u : Fin (d+1) → (Y ⟶ X)) (hu : ∀ i, u i ≫ π = q)
    (hi : Function.Injective (fun i => u i ≫ morphismIterate f (k+n)))
    (G : Y ⟶ X) (he : ∀ i, u i ≫ morphismIterate f (k+n+1) = G)
    {M : ℕ} (hpos : 0 < M) (hm : MultiplicityBound x f k M)

include h w hf hx hn hd hu hi he hpos hm

theorem coordinate_divides [IsDominant (u 0)] (y : Y) (hy : Order.height y = 1) :
    ∃ i, (u 0 ≫ morphismIterate f k).rawMap (primeEquation x) y ∣
      h.jacobian w (hu i) y ^ (2*M) := by
  have := h.smooth
  have := IsProjective.isProper π
  have := sep_of_sep π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  let p := u 0 ≫ morphismIterate f k
  by_cases hc : IsClosed {u 0 y}
  · obtain ⟨_,_,_,_,_,hdiv⟩ := jacobian_multiplicity h w (u 0) (hu 0) y hy hc M _
      (hm _ hc)
    refine ⟨0,?_⟩
    rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,Scheme.Hom.rawMap_apply]
    exact hdiv
  by_cases hs : IsUnit (primeEquation x (p y))
  · exact ⟨0,((p.isUnit_rawMap _ y).mpr hs).dvd⟩
  have hy' : ¬ IsClosed {p y} := by
    intro hpy
    unfold p at hpy
    rw [Scheme.Hom.comp_apply,iterate_apply] at hpy
    exact hc (reflects_closed_iterate f _ k hpy)
  have dim : topologicalKrullDim X = 2 := by
    have e := π.rdim_eq_dim x
    rw [h.rdim] at e
    exact_mod_cast e.symm
  have hg : x ≠ genericPoint X := fun eq =>
    (by decide : (1 : ℕ∞) ≠ 2) (hx.1.symm.trans
      ((congrArg Order.height eq).trans (generic_height dim)))
  have hxy : x ⤳ p y := specializes_iff_mem_closure.mpr
    (of_not_not (mt (prime_equation_unit h hx.1 _).mpr hs))
  have eq := (surface_specialization dim.le hxy hg hy').symm
  obtain ⟨i,hi'⟩ := ordered_jacobian h w f hf hx.1 hn hd k u hu hi G he y eq
  have hdiv : primeEquation x (p y) ∣ h.jacobian h hf (p y) := by
    rw [eq]
    exact prime_jacobian h hx.1 f hf hx.2
  exact ⟨i,((map_dvd (p.mapOs y) hdiv).trans hi').trans
    (dvd_pow_self _ (by omega : 2*M ≠ 0))⟩

theorem jacobian_sum [IsDominant f] [∀ i, IsDominant (u i)] :
    Eff (((∏ i, canonical q / (u i).lineMap (canonical π)) ^ (2*M)) /
      (u 0 ≫ morphismIterate f k).lineMap (primeLine x)) := by
  have := iterate_dominant f k
  let p := u 0 ≫ morphismIterate f k
  let s := primeEquation x
  let J (i) := h.jacobian w (hu i)
  have hs : (primeLine x).Reg s := (cuts_cartier (prime_cartier h x hx.1)).reg
  have ht := product_regular (fun i => canonical q / (u i).lineMap (canonical π)) J (fun i => h.reg_jacobian w (hu i))
  apply effective_ratio w (hs.pull p) (ht.pow (2*M))
  · intro y
    apply (Numerical.reg_ne_zero_iff (hs.pull p) y).mp
    intro e
    have hzero := congrArg Y.atGen e
    rw [p.atGen_rawMap,map_zero] at hzero
    exact prime_equation_ne h hx.1 (genericPoint X)
      ((map_eq_zero_iff _ p.mapFn.injective).mp hzero)
  · intro y
    rw [Pi.pow_apply,Finset.prod_apply]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
      jacobian_ne_zero h w _ (hu i) y)
  · intro y hy
    obtain ⟨i,hdiv⟩ := coordinate_divides h w f hf hx hn hd k u hu hi G he hpos hm y hy
    rw [Pi.pow_apply,Finset.prod_apply]
    exact hdiv.trans (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)

end DML.Ramification
