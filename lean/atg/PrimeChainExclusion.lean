module

public import CanonicalFloor

/-! Proposition exclude in §7, stated on prime curves of the original
surface. All normalizations, induced maps and degree identities used
in the proof are constructed here. The genus restriction is expressed
by failure of general type on the reduced image curve. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} [IsProjective π]

omit [IsProjective π] in
theorem CurveModel.low {x : X} (c : CurveModel π x)
    (hg : ¬ LogGeneral (incl x ≫ π) ∅) :
    -2 ≤ degree (canonical (c.map ≫ π)) ∧ degree (canonical (c.map ≫ π)) ≤ 0 := by
  have := c.smooth.smooth
  refine ⟨canonical_floor c.smooth,le_of_not_gt fun hp => hg ?_⟩
  have hb := big_positive (c.map ≫ π) (dim_curve c.smooth) hp
  have he : c.j ≫ incl x ≫ π = c.map ≫ π := (Category.assoc _ _ _).symm
  refine ⟨c.C,c.j,⟨inferInstance,by rw [he]; infer_instance,c.birat,?_⟩,?_⟩
  · rw [he,preimage_empty]
    exact snc_empty _
  · rw [he,preimage_empty,logCanonical]
    have e := (LineBundle.Isomorphic.refl (canonical (c.map ≫ π))).mul boundaryLine_empty
    rw [mul_one] at e
    exact hb.of_isomorphic e.symm

theorem CurveModel.degree_ge {x : X} (c : CurveModel π x) (hx : height x = 1)
    {H : X.Line} (ha : H.IsAmple) : weight H x ≤ degree (c.map.lineMap H) := by
  have := c.birat.isDominant
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have : IsProjective (c.j ≫ incl x ≫ π) := by rw [← Category.assoc]; infer_instance
  have hi : ∀ b : Fin 1 → (locus x).Fn,
      ∑ i, (1 : c.C.Fn) * c.j.mapFn (b i) = 0 → ∀ i, b i = 0 := by
    intro b hb
    simpa only [Fin.sum_univ_one,one_mul,map_eq_zero_iff _ c.j.mapFn.injective,
      Fin.forall_fin_one] using hb
  have h := curve_projection (incl x ≫ π) (dim_curve c.smooth) (locus_dim x hx)
    c.j (ha.pull_affine (incl x)) (fun _ : Fin 1 => 1) hi
  rw [Nat.cast_one,one_mul] at h
  rw [CurveModel.map,Scheme.Hom.comp_lineMap]
  exact h

theorem exclude_prime_chain [AlgebraicGeometry.IsIntegral X] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    {x : X} (hx : x ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (hself : 0 < weight (primeLine x) x)
    {M : ℕ → ℕ} (hm : ∀ k, MultiplicityBound x f k (M k))
    (hsmall : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k))
    (y : ℕ → X) (hy : ∀ i, height (y i) = 1) (hinj : Function.Injective y)
    (hstep : ∀ i, f (y (i+1)) = y i)
    (hlow : ∀ i, ¬ LogGeneral (incl (y i) ≫ π) ∅) :
    ¬ Tendsto (fun i => weight H (y i)) atTop atTop := by
  classical
  have := finite_of_wandering π dim f hf ha hd hp hi
  let c (i) := (CurveModel.exists_model π (y i) (hy i)).some
  choose u hfin hdom hcomm using fun i => (c (i+1)).next (c i) f (hstep i)
  let seq : NormalizedChain π f := ⟨y,hy,hinj,c,u,hcomm⟩
  have hcanon : LowCanonical seq := fun i => (c i).low (hlow i)
  intro h
  apply exclude_normalized dim hf ha hd hp hx hi hself hm hsmall seq hcanon
  exact tendsto_atTop_mono (fun i => (c i).degree_ge (hy i) ha) h

end DML.Ramification
