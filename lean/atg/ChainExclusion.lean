module

public import NormalizedChain

/-! Exclude the growing low-genus chain by splitting one fixed
length over the infinitely many steps of degree greater than d.
The curve hypothesis is expressed in canonical degrees. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Filter Set Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} {H : X.Line} {d : ℕ}

def LowCanonical (c : NormalizedChain π f) : Prop :=
  ∀ i, -2 ≤ degree (canonical (c.base i)) ∧ degree (canonical (c.base i)) ≤ 0

theorem exclude_of_tuple_bound [X.IsSeparated] {l : ℕ} (ht : TupleBound π f H d l)
    (hf : f ≫ π = π) (ha : H.IsAmple) (hd : 0 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    (c : NormalizedChain π f) (hk : LowCanonical c) :
    ¬ Tendsto (c.deg H) atTop atTop := by
  intro hg
  obtain ⟨S,hs,E,bound⟩ := split_degree_bound ht ha hp
  have hi : Function.Injective (fun i : ℕ => c.x (i+1+l)) := by
    intro i j h
    have := c.distinct h
    omega
  obtain ⟨i,hstep,havoid,hlarge⟩ := ((c.step_large hf ha hd hp hg).and_eventually
    ((avoids_finite hi hs).and (hg.eventually (eventually_gt_atTop E)))).exists
  let j := i+1+l
  let p := c.down (i+1) l
  let s := p ≫ c.step i
  obtain ⟨_,_⟩ := c.finite_down (i+1) l
  have comm : p ≫ c.ν (i+1) = c.ν j ≫ morphismIterate f l := c.down_comm _ _
  have he : s ≫ c.ν i = c.ν j ≫ morphismIterate f (l+1) := by
    unfold s
    rw [Category.assoc,c.comm,← Category.assoc,comm,Category.assoc]
    rfl
  have hover : s ≫ c.ν i ≫ π = c.ν j ≫ π := by
    rw [← Category.assoc,he,Category.assoc,iterate_over f π hf]
  have halg := curve_algebraic (c.curves (i+1)).smooth (c.curves j).smooth p
    (c.down_over hf (i+1) l)
  obtain ⟨Ω,_,b,a,hgen,hb,hsep⟩ := generic_tuple (c.base i) (c.curves (i+1)).j
    (c.curves (i+1)).birat (c.step i) hstep p halg
  have hdist : Function.Injective (fun k => a k ≫ c.ν j ≫ morphismIterate f l) := by
    rw [← comm]
    simpa only [NormalizedChain.ν,CurveModel.map,Category.assoc] using hsep
  have ht' : c.ν j (genericPoint (c.E j)) = c.x j := (c.curves j).generic
  exact hlarge.not_ge (bound (c.ν j) (c.ν i) (c.curves j).smooth (c.curves i).smooth
    (hk j).2 (hk i).1 (hk i).2 s he hover b hgen a hb hdist
    (by rw [ht']; exact c.prime j) (by rw [ht']; exact havoid))

theorem exclude_normalized [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (hf : f ≫ π = π)
    (ha : H.IsAmple) (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    {x : X} (hx : x ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (hself : 0 < weight (primeLine x) x)
    {M : ℕ → ℕ} (hm : ∀ k, MultiplicityBound x f k (M k))
    (hsmall : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k))
    (c : NormalizedChain π f) (hk : LowCanonical c) :
    ¬ Tendsto (c.deg H) atTop atTop := by
  have := IsProjective.isProper π
  have := sep_of_sep π
  have h := rank_two π dim
  have := finite_of_wandering π dim f hf ha hd hp hi
  have : IsDominant f := by
    have e : f (genericPoint X) = genericPoint X :=
      full_height h ((height_image π f _).trans (generic_height dim))
    exact ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨_,e⟩)⟩
  obtain ⟨l,ho⟩ := (ordered_models_of_wandering h f hf ha hd hp hx hi hself hm hsmall).exists
  exact exclude_of_tuple_bound (uniform_tuples h hf ho ha) hf ha (by omega) hp c hk

end DML.Ramification
