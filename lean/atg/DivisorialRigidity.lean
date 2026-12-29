module

public import ValuationCentre
public import PolarizedRank

/-! A substitute for the skewness argument of Lemma 8.2. A
divisorial order satisfying the one-sided inequality on the stalk
already satisfies equality on the entire function field. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K} {W : AddValuation (space K).Fn (WithTop ℤ)}
    {x y : (space K).Fn}
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hc : u.Centered p) (hcl : IsClosed {p}) (hfix : f p = p)
    (E : DivisorChart K W x y) (path : ChartPath K x y (u.coords 0) (u.coords 1))
    (h : ∀ a : (space K).Os p,
      d • W ((space K).toFn p a) ≤ W (f.mapFn ((space K).toFn p a)))

include hf hd hp hc hcl hfix E path h

theorem divisorial_rigidity (r : (space K).Fn) : W (f.mapFn r) = d • W r := by
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  obtain ⟨V,c,_,he,_,hfin,hlo⟩ := centred_cost hc hcl E path
  have hlen (I : Ideal ((space K).Os p)) :
      Module.length ((space K).Os p) ((space K).Os p ⧸ I.map (fixedStalk f hfix)) ≤
        (d:ℕ∞)^2 * Module.length ((space K).Os p) ((space K).Os p ⧸ I) := by
    rw [fixedStalk_length]
    apply mul_le_mul_left
    exact (length_degree (base K) f p (by rwa [hfix])).1.trans
      (by exact_mod_cast polarized_rank (base K) (surface K) f hf (ample K) hd hp)
  have hs (a) : d • V.v a ≤ V.v (fixedStalk f hfix a) := by
    rw [he,he,fixedStalk_toFn]
    exact h a
  have eq (a) : W (f.mapFn ((space K).toFn p a)) = d • W ((space K).toFn p a) := by
    rw [← fixedStalk_toFn f hfix,← he,← he]
    exact V.rigid _ (by omega : 0 < d) hlen hs hfin c hlo a
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective ((space K).Os p) r
  rw [(space K).algebraMap_fn] at e
  have hn := (map_ne_zero_iff _ ((space K).toFn_injective p)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have e' := (div_eq_iff hn).mp e
  have ha := eq a
  rw [e',map_mul,W.map_mul,W.map_mul,eq b,nsmul_add,← eq b] at ha
  exact (WithTop.add_right_cancel (W.ne_top_iff.mpr ((map_ne_zero f.mapFn).mpr hn))) ha

theorem comparable_eigen : EigenInput f u d :=
  Or.inl ⟨W,x,y,E.hy,E.direction,path,divisorial_rigidity hf hd hp hc hcl hfix E path h⟩

end DML.ProjectivePlane
