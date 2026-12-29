import BranchTangent
import RayGapStep
import RayCancellation
import FullTransverse

/-! On a step with branch index larger than d, full order at the
centre forces the boundary equation to have minimal order. Cancelling
the initial residue produces a ray with strictly larger order. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

variable {x y : space K} (c : CurveModel (base K) x) (b : CurveModel (base K) y)
    (u : c.C ⟶ b.C) [IsFinite u] (h : u ≫ b.map = c.map ≫ f)
    (z : c.C) (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {e : ℕ} (hlen : localLength u z = (e:ℕ∞))
    {s : (space K).Raw} {v : (space K).Rawˣ}
    (hs : RayAt (c.map z) s) (hpow : f.rawMap s = v.val * s^d)
    (hn : ∀ t, RayAt (c.map z) t → c.map.rawMap t z ≠ 0)
open IsDiscreteValuationRing

include hf hd hp h hz hc hlen hs hpow hn in
theorem high_ray_of_large (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hlp : c.map z ∈ l.carrier) (he : ∀ a, ¬ IsUnit (s a) ↔ a ∈ l.carrier)
    (hsing : (⇑f) ⁻¹' {c.map z} = {c.map z})
    (ho : localIdeal f (c.map z) 1 ≤ maximalIdeal ((space K).Os (c.map z))^d)
    (hbig : d < e) :
    ∃ t, RayAt (c.map z) t ∧ contactOrder c.map z s < contactOrder c.map z t := by
  have := (base K).isRegularLocalRing (c.map z)
  have := c.smooth.smooth
  have := (c.map ≫ base K).isDomain_os z
  have := branch_dvr c.smooth z hz
  obtain ⟨m,hmp,hne⟩ := other_direction hc l hlp
  obtain ⟨a,ha,ha'⟩ := m.equation
  have hr : RayAt (c.map z) a := ⟨ha,m,hmp,ha'⟩
  have hm := line_pair_germs l m hne hc hlp hmp hs.1 ha he ha'
  have hdiv : c.map.rawMap s z ∣ c.map.rawMap a z := by
    by_contra hnd
    have hx := full_transverse hf hd hp l m hne hl hc hlp hmp hsing ho hs.1 ha he ha'
    have hidx := c.tangent_bound b f u h z hf hz hc (by omega : 0 < e)
      (by omega : 0 < d) hlen hpow Nat.one_pos hd.le hx (by simpa using hnd) hm
    exact hbig.not_ge (Nat.le_of_dvd (by omega) hidx)
  have hna : ¬ Associated (s (c.map z)) (a (c.map z)) := by
    intro hh
    have hg := Submodule.spanFinrank_span_le_ncard_of_finite
      (R := (space K).Os (c.map z)) (Set.finite_singleton (a (c.map z)))
    rw [Ideal.span_singleton_eq_span_singleton.mpr hh,sup_idem] at hm
    rw [Ideal.submodule_span_eq,← hm,← embeddingDim_eq_spanFinrank,plane_embedding_dim hc,
      Set.ncard_singleton] at hg
    omega
  obtain ⟨t,r,ht,heq,hr'⟩ := ray_cancellation c z hz hc hs hr hna hdiv
  refine ⟨t,ht,?_⟩
  have hp' := (val_pow_mem r 1).mp (by simpa using hr')
  have hl : addVal (c.C.Os z) (c.map.rawMap s z) + 1 ≤
      addVal (c.C.Os z) (c.map.rawMap t z) := by
    rw [heq,addVal_mul]
    exact add_le_add le_rfl (by simpa using hp')
  change addVal (c.C.Os z) (c.map.mapOs z (s (c.map z))) + 1 ≤
    addVal (c.C.Os z) (c.map.mapOs z (t (c.map z))) at hl
  rw [order_value _ _ _ (hn _ hs),order_value _ _ _ (hn _ ht)] at hl
  exact Nat.lt_of_succ_le (by exact_mod_cast hl)

end DML.ProjectivePlane
