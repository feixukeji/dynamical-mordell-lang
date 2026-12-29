import HighRay
import RayDegree
import GapGrowth
import MarkedWitness

/-! For one specified centre take the maximum excess of any linear
contact over the boundary contact, over all places at this centre.
This maximum is taken only on nonlinear layers. -/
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
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
open OAI.NumberTheory.Transcendence.MixedTate
variable (c : NormalizedChain (base K) f) (ho : ∀ i, c.x i ∉ l.carrier)
    (hm : c.MarkedLow l.carrier) (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)
    {p : space K} (hc : IsClosed {p}) (hlp : p ∈ l.carrier)
    (hpt : ∀ i, p ∈ c.centres l.carrier i)
    (hsing : (⇑f) ⁻¹' {p} = {p})
    (ho1 : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d)
    {s : (space K).Raw} {v : (space K).Rawˣ}
    (hs : (hyperplane K).Reg s) (he : ∀ a, ¬ IsUnit (s a) ↔ a ∈ l.carrier)
    (hpow : f.rawMap s = v.val * s^d)

def gaps (p : space K) (s : (space K).Raw) (i : ℕ) : Set ℕ :=
  {a | ∃ (z : c.E i) (t : (space K).Raw), c.ν i z = p ∧ RayAt p t ∧
    a = contactOrder (c.ν i) z t - contactOrder (c.ν i) z s}

def maxGap (p : space K) (s : (space K).Raw) (i : ℕ) := sSup (gaps c p s i)

omit [IsDominant f] [IsFinite f] in
theorem gap_bound (p : space K) (s : (space K).Raw) (i : ℕ)
    (hdeg : 1 < c.deg (hyperplane K) i) :
    ∀ a ∈ gaps c p s i, a ≤ (c.deg (hyperplane K) i).toNat := by
  rintro _ ⟨z,t,_,ht,rfl⟩
  exact (Nat.sub_le ..).trans (ray_degree (c.prime i) (c.curves i) hdeg z ht).2

include hs he hlp hpt in
omit [IsDominant f] [IsFinite f] in
theorem gap_attained (i : ℕ) (hdeg : 1 < c.deg (hyperplane K) i) :
    maxGap c p s i ∈ gaps c p s i := by
  obtain ⟨z,_,hz⟩ := hpt i
  exact Nat.sSup_mem ⟨_,z,s,hz,⟨hs,l,hlp,he⟩,rfl⟩ ⟨_,gap_bound c p s i hdeg⟩

omit [IsDominant f] [IsFinite f] in
theorem le_maxGap {i : ℕ} (hdeg : 1 < c.deg (hyperplane K) i) (z : c.E i)
    (hz : c.ν i z = p) {t : (space K).Raw} (ht : RayAt p t) :
    contactOrder (c.ν i) z t ≤ contactOrder (c.ν i) z s + maxGap c p s i := by
  have hle : contactOrder (c.ν i) z t - contactOrder (c.ν i) z s ≤ maxGap c p s i :=
    le_csSup ⟨_,gap_bound c p s i hdeg⟩ ⟨z,t,hz,ht,rfl⟩
  omega

include hf hd hp hl hc hlp hpt hsing ho1 hs he hpow ho hm hg

theorem gap_eventually_zero : ∀ᶠ i in atTop, maxGap c p s i = 0 := by
  let D (i) := (c.deg (hyperplane K) i).toNat
  let E (i) := coverDegree (c.step i)
  have hpos (i) : 0 < c.deg (hyperplane K) i :=
    ample_degree_pos (c.curves i).smooth ((ample K).pull_affine (c.ν i))
  have hrel (i) : E i * D i = d * D (i+1) := by
    apply Nat.cast_injective (R := ℤ)
    unfold D
    rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (hpos i).le,
      Int.toNat_of_nonneg (hpos (i+1)).le]
    exact c.relation hf hp i
  refine gap_growth d hd E D _ (fun i => by have := hpos i; unfold D; omega) hrel
    (c.step_large hf (ample K) (by omega) hp hg) ?_
  obtain ⟨N,hN⟩ := c.place_lengths l.closed hl hm ho
  have hlarge := hg.eventually (eventually_gt_atTop (1:ℤ))
  filter_upwards [eventually_ge_atTop N,hlarge,(tendsto_add_atTop_nat 1).eventually hlarge]
    with i hi hdi hdj
  have hmem := gap_attained l c hlp hpt hs he i hdi
  refine ⟨gap_bound c p s i hdi _ hmem,?_⟩
  obtain ⟨w,t,hwp,ht,heq⟩ := hmem
  have hw : w ∈ c.places l.carrier i := show c.ν i w ∈ l.carrier from hwp.symm ▸ hlp
  obtain ⟨z,hz,rfl⟩ := (c.places_image hl i).ge hw
  have hzp : c.ν (i+1) z = p := by
    apply hsing.le
    change f (c.ν (i+1) z) = p
    rw [← Scheme.Hom.comp_apply,← c.comm,Scheme.Hom.comp_apply,hwp]
  have hlen : localLength (c.step i) z = (E i:ℕ∞) := by
    simpa only [NormalizedChain.down,Nat.add_zero,Category.comp_id,E] using hN i hi 1 z hz
  have hzc := c.place_isClosed ho l.closed _ z hz
  have hpen := pencil_of_full f hf hp hc hsing ho1
  have ht' : RayAt (c.ν (i+1) z) t := hzp.symm ▸ ht
  have hc' : IsClosed {c.ν (i+1) z} := hzp.symm ▸ hc
  have hsr : RayAt (c.ν (i+1) z) s := ⟨hs,l,hzp.symm ▸ hlp,he⟩
  rw [heq]
  exact ray_gap_step hf hd hp (c.curves (i+1)) (c.curves i) (c.step i) (c.comm i)
    z hzc hc' hlen hsr hpow (fun _ h => (ray_degree (c.prime _) (c.curves _) hdj z h).1)
    (hzp.symm ▸ hpen) (fun _ h => le_maxGap c hdj z hzp (hzp ▸ h)) ht'

end DML.ProjectivePlane
