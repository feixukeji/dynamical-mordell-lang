import MovingFrames
import MovingBranch
import MovingBranchValue
import TransverseChange

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Filter Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    {l : Line K} {d : ℕ} {w : OriginalMarked f l d}
    {hl : (⇑f) ⁻¹' l.carrier = l.carrier} (B : MovingFrames w hl)

omit [IsAlgClosed K] [CharZero K] in
theorem MovingFrames.boundary_power (_B : MovingFrames w hl) (p : space K) :
    Associated (f.rawMap w.s p) ((w.s p)^d) := by
  rw [w.power, Pi.mul_apply, Pi.pow_apply]
  exact (associated_unit_mul_right _ _ ((w.u.isUnit).apply p)).symm

theorem MovingFrames.local_germs (p : BoundaryLabel f l) :
    maximalIdeal ((space K).Os p.val) =
      Ideal.span {w.s p.val} ⊔ Ideal.span {B.t p p.val} :=
  line_pair_germs l (B.m p) (B.different p) p.property.2.1 p.property.1
    (B.incidence p) w.regular (B.regular p) w.equation (B.equation p)

theorem MovingFrames.local_gcd (p : BoundaryLabel f l) :
    Prime (w.s p.val) ∧ ¬ w.s p.val ∣ B.t p p.val := by
  have hh := transverse_change p.property.2.1 l (B.m p) (B.m p)
    (B.different p) (B.different p) p.property.1 (B.incidence p) (B.incidence p)
    w.regular w.regular (B.regular p) (B.regular p)
    w.equation w.equation (B.equation p) (B.equation p)
  exact ⟨hh.1,hh.2.1⟩

theorem MovingFrames.local_relPrime (p : BoundaryLabel f l) :
    IsRelPrime (w.s p.val) (B.t p p.val) := by
  have := integral K
  have := (base K).isRegularLocalRing p.val
  have : IsDomain ((space K).Os p.val) := IsRegularLocalRing.isDomain _
  exact ((B.local_gcd p).1.irreducible.isRelPrime_iff_not_dvd).mpr (B.local_gcd p).2

omit [IsAlgClosed K] [CharZero K] in
theorem MovingFrames.local_formula (p : BoundaryLabel f l) (n : ℕ) (hn : 0 < n)
    (hnd : n ≤ d) (hi : localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^n) :
    ∃ a : (space K).Os p.val, IsUnit a ∧
      f.rawMap (B.t (labelStep hl p)) p.val - a * (B.t p p.val)^d ∈
        Ideal.span {w.s p.val} * maximalIdeal ((space K).Os p.val)^(n-1) := by
  refine ⟨B.a p,B.unitA p,?_⟩
  rw [B.pullT, add_sub_cancel_left]
  exact Ideal.mul_mem_mul (Ideal.subset_span (mem_singleton _)) (B.order p n hn hnd hi)

theorem MovingFrames.divides (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    ∀ i : ℕ, ∀ z : w.c.E i, ∀ hz : z ∈ w.c.places l.carrier i,
      (w.c.ν i).rawMap w.s z ∣ ((w.c.ν i).rawMap (B.t (w.label hf hd hp hl i z hz)) z)^d := by
  classical
  intro i
  let c := w.c
  let P (j : ℕ) := ∀ z : c.E j, ∀ hz : z ∈ c.places l.carrier j,
    (c.ν j).rawMap w.s z ∣ ((c.ν j).rawMap (B.t (w.label hf hd hp hl j z hz)) z)^d
  have step (j : ℕ) (h : P (j+1)) : P j := by
    intro z hz
    obtain ⟨b,hb,heb⟩ := (c.places_image hl j).ge hz
    subst z
    have hlabel : labelStep hl (w.label hf hd hp hl (j+1) b hb) =
        w.label hf hd hp hl j (c.step j b) hz := by
      apply Subtype.ext
      change f (c.ν (j+1) b) = c.ν j (c.step j b)
      rw [← Scheme.Hom.comp_apply, ← c.comm, Scheme.Hom.comp_apply]
    let p := w.label hf hd hp hl (j+1) b hb
    have ht : ∃ a : (space K).Os (c.ν (j+1) b), IsUnit a ∧
        f.rawMap (B.t (labelStep hl p)) (c.ν (j+1) b) -
          a * (B.t p (c.ν (j+1) b))^d ∈ Ideal.span {w.s (c.ν (j+1) b)} := by
      change ∃ a : (space K).Os p.val, IsUnit a ∧
        f.rawMap (B.t (labelStep hl p)) p.val - a * (B.t p p.val)^d ∈ Ideal.span {w.s p.val}
      refine ⟨B.a p, B.unitA p, ?_⟩
      rw [B.pullT, add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (mem_singleton _))
    have hh := CurveModel.moving_dvd_target (c.curves _) (c.curves _) f
      (c.step j) (c.comm j) b hf (c.place_isClosed w.off l.closed _ b hb)
      (B.boundary_power (c.ν (j+1) b)) ht (h b hb)
    change (c.ν j).rawMap w.s (c.step j b) ∣ _ at hh
    rw [hlabel] at hh
    exact hh
  obtain ⟨N,hN⟩ := c.place_lengths l.closed hl w.low w.off
  obtain ⟨j,hbig,hj,hi⟩ := ((c.step_large hf (ample K) (by omega : 0 < d) hp w.grows).and_eventually
    ((eventually_ge_atTop N).and (eventually_ge_atTop i))).exists
  have htop : P (j+1) := by
    intro z hz
    let p := w.label hf hd hp hl (j+1) z hz
    have hlen : localLength (c.step j) z = (coverDegree (c.step j) : ℕ∞) := by
      simpa only [NormalizedChain.down, Nat.add_zero, Category.comp_id] using hN j hj 1 z hz
    have hm := B.local_germs p
    have ht : ∃ a : (space K).Os (c.ν (j+1) z), IsUnit a ∧
        f.rawMap (B.t (labelStep hl p)) (c.ν (j+1) z) -
          a * (B.t p (c.ν (j+1) z))^d ∈ Ideal.span {w.s (c.ν (j+1) z)} := by
      change ∃ a : (space K).Os p.val, IsUnit a ∧
        f.rawMap (B.t (labelStep hl p)) p.val - a * (B.t p p.val)^d ∈ Ideal.span {w.s p.val}
      refine ⟨B.a p, B.unitA p, ?_⟩
      rw [B.pullT, add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (mem_singleton _))
    have hn : (c.ν (j+1)).rawMap w.s z ≠ 0 :=
      (reg_ne_zero_iff (w.regular.pull _) z).mp (c.section_nonzero w.equation w.off _)
    exact (CurveModel.large_moving_branch (c.curves _) (c.curves _) f (c.step j)
      (c.comm j) z hf (c.place_isClosed w.off l.closed _ z hz)
      p.property.2.1
      (by omega : 0 < coverDegree (c.step j)) (by omega : 0 < d) hlen
      (B.boundary_power _) ht hn hbig hm).1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i ≤ j+1 by omega)
  rw [hk] at htop
  exact (show ∀ k, P (i+k) → P i from by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun hh => ih (step _ hh)) k htop

end DML.ProjectivePlane
