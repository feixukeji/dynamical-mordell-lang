module

public import BaseTrace

/-! A large slope step forces only one direction at the penultimate
level of a splitting family. This uses the canonical bound for pairs
and the splitting estimate on the very same curve. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} {c : NormalizedChain π f}
    {b : source K ⟶ source K}

theorem PairBound.coincide {l : ℕ} (h : PairBound b l)
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] {q : D ⟶ Sp K} [IsProjective q]
    (w : SmoothN q 1) {r : ℕ} (u : Fin r → (D ⟶ source K)) [∀ i, IsDominant (u i)]
    (hu : ∀ i, u i ≫ lineBase K = q) (G : D ⟶ source K)
    (he : ∀ i, u i ≫ morphismIterate b (l+1) = G) (i j : Fin r)
    (hdeg : degree (canonical q) < degree ((u i).lineMap (lineBundle K))) :
    u i ≫ morphismIterate b l = u j ≫ morphismIterate b l := by
  by_contra hh
  let z : Fin 2 → (D ⟶ source K) := fun k => u (![i,j] k)
  have : ∀ k, IsDominant (z k) := fun k => inferInstanceAs (IsDominant (u (![i,j] k)))
  have hi : Function.Injective (fun k => z k ≫ morphismIterate b l) := by
    intro a c hac
    fin_cases a <;> fin_cases c
    · rfl
    · exact (hh hac).elim
    · exact (hh hac.symm).elim
    · rfl
  have ht := h q w z (fun _ => hu _) hi G (fun _ => he _)
  have := Line.integral_source K
  have hn := pull_nonneg (lineBase K) (Line.source_dim K) q (dim_curve w)
    (u i) (L := lineBundle K) (by rw [lineBundle,degree_relO1_line]; decide)
  change 2 * degree ((u i).lineMap (lineBundle K)) ≤ degree (canonical q) at ht
  omega

namespace BaseTrace

def Separates (a : BaseTrace c b) (d i : ℕ) : Prop :=
  ∀ {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] (q : D ⟶ Sp K) [IsProjective q]
    (u : Fin (d+1) → (D ⟶ c.E (i+1))) [∀ j, IsDominant (u j)],
    (∀ j, u j ≫ c.base (i+1) = q) →
    Function.Injective (fun j => u j ≫ c.ν (i+1)) →
    (∀ j k, u j ≫ c.step i = u k ≫ c.step i) →
    ¬ ∀ j k, u j ≫ a.v (i+1) = u k ≫ a.v (i+1)

variable (a : BaseTrace c b) (hf : f ≫ π = π)
    {d : ℕ} (hb : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))

include hf hb in
set_option maxHeartbeats 800000 in
theorem step_bound [X.IsSeparated] {l : ℕ} (ht : PairBound b l)
    (hk : LowCanonical c) (i : ℕ) (hsep : a.Separates d i)
    (hstep : d < coverDegree (c.step i))
    [IsFinite (a.v i)] [IsFinite (a.v (i+1+l))] [IsDominant (a.v (i+1+l))] :
    a.m i ≤ 4 * (↑(d+1 : ℕ) : ℤ) * (d:ℤ)^(l+1) := by
  let j := i+1+l
  let p := c.down (i+1) l
  let s := p ≫ c.step i
  obtain ⟨_,_⟩ := c.finite_down (i+1) l
  have over : s ≫ c.base i = c.base j := by
    have h : c.step i ≫ c.base i = c.base (i+1) := by
      unfold NormalizedChain.base NormalizedChain.ν
      rw [← Category.assoc,c.comm,Category.assoc,hf]
    unfold s
    rw [Category.assoc,h]
    exact c.down_over hf _ _
  have comm : p ≫ a.v (i+1) = a.v j ≫ morphismIterate b l := a.down _ _
  have he : s ≫ a.v i = a.v j ≫ morphismIterate b (l+1) := by
    unfold s
    rw [Category.assoc,a.step,← Category.assoc,comm,Category.assoc]
    rfl
  obtain ⟨Ω,_,y,x,hgen,hx,hi⟩ := generic_tuple (c.base i) (c.curves (i+1)).j
    (c.curves (i+1)).birat (c.step i) hstep p
      (curve_algebraic (c.curves (i+1)).smooth (c.curves j).smooth p (c.down_over hf _ _))
  obtain ⟨D,_,g,u,_,_,hproj,w,split,hdis⟩ :=
    exists_splitting (c.curves i).smooth s (p ≫ c.ν (i+1)) y hgen x hx
      (by simpa only [NormalizedChain.ν,CurveModel.map,Category.assoc] using hi)
  have := split.finite
  have := split.dominant
  have hbase (k) : u k ≫ c.base j = g ≫ c.base i := by
    rw [← over,← Category.assoc,split.common]
  have hpos : 0 < a.m i := ample_degree_pos (c.curves i).smooth
    ((direction_ample K).pull_affine (a.v i))
  have slope := splitting_slope (c.curves i).smooth (c.curves j).smooth w s over g rfl u
    hbase split.common split.etale (hk j).2 (hk i).1 (hk i).2 hpos
  let v (k) := u k ≫ a.v j
  have hv (k) : v k ≫ morphismIterate b (l+1) = g ≫ a.v i := by
    unfold v
    rw [Category.assoc,← he,← Category.assoc,split.common]
  by_contra! hbig
  let z (k) := u k ≫ p
  have : ∀ k, IsDominant (z k) := fun k => inferInstanceAs (IsDominant (u k ≫ p))
  have : ∀ k, IsDominant (v k) := fun k => inferInstanceAs (IsDominant (u k ≫ a.v j))
  apply hsep (g ≫ c.base i) z
  · intro k
    unfold z
    rw [Category.assoc,c.down_over hf,hbase]
  · simpa only [z,Category.assoc] using hdis
  · intro k m
    unfold z
    rw [Category.assoc,Category.assoc]
    exact (split.common k).trans (split.common m).symm
  intro k m
  unfold z
  rw [Category.assoc,Category.assoc,comm,← Category.assoc,← Category.assoc]
  apply ht.coincide w v (fun t => by unfold v; rw [Category.assoc,a.over,hbase]) _ hv
  by_contra! hle
  have h0 := ample_degree_pos w ((direction_ample K).pull_affine (v k))
  apply hbig.not_ge
  have eq := degree_after_iterate w b hb (v k) (l+1)
  rw [hv,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at eq
  simpa only [one_mul] using cancel_splitting_degree h0 hpos (by decide : (0:ℤ) ≤ 1)
    (by rw [one_mul]; exact hle) slope eq

end BaseTrace

end DML.ProjectivePlane
