module

public import SplittingJacobian

/-! Bound the canonical degree relative to the common projection,
rather than by the absolute degree of a Galois closure. The degree
of the splitting map cancels in the final comparison. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {B A D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral D]
    {π : B ⟶ Sp K} [IsProjective π] {q : A ⟶ Sp K} [IsProjective q]
    {p : D ⟶ Sp K} [IsProjective p]
    (b : SmoothN π 1) (a : SmoothN q 1) (w : SmoothN p 1)

omit [IsAlgClosed K] in
theorem dim_curve {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {s : X ⟶ Sp K} (h : SmoothN s 1) : topologicalKrullDim X = 1 := by
  have := h.smooth
  have e := s.rdim_eq_dim (genericPoint X)
  rw [h.rdim] at e
  exact_mod_cast e.symm

theorem degree_one (π : B ⟶ Sp K) [IsProjective π] (h : topologicalKrullDim B = 1) :
    degree (1 : B.Line) = 0 := by
  have he := degree_mul π h 1 1
  rw [one_mul] at he
  omega

theorem pull_nonpos (π : B ⟶ Sp K) [IsProjective π] (h : topologicalKrullDim B = 1)
    (p : D ⟶ Sp K) [IsProjective p] (hd : topologicalKrullDim D = 1)
    (g : D ⟶ B) [IsDominant g] {L : B.Line} (hl : degree L ≤ 0) :
    degree (g.lineMap L) ≤ 0 := by
  have ht := pull_degree_le π h p hd g (M := 1) (L := L) (by rwa [degree_one π h])
  rwa [map_one,degree_one p hd] at ht

include b w in
theorem base_slope (g : D ⟶ B) [IsDominant g] (hb : -2 ≤ degree (canonical π))
    {H : B.Line} (hH : 0 < degree H) :
    degree H * (-degree (g.lineMap (canonical π))) ≤ 2 * degree (g.lineMap H) := by
  let n := (degree H).toNat
  have en : (n:ℤ) = degree H := Int.toNat_of_nonneg hH.le
  have hi : 0 ≤ degree (canonical π ^ n * H^2) := by
    rw [degree_mul π (dim_curve b),Numeric.power_degree π (dim_curve b),
      Numeric.power_degree π (dim_curve b),en]
    push_cast
    nlinarith
  have ht := pull_nonneg π (dim_curve b) p (dim_curve w) g hi
  rw [map_mul,map_pow,map_pow,degree_mul p (dim_curve w),Numeric.power_degree p (dim_curve w),
    Numeric.power_degree p (dim_curve w),en] at ht
  push_cast at ht
  linarith

variable [CharZero K] (f : A ⟶ B) [IsDominant f] (hf : f ≫ π = q)
    (g : D ⟶ B) [IsDominant g] (hg : g ≫ π = p)
    {r : ℕ} (u : Fin r → (D ⟶ A)) [∀ i, IsDominant (u i)] [∀ i, IsFinite (u i)]
    (hu : ∀ i, u i ≫ q = p) (he : ∀ i, u i ≫ f = g)
    (het : ∀ t, (∀ i, f.EtaleAt (u i t)) → g.EtaleAt t)

include b a w hf hg hu he het

theorem splitting_canonical (ha : degree (canonical q) ≤ 0) (hb : degree (canonical π) ≤ 0) :
    degree (canonical p) ≤ 2 * (r : ℤ) * (-degree (g.lineMap (canonical π))) := by
  have h := nonneg_qeff p (dim_curve w) (splitting_effective b a w f hf g hg u hu he het).qEff
  rw [degree_div p (dim_curve w),Numeric.power_degree p (dim_curve w),degree_prod p (dim_curve w),
    degree_div p (dim_curve w)] at h
  have hi (i) : degree ((u i).lineMap (canonical q / f.lineMap (canonical π))) ≤
      -degree (g.lineMap (canonical π)) := by
    rw [map_div,degree_div p (dim_curve w)]
    have e : (u i).lineMap (f.lineMap (canonical π)) = g.lineMap (canonical π) := by
      rw [← he i,Scheme.Hom.comp_lineMap]; rfl
    rw [e]
    have := pull_nonpos q (dim_curve a) p (dim_curve w) (u i) ha
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have := pull_nonpos π (dim_curve b) p (dim_curve w) g hb
  push_cast at h
  linarith

theorem splitting_slope (ha : degree (canonical q) ≤ 0)
    (hb : -2 ≤ degree (canonical π)) (hb' : degree (canonical π) ≤ 0)
    {H : B.Line} (hH : 0 < degree H) :
    degree H * degree (canonical p) ≤ 4 * (r : ℤ) * degree (g.lineMap H) := by
  have h := splitting_canonical b a w f hf g hg u hu he het ha hb'
  have h' := base_slope b w g hb hH
  exact (mul_le_mul_of_nonneg_left h hH.le).trans (by
    linarith [mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg r)])

end DML.Ramification
