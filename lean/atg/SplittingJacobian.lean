module

public import TameDerivative

/-! The splitting curve is estimated directly. If every coordinate
is above the étale locus then so is the common projection. Otherwise
one pullback Jacobian, squared, absorbs all the ramification. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Order IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {B A D : Scheme.{0}}
    {π : B ⟶ Sp K} {q : A ⟶ Sp K} {p : D ⟶ Sp K}
    (b : SmoothN π 1) (a : SmoothN q 1) (w : SmoothN p 1)

theorem curve_chain (u : D ⟶ A) (hu : u ≫ q = p)
    (f : A ⟶ B) (hf : f ≫ π = q) (g : D ⟶ B) (hg : g ≫ π = p)
    (he : u ≫ f = g) (t : D) :
    b.jacobian w hg t = a.jacobian w hu t * u.mapOs t (b.jacobian a hf (u t)) := by
  subst g
  obtain ⟨z,hz⟩ := b.exists_chart (f (u t))
  apply (((b.volume_chart hz).map (f.mapOs (u t))).map (u.mapOs t)).mul_right_cancel
  have e := b.volume_pull w hg t z
  rw [Scheme.Hom.comp_mapOs] at e
  refine e.symm.trans ?_
  change w.volume t (u.mapOs t ∘ (f.mapOs (u t) ∘ z)) =
    _ * u.mapOs t (f.mapOs (u t) (b.volume (f (u t)) z))
  rw [a.volume_pull w hu,b.volume_pull a hf,map_mul,mul_assoc]

include w in
theorem closed_curve_dvr (t : D) [IsDomain (D.Os t)] [IsDiscreteValuationRing (D.Os t)] :
    IsClosed {t} := by
  have := w.smooth
  have he : (coheight t : WithBot ℕ∞) = 1 :=
    (ringKrullDim_stalk_eq_coheight t).symm.trans
      (IsDiscreteValuationRing.ringKrullDim_eq_one (D.Os t))
  have h := p.rdim_eq t
  rw [w.rdim,Nat.cast_one,show coheight t = 1 from WithBot.coe_eq_coe.mp he] at h
  have hx : IsMin t := height_eq_zero.mp (le_antisymm
    ((ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp (by rw [← h,zero_add]))
    zero_le)
  apply isClosed_of_closure_subset
  intro y hy
  have hs := specializes_iff_mem_closure.mpr hy
  exact ((show y ⤳ t from hx hs).antisymm hs).eq

variable [CharZero K] [AlgebraicGeometry.IsIntegral D] [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B]
    (f : A ⟶ B) [IsDominant f] (hf : f ≫ π = q)
    (g : D ⟶ B) [IsDominant g] (hg : g ≫ π = p)
    {r : ℕ} (u : Fin r → (D ⟶ A)) [∀ i, IsDominant (u i)] [∀ i, IsFinite (u i)]
    (hu : ∀ i, u i ≫ q = p) (he : ∀ i, u i ≫ f = g)
    (het : ∀ t, (∀ i, f.EtaleAt (u i t)) → g.EtaleAt t)
include b a w hf hg hu he het

theorem splitting_effective :
    Eff (((∏ i, (u i).lineMap (canonical q / f.lineMap (canonical π))) ^ 2) /
      (canonical p / g.lineMap (canonical π))) := by
  have := w.smooth
  let J := b.jacobian a hf
  let s (i) := (u i).rawMap J
  have hr := (product_regular (fun i => (u i).lineMap (canonical q / f.lineMap (canonical π)))
    s (fun i => (b.reg_jacobian a hf).pull _)).pow 2
  have nz (i) : D.atGen (s i) ≠ 0 := by
    unfold s
    rw [Scheme.Hom.atGen_rawMap]
    exact (map_ne_zero _).mpr (jacobian_ne_zero b a f hf _)
  apply (eff_iff_dvr p).mpr
  refine ⟨_,div_ne_zero (show D.atGen ((∏ i, s i) ^ 2) ≠ 0 from ?_)
    (show D.atGen (b.jacobian w hg) ≠ 0 from jacobian_ne_zero b w g hg _),?_⟩
  · rw [map_pow,map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
  intro t _
  apply regular_ratio (b.reg_jacobian w hg) hr t (jacobian_ne_zero b w g hg t)
  by_cases h : g.EtaleAt t
  · exact (b.isUnit_jacobian w hg h).dvd
  obtain ⟨i,hi⟩ := not_forall.mp (mt (het t) h)
  have hc := closed_curve_dvr w t
  have hu' : IsClosed {u i t} := by
    rw [← Set.image_singleton]
    exact (u i).isClosedMap _ hc
  have hdiv := jacobian_dvd_nonunit a w (u i) (hu i) t hc hu' (J (u i t))
    (fun h' => hi (etale_of_det b a f hf _ h'))
  rw [curve_chain b a w _ (hu i) f hf _ hg (he i),Pi.pow_apply,Finset.prod_apply]
  have d : s i t ∣ ∏ j, s j t := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [pow_two]
  exact mul_dvd_mul (hdiv.trans d) d

end DML.Ramification
