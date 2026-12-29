import RelativeNumericTwist
import GeometricCurveAmpleness
import NumericPullbackScaling

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

theorem ample_mul_pull_ample {X B : Scheme.{0}} (p : X ⟶ B)
    {A : X.Line} {M : B.Line} (ha : A.IsAmple) (hm : M.IsAmple) :
    (A * p.lineMap M).IsAmple := by
  obtain ⟨n,hn,hgg⟩ := ((eventually_gt_atTop 0).and hm.eventually_globallyGenerated).exists
  apply (isAmple_pow_iff hn).mp
  rw [mul_pow,← map_pow]
  exact (ha.pow hn).mul_globallyGenerated (hgg.pull p)

set_option backward.isDefEq.respectTransparency false in
theorem relative_ample_gap {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) (f : X ⟶ X) (g : B ⟶ B) [IsFinite g] [IsDominant g]
    (hc : f ≫ p = p ≫ g) (hg : g ≫ ρ = ρ) {d : ℕ} (hd : 1 < d) (hdeg : coverDegree g = d)
    (htwist : ∀ A : X.Line, ∃ T : B.Line,
      degree T = 0 ∧ (f.lineMap A).Isomorphic (A^d * p.lineMap T))
    {H : X.Line} (hH : H.IsAmple) :
    ((f.lineMap H)^2 / H^3).IsAmple := by
  have := IsProjective.isProper ρ
  have := w.smooth
  obtain ⟨M,hM⟩ := IsProjective.exists_isAmple ρ
  obtain ⟨n,hn,hA⟩ := ((eventually_gt_atTop 0).and (hH.eventually_isAmple_mul ((p.lineMap M)⁻¹))).exists
  let A := H^n * (p.lineMap M)⁻¹
  have heq : H^n = A * p.lineMap M := by dsimp [A]; rw [mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨T,hT,hfA⟩ := htwist A
  let Q := T^2 * ((g.lineMap M)^2 / M^3)
  have : Flat g := g.flat_of_smooth_lqf ρ ρ (fun z => by rw [w.rdim,w.rdim])
  have hQ : Q.IsAmple := by
    apply positive_curve_line_ample ρ w
    dsimp [Q]
    rw [degree_mul ρ (dim_curve w),Numeric.power_degree ρ (dim_curve w),hT,mul_zero,zero_add,
      degree_div ρ (dim_curve w),Numeric.power_degree ρ (dim_curve w),
      flat_projection ρ (dim_curve w) ρ (dim_curve w) g hg,hdeg,
      Numeric.power_degree ρ (dim_curve w)]
    have hpos := ample_degree_pos w hM
    have hd' : (1:ℤ) < d := by exact_mod_cast hd
    norm_num
    exact (show 0 < (2*(d:ℤ)-3)*degree M from mul_pos (by omega) hpos) |> fun h => by linarith
  have hR : (A^(2*d-3) * p.lineMap Q).IsAmple :=
    ample_mul_pull_ample p (hA.pow (by omega)) hQ
  have hfa : f.lineMap (p.lineMap M) = p.lineMap (g.lineMap M) := by
    change (f.lineMap.comp p.lineMap) M = _
    rw [← Scheme.Hom.comp_lineMap,hc,Scheme.Hom.comp_lineMap]
    rfl
  have hL : (f.lineMap (H^n)).Isomorphic (A^d * p.lineMap (T * g.lineMap M)) := by
    rw [heq,map_mul,hfa]
    have hh := hfA.mul (LineBundle.Isomorphic.refl (p.lineMap (g.lineMap M)))
    rw [mul_assoc,← map_mul] at hh
    exact hh
  have hiso : ((f.lineMap (H^n))^2 / (H^n)^3).Isomorphic
      ((A^d * p.lineMap (T * g.lineMap M))^2 / (H^n)^3) := by
    simpa only [div_eq_mul_inv] using (hL.pow 2).mul (LineBundle.Isomorphic.refl (((H^n)^3)⁻¹))
  have htarget : (A^d * p.lineMap (T * g.lineMap M))^2 / (H^n)^3 =
      A^(2*d-3) * p.lineMap Q := by
    calc
      _ = (A^d * p.lineMap (T * g.lineMap M))^2 / (A * p.lineMap M)^3 := by
        exact congrArg (fun B : X.Line => (A^d * p.lineMap (T * g.lineMap M))^2 / B^3) heq
      _ = _ := by
        simp only [mul_pow,← div_mul_div_comm,← map_pow,← map_div]
        rw [← pow_mul,Nat.mul_comm d 2]
        have he : A^(2*d) / A^3 = A^(2*d-3) := by
          rw [show 2*d = (2*d-3)+3 by omega,pow_add,mul_div_cancel_right]
          simp
        rw [he]
        dsimp only [Q]
        congr 1
        rw [map_pow,mul_div_assoc]
  rw [htarget] at hiso
  have hpow : (((f.lineMap H)^2 / H^3)^n).IsAmple := by
    have hh := hR.of_isomorphic hiso.symm
    simpa only [div_pow,map_pow,← pow_mul,Nat.mul_comm n 2,Nat.mul_comm n 3] using hh
  exact (isAmple_pow_iff hn).mp hpow

end DML.Ramification
