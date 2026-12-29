import FactorBound
import BranchStalkFacts
import PencilOrder

/-! Test a pulled-back ray on a line of the pencil whose image
is different. The resulting nonzero section has degree d. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open scoped ENat

theorem ray_pull_bound {p : space K} {f : space K ⟶ space K}
    [IsFinite f] [IsDominant f] {d : ℕ} (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hc : IsClosed {p}) (h : Pencil f p d) {s : (space K).Raw}
    (m : Line K) (hm : p ∈ m.carrier) (hs : (hyperplane K).Reg s)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ m.carrier) :
    f.rawMap s p ∉ maximalIdeal ((space K).Os p)^(d+1) := by
  classical
  obtain ⟨l,hl,hne⟩ := distinct_image_line hc h m hm
  obtain ⟨z,hz⟩ := hl
  have := Line.integral_source K
  have := l.closed_immersion
  have hzc := IntegralFibers.reflects_closed l.incl z (show IsClosed {l.incl z} by rwa [hz])
  let t := (l.incl ≫ f).rawMap s
  have hn : t z ≠ 0 :=
    (ray_order f hf (by omega) hp hc (pencil_singleton hc h) h l m ⟨z,hz⟩ hm hne hs he z hz).2
  have hn' : t ≠ 0 := fun e => hn (congrFun e z)
  have ht : ((l.incl ≫ f).lineMap (hyperplane K)).Reg t := hs.pull _
  have hfz := finiteZeros (lineBase K) (Line.source_dim K).le ht hn'
  have hdeg : degree ((l.incl ≫ f).lineMap (hyperplane K)) = (d : ℤ) := by
    have hh := degree_congr (lineBase K) (Line.source_dim K) (hp.pull l.incl)
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      map_pow, Numeric.power_degree (lineBase K) (Line.source_dim K), l.degree_one, mul_one] at hh
    exact hh
  have hle : (vanishing t z).toNat ≤ zeros t := by
    change _ ≤ ∑ᶠ w : source K, (vanishing t w).toNat
    apply single_le_finsum z
    · exact hfz.finite.subset fun w hw h0 => hw (congrArg ENat.toNat h0)
    · exact fun _ => Nat.zero_le _
  have hez := degree_eq_zeros (lineBase K) (Line.source_dim K) ht hn'
  rw [hdeg] at hez
  have hz' : zeros t = d := by exact_mod_cast hez.symm
  rw [hz'] at hle
  have hdvr := branch_dvr (Line.source_smooth K) z hzc
  have hlen : vanishing t z ≤ (d:ℕ∞) := by
    rw [← ENat.natCast_toNat (hfz.length z).ne]
    exact_mod_cast hle
  intro hab
  subst p
  have ht' := Ideal.mem_map_of_mem (l.incl.mapOs z) hab
  rw [Ideal.map_pow] at ht'
  have hpow : t z ∈ maximalIdeal ((source K).Os z) ^ (d+1) := by
    unfold t
    rw [Scheme.Hom.comp_rawMap]
    exact Ideal.pow_right_mono (map_maximalIdeal_le (l.incl.mapOs z)) _ ht'
  have hlow : ((d+1:ℕ) : ℕ∞) ≤ vanishing t z := by
    change _ ≤ Module.length _ (_ ⧸ Ideal.span {t z})
    rw [Module.length_quotient,← IsDiscreteValuationRing.coheight_pow_maximalIdeal
      ((source K).Os z) (d+1)]
    exact Order.coheight_anti ((Ideal.span_singleton_le_iff_mem _).mpr hpow)
  exact Nat.not_succ_le_self d (by exact_mod_cast hlow.trans hlen)

end DML.ProjectivePlane
