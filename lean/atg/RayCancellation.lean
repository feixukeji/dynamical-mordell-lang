import RayFactorisation
import BranchStalkFacts
import VectorCenter

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

private theorem section_row {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hc : IsClosed {p}) {s : (space K).Raw} (hs : (hyperplane K).Reg s) :
    ∃ a : Fin 3 → K, linearSection a = s := by
  obtain ⟨u,hu⟩ := Axes.exists_centered p hc
  obtain ⟨P,hP,he⟩ := section_form hu 1 s (by simpa using hs)
  obtain ⟨a,ha⟩ := exists_linear_row P hP
  exact ⟨a, (poly_linForm a).symm ▸ (ha ▸ he)⟩

set_option backward.isDefEq.respectTransparency false in
theorem ray_cancellation {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {x : space K} (c : CurveModel (base K) x) (z : c.C)
    (hz : IsClosed {z}) (hc : IsClosed {c.map z})
    {s t : (space K).Raw} (hs : RayAt (c.map z) s) (ht : RayAt (c.map z) t)
    (hne : ¬ Associated (s (c.map z)) (t (c.map z)))
    (hd : c.map.rawMap s z ∣ c.map.rawMap t z) :
    ∃ (b : (space K).Raw) (r : c.C.Os z), RayAt (c.map z) b ∧
      c.map.rawMap b z = c.map.rawMap s z * r ∧ r ∈ maximalIdeal (c.C.Os z) := by
  classical
  have := integral K
  have := c.projective
  obtain ⟨u,hu⟩ := hd
  obtain ⟨q,hq⟩ := residue_lifts (c.map ≫ base K) z hz u
  obtain ⟨a,ha⟩ := section_row hc hs.1
  obtain ⟨v,hv⟩ := section_row hc ht.1
  let b := linearSection (v + (-q) • a)
  have hb (p : space K) : b p = t p - (base K).spOs p q * s p := by
    have hh := linearSection_stalk_add_smul p v a 1 (-q)
    simp only [one_smul, map_one, one_mul, map_neg, neg_mul] at hh
    change linearSection (v + (-q) • a) p = _
    rw [hh, ha, hv, sub_eq_add_neg]
  have hn : v + (-q) • a ≠ 0 := by
    intro hh
    have hb0 : b (c.map z) = 0 := by
      change linearSection (v + (-q) • a) (c.map z) = 0
      rw [hh]
      simp [linearSection, DML.Equations.combination]
    rw [hb, sub_eq_zero] at hb0
    have hd' : s (c.map z) ∣ t (c.map z) := by
      exact ⟨(base K).spOs (c.map z) q, hb0.trans (mul_comm ..)⟩
    exact hne ((ray_prime hc hs).irreducible.associated_of_dvd (ray_prime hc ht).irreducible hd')
  obtain ⟨l,hl⟩ := Line.of_combination _ hn
  have hbp : b (c.map z) ∈ maximalIdeal ((space K).Os (c.map z)) := by
    rw [hb]
    have ht0 : t (c.map z) ∈ maximalIdeal ((space K).Os (c.map z)) :=
      mem_nonunits_iff.mpr ((ht.2.choose_spec.2 _).mpr ht.2.choose_spec.1)
    have hs0 : s (c.map z) ∈ maximalIdeal ((space K).Os (c.map z)) :=
      mem_nonunits_iff.mpr ((hs.2.choose_spec.2 _).mpr hs.2.choose_spec.1)
    exact (maximalIdeal ((space K).Os (c.map z))).sub_mem ht0
      ((maximalIdeal ((space K).Os (c.map z))).mul_mem_left _ hs0)
  have hlp : c.map z ∈ l.carrier := (hl _).mp (mem_nonunits_iff.mp hbp)
  have hreg : (hyperplane K).Reg b := DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _
  have hcoef (k : K) : c.map.mapOs z ((base K).spOs (c.map z) k) =
      (c.map ≫ base K).spOs z k := by
    rw [Scheme.Hom.spOs_apply (c.map ≫ base K), Scheme.Hom.comp_spCoord,
      Scheme.Hom.rawMap_apply, Scheme.Hom.spOs_apply]
  refine ⟨b, u - (c.map ≫ base K).spOs z q, ⟨hreg,l,hlp,hl⟩, ?_, hq⟩
  rw [Scheme.Hom.rawMap_apply, hb, map_sub, map_mul, hcoef, ← Scheme.Hom.rawMap_apply,
    ← Scheme.Hom.rawMap_apply, hu]
  ring

end DML.ProjectivePlane
