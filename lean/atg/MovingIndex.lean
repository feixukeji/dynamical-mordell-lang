module

public import BranchBalanced
public import BranchTangent

/-! Large branch index at a moving point forces both endpoint
inequalities and rules out simultaneous equality. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
open IsLocalRing IsDiscreteValuationRing
open scoped ENat

variable {x y : X} (c : CurveModel π x) (b : CurveModel π y) (f : X ⟶ X)
    (u : c.C ⟶ b.C) (h : u ≫ b.map = c.map ≫ f) (z : c.C)

include h in
theorem CurveModel.large_moving [IsProjective π] (hf : f ≫ π = π) (hz : IsClosed {z})
    [IsFinite u] (hc : IsClosed {c.map z})
    {e d : ℕ} (he : 0 < e) (hd : 0 < d) (hlen : localLength u z = (e:ℕ∞))
    {s s' t : X.Raw} (hs : Associated (f.rawMap s' (c.map z)) (s (c.map z)^d))
    (ht : ∃ a : X.Os (c.map z), IsUnit a ∧ f.rawMap t (c.map z) - a * t (c.map z)^d ∈
      Ideal.span {s (c.map z)})
    (hn : c.map.rawMap s z ≠ 0)
    (hbig : d < e)
    (hm : maximalIdeal (X.Os (c.map z)) =
      Ideal.span {s (c.map z)} ⊔ Ideal.span {t (c.map z)}) :
    c.map.rawMap s z ∣ (c.map.rawMap t z)^d ∧
    c.map.rawMap s z ∣ u.mapOs z (b.map.rawMap t (u z)) ∧
    (Associated (c.map.rawMap s z) ((c.map.rawMap t z)^d) →
      ¬ Associated (u.mapOs z (b.map.rawMap t (u z))) (c.map.rawMap s z)) := by
  have := c.smooth.smooth
  have := b.smooth.smooth
  have := IsProjective.isProper (c.map ≫ π)
  have := IsProjective.isProper (b.map ≫ π)
  have hzu : IsClosed {u z} := by simpa using u.isClosedMap _ hz
  have := (c.map ≫ π).isDomain_os z
  have := (b.map ≫ π).isDomain_os (u z)
  have := branch_dvr c.smooth z hz
  have := branch_dvr b.smooth (u z) hzu
  let _ := ((c.map ≫ π).spOs z).toAlgebra
  obtain ⟨p,hp⟩ := exists_irreducible (b.C.Os (u z))
  have hbase : u ≫ b.map ≫ π = c.map ≫ π := by
    rw [← Category.assoc,h,Category.assoc,hf]
  have hF (k : K) : c.map.mapOs z (π.spOs (c.map z) k) = (c.map ≫ π).spOs z k := by
    rw [Scheme.Hom.spOs_apply,Scheme.Hom.spOs_apply,Scheme.Hom.comp_spCoord]
    rfl
  have hG (k : K) : u.mapOs z ((b.map ≫ π).spOs (u z) k) = (c.map ≫ π).spOs z k := by
    rw [← hbase,Scheme.Hom.spOs_apply,Scheme.Hom.spOs_apply,Scheme.Hom.comp_spCoord u]
    rfl
  obtain ⟨a,ha,hdiv'⟩ := ht
  obtain ⟨v',he'⟩ := Ideal.mem_span_singleton.mp hdiv'
  have eq : u.mapOs z (b.map.rawMap t (u z)) =
      c.map.mapOs z (a*t (c.map z)^d + s (c.map z)*v') := by
    have heq := congrArg (fun g => Scheme.Hom.rawMap g t) h
    rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply,RingHom.comp_apply] at heq
    rw [← he',add_sub_cancel]
    exact congrFun heq z
  have hrel : PowerRelation (c.map.mapOs z) (u.mapOs z) d (s (c.map z)) := by
    obtain ⟨w,hw⟩ := hs
    have eq' := congrArg (fun g => Scheme.Hom.rawMap g s') h
    rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply,RingHom.comp_apply] at eq'
    refine ⟨b.map.rawMap s' (u z),w.val,w.isUnit,?_⟩
    have ev : u.mapOs z (b.map.rawMap s' (u z)) =
        c.map.mapOs z (f.rawMap s' (c.map z)) := congrFun eq' z
    rw [ev,← map_mul,hw,map_pow]
  have hdiv : c.map.rawMap s z ∣ (c.map.rawMap t z)^d := by
    by_contra hpole
    have hy : c.map.rawMap t z ≠ 0 := fun e => hpole (by rw [e,zero_pow hd.ne']; exact dvd_zero _)
    obtain ⟨r,hr⟩ := (ValuationRing.dvd_total (c.map.rawMap s z)
        ((c.map.rawMap t z)^d)).resolve_left hpole
    have hmr : r ∈ maximalIdeal (c.C.Os z) := by
      apply mem_nonunits_iff.mpr
      intro hur
      exact hpole (by rw [hr]; exact ⟨↑hur.unit⁻¹,by rw [mul_assoc,hur.mul_val_inv,mul_one]⟩)
    have hb : v' ∈ maximalIdeal ((X.Os (c.map z)))^(d-d) := by
      rw [Nat.sub_self,pow_zero,Ideal.one_eq_top]; trivial
    have hi := tangent_index (π.spOs (c.map z)) ((b.map ≫ π).spOs (u z))
      (c.map.mapOs z) (u.mapOs z) hF hG (residue_lifts π _ hc)
      (residue_lifts (b.map ≫ π) _ hzu) (residue_lifts (c.map ≫ π) _ hz)
      (c.fractions z) hm hp he hd (branch_index _ hp hlen)
      hrel hd le_rfl ha hb eq hmr (hr.trans (mul_comm ..)) hy
    exact hbig.not_ge (Nat.le_of_dvd hd hi)
  refine ⟨hdiv,?_,fun hy hb => hbig.not_ge (Nat.le_of_dvd hd ?_)⟩
  · rw [eq,map_add,map_mul,map_pow,map_mul]
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right ..)
  exact balanced_index (π.spOs (c.map z)) ((b.map ≫ π).spOs (u z))
    (c.map.mapOs z) (u.mapOs z) hF hG (residue_lifts π _ hc)
    (residue_lifts (b.map ≫ π) _ hzu) (residue_lifts (c.map ≫ π) _ hz)
    (c.fractions z) hm hp he hd (branch_index _ hp hlen)
    hrel ha eq hn hy hb

end DML.Ramification
