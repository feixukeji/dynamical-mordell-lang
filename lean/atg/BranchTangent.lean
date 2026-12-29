module

public import BranchMonomial
public import TangentIndex

/-! At a centre whose boundary parameter has order greater than
q times the other parameter, the corresponding d-th power formula
modulo the weighted error already bounds the branch index. -/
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
theorem CurveModel.tangent_bound [IsProjective π] (hf : f ≫ π = π) (hz : IsClosed {z})
    [IsFinite u] (hc : IsClosed {c.map z})
    {e d : ℕ} (he : 0 < e) (hd : 0 < d) (hlen : localLength u z = (e:ℕ∞))
    {s t : X.Raw} {v : X.Rawˣ} (hs : f.rawMap s = v.val * s^d)
    {q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (ht : ∃ a : X.Os (c.map z), IsUnit a ∧ f.rawMap t (c.map z) - a * t (c.map z)^d ∈
      Ideal.span {s (c.map z)} * maximalIdeal (X.Os (c.map z))^(d-q))
    (hpole : ¬ c.map.rawMap s z ∣ (c.map.rawMap t z)^q)
    (hm : maximalIdeal (X.Os (c.map z)) =
      Ideal.span {s (c.map z)} ⊔ Ideal.span {t (c.map z)}) :
    e ∣ d := by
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
  have hy : c.map.rawMap t z ≠ 0 := by
    intro hy
    exact hpole (by rw [hy,zero_pow hq.ne']; exact dvd_zero _)
  have hdiv := (ValuationRing.dvd_total (c.map.rawMap s z) ((c.map.rawMap t z)^q)).resolve_left hpole
  obtain ⟨r,hr⟩ := hdiv
  have hmr : r ∈ maximalIdeal (c.C.Os z) := by
    apply mem_nonunits_iff.mpr
    intro hur
    exact hpole (by rw [hr]; exact ⟨↑hur.unit⁻¹,by rw [mul_assoc,hur.mul_val_inv,mul_one]⟩)
  obtain ⟨a,ha,hdiv'⟩ := ht
  obtain ⟨v',hv',he'⟩ := Ideal.mem_span_singleton_mul.mp hdiv'
  have eq : u.mapOs z (b.map.rawMap t (u z)) =
      c.map.mapOs z (a*t (c.map z)^d + s (c.map z)*v') := by
    have heq := congrArg (fun g => Scheme.Hom.rawMap g t) h
    rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply,RingHom.comp_apply] at heq
    rw [he',add_sub_cancel]
    exact congrFun heq z
  exact tangent_index (π.spOs (c.map z)) ((b.map ≫ π).spOs (u z))
    (c.map.mapOs z) (u.mapOs z) hF hG (residue_lifts π _ hc)
    (residue_lifts (b.map ≫ π) _ hzu) (residue_lifts (c.map ≫ π) _ hz)
    (c.fractions z) hm hp he hd (branch_index _ hp hlen)
    (c.power_relation b f u h z hs) hq hqd ha hv' eq hmr (hr.trans (mul_comm ..)) hy

end DML.Ramification
