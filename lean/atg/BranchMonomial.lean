module

public import MonomialIndex
public import BranchStalkFacts
public import BranchFractions

/-! Compare the two pullbacks in the same branch local ring.
Neither of the two plane curves has to be smooth at the centre. -/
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
omit [IsAlgClosed K] [CharZero K] in
theorem CurveModel.power_relation {s : X.Raw} {w : X.Rawˣ} {d : ℕ}
    (he : f.rawMap s = w.val * s^d) :
    PowerRelation (c.map.mapOs z) (u.mapOs z) d (s (c.map z)) := by
  have eq := congrArg (fun v => Scheme.Hom.rawMap v s) h
  rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f,
    RingHom.comp_apply,RingHom.comp_apply,he,map_mul,map_pow] at eq
  let w' : (X.Os (c.map z))ˣ := (w.isUnit.apply (c.map z)).unit
  refine ⟨b.map.rawMap s (u z),↑w'⁻¹,(w'⁻¹).isUnit,?_⟩
  have ev : u.mapOs z (b.map.rawMap s (u z)) =
      c.map.mapOs z (w.val (c.map z)) * (c.map.mapOs z (s (c.map z)))^d := congrFun eq z
  rw [ev,mul_comm (c.map.mapOs z (w.val (c.map z))),mul_assoc,← map_mul]
  change _ = _ * c.map.mapOs z (w'.val * ↑w'⁻¹)
  rw [Units.mul_inv,map_one,mul_one]

include h in
theorem CurveModel.monomial_bound [IsProjective π] (hf : f ≫ π = π) (hz : IsClosed {z})
    [IsFinite u] (hc : IsClosed {c.map z})
    {e d : ℕ} (he : 0 < e) (hd : 0 < d) (hlen : localLength u z = (e:ℕ∞))
    {s t : X.Raw} {v : X.Rawˣ} (hs : f.rawMap s = v.val * s^d)
    {a : X.Raw} (ht : Associated (f.rawMap a (c.map z)) (t (c.map z)^d))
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
  have hrel : PowerRelation (c.map.mapOs z) (u.mapOs z) d (t (c.map z)) := by
    obtain ⟨w,hw⟩ := ht
    have eq := congrArg (fun g => Scheme.Hom.rawMap g a) h
    rw [Scheme.Hom.comp_rawMap u b.map,Scheme.Hom.comp_rawMap c.map f,
      RingHom.comp_apply,RingHom.comp_apply] at eq
    refine ⟨b.map.rawMap a (u z),w.val,w.isUnit,?_⟩
    have ev : u.mapOs z (b.map.rawMap a (u z)) =
        c.map.mapOs z (f.rawMap a (c.map z)) := congrFun eq z
    rw [ev,← map_mul,hw,map_pow]
  exact monomial_index (π.spOs (c.map z)) ((b.map ≫ π).spOs (u z))
    (c.map.mapOs z) (u.mapOs z) hF hG (residue_lifts π _ hc)
    (residue_lifts (b.map ≫ π) _ hzu) (residue_lifts (c.map ≫ π) _ hz)
    (c.fractions z) hm hp he hd (branch_index _ hp hlen)
    (c.power_relation b f u h z hs) hrel

end DML.Ramification
