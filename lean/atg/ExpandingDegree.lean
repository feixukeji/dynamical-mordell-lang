module

public import ExceptionalCycles

/-! A polarized surface endomorphism of weight greater than one cannot
have generic degree one: the inverse would preserve dimensions of spaces
of sections along an unbounded sequence of powers. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem degree_one_iso {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (hn : ∀ y : Y, IsIntegrallyClosed (Y.Os y))
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (he : coverDegree f ≤ 1) : IsIso f := by
  let _ := f.mapFn.toAlgebra
  have hg : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (generic_square f) (inferInstance : IsFinite f)
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp hg
  have hd : Module.finrank Y.Fn X.Fn = 1 := le_antisymm he Module.finrank_pos
  exact integral_birat_iso hn f (birat_iff_bijective_mapFn.mpr
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd))

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] (f : X ⟶ X) (hf : f ≫ π = π)

include hf in
theorem section_injection [IsDominant f] (L : X.Line) : hd π L ≤ hd π (f.lineMap L) := by
  have : IsProjective (f ≫ π) := by rw [hf]; infer_instance
  have h := section_growth π f (M := 1) (fun _ : Fin 1 => 1)
    (fun c he i => by simpa [Subsingleton.elim i 0] using he)
    1 (by rw [map_one]; exact one_ne_zero)
    (fun _ => ⟨1,LineBundle.reg_one _,(one_mul _).symm⟩) L
  simpa only [Nat.cast_one,one_mul,hf] using h

include hf in
theorem expanding_degree [IsFinite f] [IsDominant f] [Smooth π]
    (dim : topologicalKrullDim X = 2) {H : X.Line} (ha : H.IsAmple) {d : ℕ}
    (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d)) : 1 < coverDegree f := by
  by_contra! he
  have := degree_one_iso (normal_of_smooth π) f he
  have := IsProjective.isProper π
  have hi : inv f ≫ π = π := by
    calc
      _ = inv f ≫ f ≫ π := by rw [hf]
      _ = π := IsIso.inv_hom_id_assoc ..
  have hb (n : ℕ) : Numerical.hd π (H^(d^n)) ≤ Numerical.hd π H := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := section_injection π (inv f) hi (f.lineMap (H^(d^n)))
      have eq : (inv f).lineMap (f.lineMap (H^(d^n))) = H^(d^n) := by
        change ((inv f).lineMap.comp f.lineMap) _ = _
        rw [← Scheme.Hom.comp_lineMap,IsIso.inv_hom_id,Scheme.Hom.id_lineMap]
        rfl
      rw [eq,map_pow,hd_congr π (hp.pow _),← pow_mul,← pow_succ'] at hh
      exact hh.trans ih
  obtain ⟨C,hC⟩ := Volume.volume_of_big π H ha.big
  have ht := tendsto_pow_atTop_atTop_of_one_lt hd
  obtain ⟨n,hn,hb'⟩ := ((ht.eventually hC).and
    (ht.eventually (eventually_gt_atTop (C * Volume.h0 π H)))).exists
  have he' : Volume.dim X = 2 := by exact_mod_cast (Volume.coe_dim π).trans dim
  rw [he'] at hn
  have hh := hb n
  rw [hd_sections,hd_sections] at hh
  have hle : Volume.h0 π (H^(d^n)) ≤ Volume.h0 π H := Int.ofNat_le.mp hh
  exact hb'.not_ge ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (hn.trans (Nat.mul_le_mul_left _ hle)))

end DML.Ramification
