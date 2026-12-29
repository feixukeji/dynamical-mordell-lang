module

public import GeneratedClosure

/-! A presentation over an algebraically closed algebraic extension
of the base. Keeping this presentation fixed allows the ground field
to be enlarged to contain the initial point. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}

def BranchModel (L : Type) [Field L] (Y : Scheme.{0})
    (π : X ⟶ Sp K) (f : X ⟶ X) : Prop :=
  IsProjective π ∧ ∃ (H : X.Line) (d : ℕ), H.IsAmple ∧ 1 < d ∧
    (f.lineMap H).Isomorphic (H^d) ∧
    ∃ (p : Y ⟶ Sp L) (j : Y ⟶ X) (σ : K →+* L) (g : Y ⟶ Y),
      IsPullback j p π (Sp.map σ) ∧ SmoothN p 2 ∧
      g ≫ j = j ≫ f ∧ g ≫ p = p ∧ SmallBranch g d

theorem BranchModel.iterate {π : X ⟶ Sp K} {f : X ⟶ X}
    (h : BranchModel L Y π f) (k : ℕ) (hk : 0 < k) :
    BranchModel L Y π (morphismIterate f k) := by
  obtain ⟨hpr,H,d,ha,hd,hp,p,j,σ,g,sq,w,he,hg,hs⟩ := h
  exact ⟨hpr,H,d^k,ha,one_lt_pow₀ hd hk.ne',polarized_iterate f hp k,
    p,j,σ,morphismIterate g k,sq,w,iterate_compatible j he k,
    iterate_over g p hg k,hs.iterate w hg hk⟩

theorem pull_polarization {f : X ⟶ X} {g : Y ⟶ Y} (j : Y ⟶ X)
    (he : g ≫ j = j ≫ f) {H : X.Line} {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H^d)) :
    (g.lineMap (j.lineMap H)).Isomorphic (j.lineMap H ^ d) := by
  have eq : g.lineMap (j.lineMap H) = j.lineMap (f.lineMap H) := by
    change (g.lineMap.comp j.lineMap) H = _
    rw [← Scheme.Hom.comp_lineMap,he,Scheme.Hom.comp_lineMap]; rfl
  rw [eq,← map_pow]
  exact hp.pull _

theorem compare_integral [IsAlgClosed L]
    {π : X ⟶ Sp K}
    {p : Y ⟶ Sp L} {j : Y ⟶ X} {σ : K →+* L}
    (hσ : σ.IsIntegral) (sq : IsPullback j p π (Sp.map σ)) :
    ∃ (e : Sp L ⟶ Sp (AlgebraicClosure K)) (a : Y ⟶ geom π),
      IsIso e ∧ IsIso a ∧ IsPullback a p (geomπ π) e ∧ a ≫ geomProj π = j := by
  let _ := σ.toAlgebra
  let b : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  let e := Sp.map b.toRingHom
  have : IsIso e := map_iso_of_integral b.toRingHom
    (RingHom.IsIntegral.tower_top (algebraMap K (AlgebraicClosure K)) _ (by
      rw [show b.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = σ from
        RingHom.ext b.commutes]
      exact hσ))
  have he : e ≫ geomBase K = Sp.map σ := by
    unfold e geomBase
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext b.commutes)
  have pb : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  let a := pb.lift j (p ≫ e) (by rw [Category.assoc,he,sq.w])
  have ha : a ≫ geomProj π = j := pb.lift_fst ..
  have h : IsPullback a p (geomπ π) e :=
    IsPullback.of_right (by rw [ha,he]; exact sq) (pb.lift_snd ..) pb
  exact ⟨e,a,inferInstance,h.isIso_fst_of_isIso,h,ha⟩

theorem compare_closure [CharZero K] [CharZero L] [IsAlgClosed L]
    [Algebra.IsAlgebraic ℚ L] {π : X ⟶ Sp K}
    {p : Y ⟶ Sp L} {j : Y ⟶ X} {σ : K →+* L}
    (sq : IsPullback j p π (Sp.map σ)) :
    ∃ (e : Sp L ⟶ Sp (AlgebraicClosure K)) (a : Y ⟶ geom π),
      IsIso e ∧ IsIso a ∧ IsPullback a p (geomπ π) e ∧ a ≫ geomProj π = j := by
  let _ := σ.toAlgebra
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := L) K
  exact compare_integral (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K L)) sq

theorem compare_generated [CharZero K] [CharZero L] [IsAlgClosed L]
    (hK : (⊤ : IntermediateField ℚ K).FG)
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L) {π : X ⟶ Sp K}
    {p : Y ⟶ Sp L} {j : Y ⟶ X} {σ : K →+* L}
    (sq : IsPullback j p π (Sp.map σ)) :
    ∃ (e : Sp L ⟶ Sp (AlgebraicClosure K)) (a : Y ⟶ geom π),
      IsIso e ∧ IsIso a ∧ IsPullback a p (geomπ π) e ∧ a ≫ geomProj π = j := by
  let _ := σ.toAlgebra
  have := same_trdeg_algebraic hK ht
  exact compare_integral (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K L)) sq

end DML.Ramification
