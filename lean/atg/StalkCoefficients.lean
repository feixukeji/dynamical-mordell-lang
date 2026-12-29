module

public import FixedGerm

/-! The residue homomorphism at a rational point retracts the ground field. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing

set_option backward.isDefEq.respectTransparency false in
theorem exists_stalk_coefficient_retraction {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (z : X) (hz : IsClosed {z}) :
    ∃ σ : X.Os z →+* K, IsLocalHom σ ∧ ∀ c : K, σ (π.spOs z c) = c := by
  have := IsProjective.isProper π
  let x : X.pt K := ⟨pointOfClosedPoint π z hz⟩
  have hx : x.support = z := pointOfClosedPoint_apply π z hz _
  have hl {T : Scheme.{0}} (a : T.pt K) (y : T) (hy : a.support = y) :
      IsLocalHom (a.evalOs' y hy) := by
    subst y
    rw [Scheme.pt.evalOs'_rfl]
    infer_instance
  refine ⟨x.evalOs' z hx, hl x z hx, ?_⟩
  intro c
  have he : π.pt x = Sp.pt (RingHom.id K) := by
    apply Scheme.pt.ext
    change x.hom ≫ π = Sp.map (RingHom.id K)
    rw [show x.hom ≫ π = 𝟙 _ from pointOfClosedPoint_comp π z hz, Sp.map_id]
  have hh : (x.evalOs' z hx) (π.spOs z c) = x.eval (π.spCoord c) := by
    have aux {T : Scheme.{0}} (a : T.pt K) (y : T) (hy : a.support = y)
        (f : T ⟶ Sp K) : (a.evalOs' y hy) (f.spOs y c) = a.eval (f.spCoord c) := by
      subst y
      rw [Scheme.pt.evalOs'_rfl, Scheme.pt.eval_def, Scheme.Hom.spOs_apply]
    exact aux x z hx π
  rw [hh, Scheme.Hom.eval_spCoord, he]
  simp

theorem combination_stalk {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (z : X) (s : Fin 3 → X.Raw) (c : Fin 3 → K) :
    (DML.Equations.combination π s c) z = ∑ i, π.spOs z (c i) * s i z := by
  classical
  simp only [DML.Equations.combination, Scheme.Hom.spOs_apply]
  simp

end DML.Ramification
