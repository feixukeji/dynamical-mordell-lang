module

public import BackwardCost
public import PointSamples

/-! Pull back closed points over a finite rational list, with uniform
height bounds for any prescribed finite system of sections. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {H : X.Line}

omit [AlgebraicGeometry.IsIntegral X] in
theorem generated_power (ha : H.IsAmple) : ∃ a : ℕ, 0 < a ∧
    ∃ (n : ℕ) (s : Fin n → X.Raw), (H^a).Generates s := by
  classical
  obtain ⟨a,ha,J,_,s,h,_⟩ := ha.exists_generates
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  refine ⟨a,ha,_,s ∘ e.symm,fun j => h.reg _,?_⟩
  intro x
  obtain ⟨j,hj⟩ := h.exists_isUnit x
  exact ⟨e j,by simpa using hj⟩

theorem backward_sections (g : Geometric K E L) (f : X ⟶ X) (hf : f ≫ π = π)
    (ha : H.IsAmple) {d : ℕ} (hp : (f.lineMap H).Isomorphic (H^d)) (hd : 1 < d)
    {m n : ℕ} (s : Fin n → X.Raw) (hs : ∀ j, (H^m).Reg (s j))
    {r : ℕ} (u : Fin r → X.pt K) (hu : ∀ j, (u j).hom ≫ π = 𝟙 _) :
    ∃ B : ℝ, ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ j l, (⇑f)^[l] p.support = (u j).support → g.Projective (fun j => p.eval (s j)) B := by
  obtain ⟨a,hpos,_,v,hv⟩ := generated_power ha
  have hp' : (f.lineMap (H^a)).Isomorphic ((H^a)^d) := by
    rw [map_pow,← pow_mul,Nat.mul_comm,pow_mul]
    exact hp.pow a
  obtain ⟨C,_,hc⟩ := g.backward_cost π f hf hp' hd hv u hu
  have ht (j : Fin n) : ((H^a)^m).Reg (s j ^ a) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact (hs j).pow a
  obtain ⟨D,_,hD⟩ := g.section_bound π (hv.pow m) ht
  refine ⟨m*C+D,?_⟩
  intro p h j l he
  change ∀ᶠ i in g.large, g.cost s p i ≤ _
  filter_upwards [hc p h j l he,hD p h,g.cost_pow s p a,g.cost_pow v p m] with i hi hdi hsi hvi
  rw [hsi,hvi] at hdi
  have hn : 0 ≤ g.cost s p i := projectiveHeight_nonneg _
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast hpos
  linarith [mul_le_mul_of_nonneg_right ha' hn,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m)]

omit [AlgebraicGeometry.IsIntegral X] in
theorem geometric_lift (x : X) (hx : IsClosed {x}) :
    ∃ p : X.pt (AlgebraicClosure K), p.hom ≫ π = geomBase K ∧ p.support = x := by
  let F := X.residueField x
  let i : Sp F ⟶ X := X.fromSpecResidueField x
  let ρ := Sp.pre (i ≫ π)
  let _ := ρ.toAlgebra
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hfin : IsFinite (i ≫ π) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (locallyOfFiniteType_comp i π)
  have hρ : IsFinite (Sp.map ρ) := by unfold ρ; rw [Sp.map_pre]; exact hfin
  have : Module.Finite K F := (IsFinite.SpecMap_iff _).mp hρ
  let σ : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨(X.ptRes x).map σ.toRingHom,?_,((X.ptRes x).support_map _).trans
    (Scheme.pt.support_ptRes _)⟩
  change (Sp.map σ.toRingHom ≫ i) ≫ π = _
  rw [Category.assoc,← Sp.map_pre (i ≫ π),← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext σ.commutes)

end DML.Specialization.Geometric
