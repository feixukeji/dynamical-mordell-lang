module

public import CurveProjection

/-! Number of distinct geometric points over the generic point of a
curve. There is no smoothness hypothesis on either curve, and the
field of definition of the points can be arbitrary. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Cardinal Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem independent_of_embeddings {K E Ω : Type} [Field K] [Field E] [Field Ω]
    (σ : K →+* E) (τ : K →+* Ω) {r : ℕ} (a : Fin r → E →+* Ω)
    (hi : Function.Injective a) (he : ∀ i, (a i).comp σ = τ) :
    ∃ v : Fin r → E, ∀ c : Fin r → K, ∑ i, v i * σ (c i) = 0 → ∀ i, c i = 0 := by
  let _ := σ.toAlgebra
  let _ := τ.toAlgebra
  let b (i : Fin r) : E →ₐ[K] Ω := ⟨a i,DFunLike.congr_fun (he i)⟩
  have hb : Function.Injective b := fun i j e => hi (congrArg AlgHom.toRingHom e)
  have hr : (r : Cardinal) ≤ Module.rank K E := by
    by_cases h : Module.Finite K E
    · simpa only [mk_fin,lift_id] using
        (mk_le_of_injective hb).trans (cardinalMk_algHom_le_rank K E Ω)
    · exact (show (r : Cardinal) < ℵ₀ from natCast_lt_aleph0).le.trans (le_of_not_gt (mt Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank hr
  refine ⟨v,fun c hc => Fintype.linearIndependent_iff.mp hv c ?_⟩
  simpa only [Algebra.smul_def,show algebraMap K E = σ from rfl,mul_comm] using hc

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem geometric_fiber_bound (π : Y ⟶ Sp k) [IsProjective π]
    (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1)
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] [IsProjective (f ≫ π)]
    {L : Y.Line} (ha : L.IsAmple)
    (y : Y.pt Ω) (hgen : y.support = genericPoint Y)
    {r : ℕ} (a : Fin r → X.pt Ω) (hi : Function.Injective a)
    (he : ∀ i, f.pt (a i) = y) :
    (r : ℤ) * degree L ≤ degree (f.lineMap L) := by
  have hg (i) : (a i).support = genericPoint X := by
    have h := congrArg Scheme.pt.support (he i)
    rw [Scheme.pt.support_pt,hgen,← f.genericPoint_map] at h
    exact (IntegralFibers.incomparable f (genericPoint_specializes _) h.symm).symm
  let b i := (a i).evalFn (hg i)
  have hb : Function.Injective b := by
    intro i j e
    apply hi
    exact (Scheme.pt.map_evalFn (a i) (hg i)).symm.trans
      ((congrArg X.ptFn.map e).trans (Scheme.pt.map_evalFn (a j) (hg j)))
  have hc (i) : (b i).comp f.mapFn = y.evalFn hgen := by
    apply Y.ptFn_map_injective
    rw [← Scheme.pt.map_map,← f.pt_ptFn,← Scheme.pt.pt_map]
    unfold b
    rw [Scheme.pt.map_evalFn,Scheme.pt.map_evalFn,he]
  obtain ⟨v,hv⟩ := independent_of_embeddings f.mapFn (y.evalFn hgen) b hb hc
  exact curve_projection π hx hy f ha v hv

end DML.Ramification
