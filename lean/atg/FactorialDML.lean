import FactorialBoundary
import LogObstruction
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! The two branches of the birational argument now meet in one proof.
This applies to opens in factorial affine surfaces, without assuming
that the original endomorphism extends to the ambient affine scheme. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X : Scheme.{0}}

def FactorialChart (X : Scheme.{0}) (π : X ⟶ Sp K) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : UniqueFactorizationMonoid A)
    (g : X ⟶ Sp A) (ρ : K →+* A), IsOpenImmersion g ∧ IsDominant g ∧
    topologicalKrullDim (PrimeSpectrum A) ≤ 2 ∧ g ≫ Sp.map ρ = π

theorem ArithmeticCandidate.not_birat_of_factorial (t : ArithmeticCandidate)
    (h : FactorialChart t.r.c.X t.r.c.π) (hb : Birat t.r.c.f) : False := by
  obtain ⟨A,_,_,_,g,ρ,_,_,dim,he⟩ := h
  exact t.infinite_contractions hb
    (t.finite_on_factorial g dim ρ he _ (fun _ hz => hz.1)
      (fun _ hs hf => t.thin_contractions hf hs))

theorem birat_iterate {f : X ⟶ X} (hb : Birat f) (n : ℕ) : Birat (morphismIterate f n) := by
  induction n with
  | zero => exact Birat.id X
  | succ n ih => exact ih.comp hb

theorem normal_of_factorial (π : X ⟶ Sp K) (h : FactorialChart X π)
    (x : X) : IsIntegrallyClosed (X.Os x) := by
  obtain ⟨A,_,_,_,g,_,hg,_⟩ := h
  let y : PrimeSpectrum A := g x
  let e : (Sp A).Os (g x) ≃+* Localization.AtPrime y.asIdeal :=
    (Spec.stalkIso (.of A) y).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) := inferInstance
  exact IsIntegrallyClosed.of_equiv
    (e.symm.trans (RingEquiv.ofBijective _ (g.bijective_mapOs x)))

variable [CharZero K]

theorem factorial_open_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (chart : FactorialChart X π) (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y := by
  have := hb.isDominant
  have dim : topologicalKrullDim X ≤ 2 := by
    obtain ⟨_,_,_,_,g,_,_,_,hd,_⟩ := chart
    exact g.isEmbedding.isInducing.topologicalKrullDim_le.trans hd
  by_contra hbad
  obtain ⟨c,hx,hchart,hbir⟩ := candidate_of_normal_orbit_over π dim
    (normal_of_factorial π chart) f hf _ Y hy hbad
    (fun Z p g => FactorialChart Z p ∧ Birat g)
    (fun n _ => ⟨chart,birat_iterate hb n⟩)
  obtain ⟨a,b,he⟩ := hx ⟨u,z,rfl⟩
  let t : ArithmeticCandidate := ⟨K,fg,c,a,b,he⟩
  exact t.not_birat_of_factorial hchart hbir

theorem factorial_affine_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Algebra K A] [Algebra.FiniteType K A] (dim : ringKrullDim A ≤ 2)
    (σ : A →ₐ[K] A) (hb : Birat (Sp.map σ.toRingHom))
    (u : A →ₐ[K] K) (Y : Set (PrimeSpectrum A)) (hy : IsClosed Y) :
    Visits (PrimeSpectrum.comap σ.toRingHom) (PrimeSpectrum.comap u.toRingHom ⊥) Y := by
  let π := Sp.map (algebraMap K A)
  have : LocallyOfFiniteType π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have := IsQuasiProjective.of_affine π
  have chart : FactorialChart (Sp A) π := ⟨A,inferInstance,inferInstance,inferInstance,
    𝟙 _,algebraMap K A,inferInstance,inferInstance,
    by rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]; exact dim,Category.id_comp _⟩
  have hov : Sp.map σ.toRingHom ≫ π = π := by
    unfold π
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext σ.commutes)
  have hu : Sp.map u.toRingHom ≫ π = 𝟙 _ := by
    unfold π
    rw [← Sp.map_comp,show u.toRingHom.comp (algebraMap K A) = RingHom.id K from
      RingHom.ext u.commutes,Sp.map_id]
  exact factorial_open_dml fg π chart _ hov hb ⟨Sp.map u.toRingHom,hu⟩
    (⊥ : PrimeSpectrum K) Y hy

/-- The affine plane, in the scheme formulation of birationality.
All initial points rational over the given finitely generated field. -/
theorem birational_plane_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    (σ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    (hb : Birat (Sp.map σ.toRingHom))
    (u : MvPolynomial (Fin 2) K →ₐ[K] K)
    (Y : Set (PrimeSpectrum (MvPolynomial (Fin 2) K))) (hy : IsClosed Y) :
    Visits (PrimeSpectrum.comap σ.toRingHom) (PrimeSpectrum.comap u.toRingHom ⊥) Y := by
  apply factorial_affine_dml fg _ σ hb u Y hy
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  simp

end DML
