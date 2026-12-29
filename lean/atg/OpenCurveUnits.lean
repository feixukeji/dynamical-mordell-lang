module

public import CurveUnits
public import SingularMarks

/-! Pull units on an arbitrary integral curve through a singular
projective compactification and a resolution of its boundary. -/
@[expose] public noncomputable section
namespace DML.LogCurve
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {C X : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]

theorem from_open [AlgebraicGeometry.IsIntegral X] (j : C ⟶ X)
    [IsOpenImmersion j] [IsDominant j] (x : C) (a : X.Fn)
    (ha : j.mapFn a ∈ C.fnLocal x) : a ∈ X.fnLocal (j x) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := (j.bijective_mapOs x).surjective u
  refine ⟨v,j.mapFn.injective ?_⟩
  rw [j.mapFn_toFn,hv,hu]

theorem open_dependence [CharZero k]
    (π : C ⟶ Sp k) (dense : DenseSections π)
    (ρ : X ⟶ Sp k) [IsProjective ρ] [GeometricallyIntegral ρ]
    (hd : topologicalKrullDim X = 1) (j : C ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (hj : j ≫ ρ = π) (hn : ¬ GeomLogGeneral ρ (range j)ᶜ)
    {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → C.Fn) (hu : ∀ i, u i ≠ 0)
    (reg : ∀ i x, u i ∈ C.fnLocal x ∧ (u i)⁻¹ ∈ C.fnLocal x)
    (a : ι → k) (ha : ∀ i, a i ≠ 0) (rel : ∑ i, π.spFn (a i) * u i = 0) :
    ∃ i l, i ≠ l ∧ ∃ r : k, u i = π.spFn r * u l := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
  have := IsProjective.isProper ρ
  let D := (range j)ᶜ
  have hc : IsClosed D := j.isOpenMap.isOpen_range.isClosed_compl
  have he : D ≠ univ := fun e => e.ge (mem_univ (j (genericPoint C))) (mem_range_self _)
  obtain ⟨Y,f,hf⟩ := exists_resolves ρ hc he
  have := hf.integral
  have := hf.projective
  have := hf.proper_comp
  have := hf.proper
  have := hf.birat.isDominant
  have := hf.birat.surjective
  have dim : topologicalKrullDim Y = 1 := by
    obtain ⟨V,g,ho,hdom,ho',hdm'⟩ := hf.birat
    have : Nonempty V := g.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion g
    exact (dim_open (f ≫ ρ) g).symm.trans ((dim_open ρ (g ≫ f)).trans hd)
  have hne : f ⁻¹' D ≠ univ := fun h => he (eq_univ_of_univ_subset fun x _ => by
    obtain ⟨y,rfl⟩ := f.surjective x
    exact h.ge (mem_univ y))
  have nb := mt ((exceptional_valid ρ hc he).big_iff hf).mp hn
  have dn := dense_birat (dense_forward dense j hj) hf.birat
  choose v hv using fun i => (Birat.of_isOpenImmersion j).bijective_mapFn.surjective (u i)
  have nz (i) : f.mapFn (v i) ≠ 0 := (map_ne_zero _).mpr fun e =>
    hu i (by rw [← hv,e,map_zero])
  have good (i : ι) (y : Y) (hy : y ∉ f ⁻¹' D) :
      f.mapFn (v i) ∈ Y.fnLocal y ∧ (f.mapFn (v i))⁻¹ ∈ Y.fnLocal y := by
    obtain ⟨x,hx⟩ := not_not.mp (show f y ∉ (range j)ᶜ from hy)
    rw [← map_inv₀]
    constructor
    · apply f.mapFn_mem
      rw [← hx]
      exact from_open j x _ (by rw [hv]; exact (reg i x).1)
    · apply f.mapFn_mem
      rw [← hx]
      exact from_open j x _ (by rw [map_inv₀,hv]; exact (reg i x).2)
  have hvrel : ∑ i, ρ.spFn (a i) * v i = 0 := by
    apply j.mapFn.injective
    simp only [map_sum,map_mul,← j.spFn_comp,hj,hv,map_zero,rel]
  have hfrel : ∑ i, (f ≫ ρ).spFn (a i) * f.mapFn (v i) = 0 := by
    simpa only [map_sum,map_mul,map_zero,← f.spFn_comp] using congrArg f.mapFn hvrel
  obtain ⟨i,l,hne',r,hr⟩ := dependence (f ≫ ρ) dim dn hf.snc hne nb _ nz good a ha hfrel
  rw [f.spFn_comp,← map_mul] at hr
  refine ⟨i,l,hne',r,?_⟩
  have he' := congrArg j.mapFn (f.mapFn.injective hr)
  rwa [map_mul,← j.spFn_comp,hj,hv,hv] at he'

end DML.LogCurve
