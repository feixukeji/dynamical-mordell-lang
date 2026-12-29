module

public import ExpandingDegree

/-! Exceptional points lying on a periodic prime lift to exceptional
points of its normalization. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical OAI.NumberTheory.Transcendence.MixedTate

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))

include dim hf ha hd hp

omit [IsDominant f] in
theorem exceptional_periodic_curve {y : X} (hy : Order.height y = 1) {a : ℕ} (hpos : 0 < a)
    (he : (⇑f)^[a] y = y) : (exceptionalPoints f ∩ closure {y}).Finite := by
  obtain ⟨c,g,_,_,_,hg,_,_,hexc⟩ := periodic_model (rank_two π dim) f hf ha hd hp hy hpos he
  refine (hexc.image c.map).subset ?_
  rintro z ⟨hz,hm⟩
  obtain ⟨u,rfl⟩ := (locus_range y).ge hm
  have := c.birat.isDominant
  obtain ⟨v,rfl⟩ := c.j.surjective u
  exact ⟨v,exceptional_lift f g c.map a hg hz,rfl⟩

theorem exceptional_image {y : X} (hy : Order.height y = 1)
    (hi : (exceptionalPoints f ∩ closure {y}).Infinite) (n : ℕ) :
    (⇑f)^[n] y ∈ primes f := by
  have := IsProjective.isProper π
  have h := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [h.rdim,h.rdim])
  refine ⟨(height_iterate π f y n).trans hy,?_⟩
  intro he
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl y) π
  have := IsProjective.isProper (incl y ≫ π)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (incl y ≫ π)
  have := LocallyOfFiniteType.jacobsonSpace (incl y ≫ π)
  have ho : IsOpen {x | f.EtaleAt x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => Scheme.Hom.EtaleAt.eventually hx
  have hcl := (ho.isClosed_compl.preimage (f.continuous.iterate n)).preimage (incl y).continuous
  have hne : (incl y) ⁻¹' ((⇑f)^[n] ⁻¹' {x | f.EtaleAt x}ᶜ) ≠ univ := by
    intro h'
    have hn : ¬ f.EtaleAt ((⇑f)^[n] (incl y (genericPoint (locus y)))) := h'.ge (mem_univ _)
    exact hn (by rwa [locus_generic])
  apply hi
  refine (((finite_closed_curve (locus_dim y hy) hcl hne).1).image (incl y)).subset ?_
  rintro x ⟨hx,hxy⟩
  obtain ⟨w,rfl⟩ := (locus_range y).ge hxy
  exact ⟨w,exceptional_ramified f π (expanding_degree π f hf dim ha hd hp)
    (exceptional_stable f hx n),rfl⟩

end DML.Ramification
