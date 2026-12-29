import AffineLayerPrime
import LayerCurve

noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

def SmallBoundary {K : Type} [Field K] (A : Poly K) : Prop :=
  ∃ (C : Scheme.{0}) (k : C ⟶ Sp (Poly K)), IsClosedImmersion k ∧
    Set.range k = PrimeSpectrum.zeroLocus {A} ∧ AlgebraicGeometry.IsIntegral C ∧
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (a : C ⟶ Y),
      IsProjective ρ ∧ GeometricallyIntegral ρ ∧ IsOpenImmersion a ∧ IsDominant a ∧
      a ≫ ρ = k ≫ Sp.map (algebraMap K (Poly K)) ∧ topologicalKrullDim Y = 1 ∧
      ¬ GeomLogGeneral ρ (Set.range a)ᶜ

theorem layer_boundary {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) (c : Candidate K)
    (hc : HasSectionAt c.π c.x) (j : c.X ⟶ Sp (Poly K)) [IsIso j]
    (hj : j ≫ Sp.map (algebraMap K (Poly K)) = c.π) (i : ℕ) (A : Poly K)
    (he : (⇑j) ⁻¹' PrimeSpectrum.zeroLocus {A} = (c.chain.layer i).carrier) :
    SmallBoundary A := by
  classical
  obtain ⟨u,z,hz⟩ := hc
  let t : ArithmeticCandidate := ⟨K,fg,c,u,z,hz⟩
  obtain ⟨C,k,hk,hr,hi,_,_,Y,ρ,a,hp,hgeo,ha,had,haρ,hd,hn⟩ := t.layer_curve i
  have := hk
  have hr' : range (k ≫ j) = PrimeSpectrum.zeroLocus {A} := by
    ext p
    constructor
    · rintro ⟨w,rfl⟩
      change j (k w) ∈ PrimeSpectrum.zeroLocus {A}
      have hw : k w ∈ (c.chain.layer i).carrier := hr.le (mem_range_self w)
      exact he.ge hw
    · intro hp
      obtain ⟨w,hw⟩ := j.surjective p
      have hwA : j w ∈ PrimeSpectrum.zeroLocus {A} := hw.symm ▸ hp
      have hw' : w ∈ range k := hr.ge (he.le hwA)
      obtain ⟨v,hv⟩ := hw'
      exact ⟨v,by rw [Scheme.Hom.comp_apply,hv,hw]⟩
  refine ⟨C,k ≫ j,inferInstance,hr',hi,Y,ρ,a,hp,hgeo,ha,had,?_,hd,hn⟩
  rw [haρ,Category.assoc,hj]

end DML.Plane
