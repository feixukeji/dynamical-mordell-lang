module

public import LogDifferential
public import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
public import OAI.NumberTheory.Vojta.Noetherian
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume

/-! On a projective integral curve, the regular sections of a non-big
line bundle span at most one line when rational sections are dense. -/
@[expose] public noncomputable section
namespace DML.LogCurve
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k)

/-- Dimension-one specialization of the transcendence-degree calculation
in OpenAI Math, Geometry/LineBundle/Volume (Apache 2.0). -/
theorem curve_trdeg [IsProper π] (hd : topologicalKrullDim X = 1) :
    letI := π.spFn.toAlgebra
    Algebra.trdeg k X.Fn = 1 := by
  let := π.spFn.toAlgebra
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (1 : ℕ∞) = Order.height x := by
    exact_mod_cast hd.symm.trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg,eq,Scheme.pt.pt_map,π.pt_ptFn_sp,
    Sp.pt_map,Sp.toRingHom_pt,RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact_mod_cast (Cardinal.toENat_eq_natCast (n := 1)).mp (show (Algebra.trdeg k X.Fn).toENat = ↑(1 : ℕ) from h.symm)

theorem ratio_constants (L : X.Line) (z : k) : π.spFn z ∈ ratioField L := by
  obtain ⟨v,hv,he⟩ := regular_everywhere_iff.mp
    (fun x => regular_one.mpr (π.spFn_mem x z))
  refine ⟨0,1,v,?_,?_,?_,?_⟩
  · rw [pow_zero]; exact reg_one _
  · rwa [pow_zero]
  · rw [map_one]; exact one_ne_zero
  · rw [map_one,mul_one,he]

theorem ratio_regular {L : X.Line} {a b : X.Fn} (ha : ∀ x, L.Regular x a)
    (hb : ∀ x, L.Regular x b) (h : b ≠ 0) :
    a / b ∈ ratioField L := by
  obtain ⟨s,hs,he⟩ := regular_everywhere_iff.mp hb
  obtain ⟨t,ht,hf⟩ := regular_everywhere_iff.mp ha
  exact ⟨1,s,t,by rwa [pow_one],by rwa [pow_one],by rwa [he],
    by rw [he,hf,div_mul_cancel₀ _ h]⟩

def DenseSections (π : X ⟶ Sp k) :=
  Dense {z : X | ∃ s : Sp k ⟶ X, s ≫ π = 𝟙 _ ∧ z ∈ Set.range s}

variable (dense : DenseSections π)
include dense

theorem section_ratio [IsProper π] (hd : topologicalKrullDim X = 1)
    (L : X.Line) (hn : ¬ Big L) {a b : X.Fn} (ha : ∀ x, L.Regular x a)
    (hb : ∀ x, L.Regular x b) (h : b ≠ 0) :
    ∃ r : k, a / b = π.spFn r := by
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  let := π.spFn.toAlgebra
  let E : IntermediateField k X.Fn :=
    (ratioField L).toIntermediateField (ratio_constants π L)
  have he : Algebra.IsAlgebraic k E := by
    apply constants_of_relative_trdeg (curve_trdeg π hd)
    intro alg
    exact hn (big_of_isAlgebraic (eff_iff_regular.mpr ⟨b,h,hb⟩).qEff alg)
  have hr : a / b ∈ E := ratio_regular ha hb h
  have halg : IsAlgebraic k (a/b) := (isAlgebraic_algHom_iff E.val
    Subtype.val_injective (a := ⟨_,hr⟩)).mpr (he.1 _)
  obtain ⟨r,hr⟩ := regular_of_dense π dense _ halg
  exact ⟨r,hr.symm⟩

theorem regular_family [IsProper π] (hd : topologicalKrullDim X = 1)
    (L : X.Line) (hn : ¬ Big L) {ι : Type} (a : ι → X.Fn) (v : X.Fn) (hv : v ≠ 0)
    (h : ∀ i x, L.Regular x (a i * v)) :
    ∃ t : X.Fn, t ≠ 0 ∧ ∀ i, ∃ r : k, a i = π.spFn r * t := by
  by_cases h0 : ∀ i, a i = 0
  · exact ⟨1,one_ne_zero,fun i => ⟨0,by rw [h0,map_zero,zero_mul]⟩⟩
  push Not at h0
  obtain ⟨j,hj⟩ := h0
  refine ⟨a j,hj,fun i => ?_⟩
  obtain ⟨r,hr⟩ := section_ratio π dense hd L hn (h i) (h j) (mul_ne_zero hj hv)
  rw [mul_div_mul_right _ _ hv] at hr
  exact ⟨r,(div_eq_iff hj).mp hr⟩

end DML.LogCurve
