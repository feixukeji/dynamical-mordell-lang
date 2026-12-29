import RuledSurfaceReduction
import SmoothProjectiveSurfaceDML
import PlaneUniformityDML
import NegativeSectionAffineComplement
import FibrationSmallBranch
import FibrationSmallBranchNumeric
import WanderingMultiplicity
import WanderingMultiplicityNumeric
import HorizontalPositive
import PCFNegativeBranch
import GeneratedPCFNegativeDML
import GeneratedNegativeNumericDML
import GeneratedNegativeRulingDML
import NegativeRulingNumericField
import NegativePrimeRulingDML
import NonPCFAutoDegree
import RuledP1NonPCF
import RelativeAmpleGap
import RelativeTwistClass
import RuledGenericSquare
import DML.Surface

/-! # §11 A Negative Section and the Proof of the Surface Theorem (`NegativeSectionDML`) -/
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace DML.NegativeSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open Filter IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Extension DML.Numeric DML.Picard DML.Product DML.ProjectivePlane
open DML.Ruled DML.Surface DML.PCF
attribute [local instance] Line.integral_source


/-- **§11 (`NegativeSectionAffineComplement`)**: `(closure {x} ∪ p⁻¹{y})ᶜ` is affine open in `X`. -/
theorem negative_section_affine_complement_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    {x : X} (hx : x ∈ NegativePrime X) {y : source K} (hy : IsClosed {y}) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X) = (closure {x} ∪ (⇑p) ⁻¹' {y})ᶜ :=
  DML.ProjectivePlane.negative_section_affine_complement π dim p hp e he hx hy
/-- **§11 (`HorizontalPositive` & `PCFNegativeBranch`)**: horizontal prime curves distinct from the negative secti -/
theorem wandering_positive_self_intersection {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (hneg : weight (primeLine x) x < 0)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)
    (hdeg : 1 < coverDegree f) (hpcf : LinePCF g) :
    (∀ z : X, Order.height z = 1 → p z = genericPoint B → z ≠ x → 0 < weight (primeLine z) z) ∧
    (∀ z ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] z) → 0 < weight (primeLine z) z) := by
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  refine ⟨fun z hz hpx hne => ?_, fun z hz hi => ?_⟩
  · obtain ⟨N, m, hL⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx hr e he (primeLine z)
    exact horizontal_distinct_positive π ρ w p hp dim s hs hx hr hneg hz hpx hne hL
  · exact pcf_negative_wandering_positive π dim ρ w p hp s hs hx hr hneg e he f hf g hc hdeg hpcf hz hi
/-- **§11 (`prop:mult`, polarized form)**: when `exceptionalPoints g = ∅`, `exceptionalPoints f = ∅` and every wan -/
theorem wandering_multiplicity_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H ^ d))
    (p : X ⟶ B) [IsProper p] (g : B ⟶ B) [IsFinite g]
    (hc : f ≫ p = p ≫ g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1)
    (hn : exceptionalPoints g = ∅) :
    exceptionalPoints f = ∅ ∧
    ∀ x : X, Order.height x = 1 → Function.Injective (fun k : ℕ => (⇑f)^[k] x) →
      ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
        (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ) ^ k) :=
  ⟨fibration_no_exceptional f p g hc hirr hdim hn,
   fun _ hx hi => fibration_wandering_multiplicity π dim f hf ha hd hp p g hc hirr hdim hn hx hi⟩
/-- **§11 (`prop:mult`, numerical polarization form)**. -/
theorem wandering_multiplicity_bound_numeric {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : numClass (f.lineMap H) = (d : ℝ) • numClass H)
    (hr : coverDegree f ≤ d ^ 2)
    (p : X ⟶ B) [IsProper p] (g : B ⟶ B) [IsFinite g]
    (hc : f ≫ p = p ≫ g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1)
    (hn : exceptionalPoints g = ∅)
    {x : X} (hx : Order.height x = 1) (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) :
    ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
      (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ) ^ k) := by
  apply wandering_multiplicity_numeric π dim f hf ha hd hp hx hi _ hr
  rw [fibration_no_exceptional f p g hc hirr hdim hn]
  exact disjoint_empty _
/-- **§11 (Small-branch reduction, polarized form)**. -/
theorem negative_section_small_branch_polarized {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (hneg : weight (primeLine x) x < 0)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)
    (hdeg : 1 < coverDegree f) (hpcf : LinePCF g) (hn : exceptionalPoints g = ∅)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ d)) :
    ¬ FieldDML π f hf → SmallBranch f d ∧ ¬ GrowingPrimeChain π f H := by
  have := IsProjective.isProper p
  intro bad
  have hb : SmallBranch f d :=
    pcf_negative_ruling_branch π dim ρ w p hp s hs hx hr hneg e he f hf g hc hdeg hpcf ha hd hpol hn bad
  refine ⟨hb, ?_⟩
  obtain ⟨y, hy, hi, hself, M, hm, hsmall⟩ := hb
  rintro ⟨u, hu, hinj, hstep, hlow, hgrow⟩
  exact exclude_prime_chain dim f hf ha hd hpol hy hi hself hm hsmall u hu hinj hstep hlow hgrow
/-- **§11 (Small-branch reduction, numerical polarization form)**. -/
theorem negative_section_small_branch_numeric {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (hneg : weight (primeLine x) x < 0)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)
    (hdeg : 1 < coverDegree f) (hpcf : LinePCF g) (hn : exceptionalPoints g = ∅)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hnum : numClass (f.lineMap H) = (d : ℝ) • numClass H)
    (hrdeg : coverDegree f ≤ d ^ 2) :
    ¬ FieldDML π f hf → SmallBranch f d ∧ ¬ GrowingPrimeChain π f H := by
  have := IsProjective.isProper p
  intro bad
  have hpos : ∀ z ∈ primes f, hull f (f z) = univ → 0 < weight (primeLine z) z :=
    fun z hz hfull =>
      pcf_negative_wandering_positive π dim ρ w p hp s hs hx hr hneg e he f hf g hc hdeg hpcf hz
        (wandering π dim f z hz.1 hfull)
  have hb : SmallBranch f d :=
    fibration_positive_branch_numeric π dim f hf ha hd hnum hrdeg p g hc
      (fun y _ => inferInstance) (fun y _ => fibre_dimension π dim ρ w p hp y) hn bad hpos
  exact ⟨hb, small_branch_no_chain_numeric π dim f hf ha hd hnum hb⟩


/-- **§11 Unconditional negative-section invariants and chain exclusion over any algebraically closed char-0 field -/
theorem negative_section_ample_gap_and_no_chain {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (_hs : s ≫ p = 𝟙 B)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (_hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hdeg : 1 < coverDegree f)
    {z : X} (hz : z ∈ NegativePrime X) :
    ¬ (0 < degree (canonical ρ)) ∧
    (∃ (d : ℕ) (H : X.Line), 1 < d ∧ H.IsAmple ∧
      ((f.lineMap H) ^ 2 / H ^ 3).IsAmple ∧
      numClass (f.lineMap H) = (d : ℝ) • numClass H ∧
      (0 ≤ degree (canonical ρ) →
        ∃ (b : B ⟶ B) (_ : IsFinite b) (_ : IsDominant b),
          b ≫ ρ = ρ ∧ f ≫ p = p ≫ b ∧ coverDegree b = d ∧
          LinePCF b ∧ exceptionalPoints b = ∅ ∧
          (¬ FieldDML π f hf → SmallBranch f d ∧ ¬ GrowingPrimeChain π f H))) := by
  obtain ⟨⟨s0, hs0ci, hs0, hs0z⟩, _, _, _, b, hbfin, hbdom, hb, hc, d, hd, hdf, hdb, _, htwist⟩ :=
    ruled_negative_section_invariants π dim ρ w p hp e he f hf hdeg hz
  have := hbfin; have := hbdom
  have hnotpos : ¬ (0 < degree (canonical ρ)) := fun hpos => by
    have hle := (ruled_positive_genus_no_expanding_base ρ w hpos b hb).1
    rw [hdb] at hle; omega
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
  have hgap : ((f.lineMap H) ^ 2 / H ^ 3).IsAmple :=
    relative_ample_gap ρ w p f b hc hb hd hdb htwist hH
  have hnum : numClass (f.lineMap H) = (d : ℝ) • numClass H :=
    relative_twist_numClass π ρ w p f htwist hH
  refine ⟨hnotpos, d, H, hd, hH, hgap, hnum, fun hcan => ?_⟩
  have hpcf : LinePCF b := nonnegative_canonical_curve_pcf ρ w b hb hcan
  have hn : exceptionalPoints b = ∅ :=
    nonnegative_canonical_no_exceptional ρ w b hb hcan (hdb ▸ hd)
  have : IsClosedImmersion s0 := hs0ci
  obtain ⟨hx, hsr⟩ := section_prime_data ρ w s0
  have hneg : weight (primeLine (s0 (genericPoint B))) (s0 (genericPoint B)) < 0 := by
    rw [hs0z]; exact hz.2
  have hsml := negative_section_small_branch_numeric π dim ρ w p hp s0 hs0 hx hsr hneg e he
    f hf b hc hdeg hpcf hn hH hd hnum (by rw [hdf])
  exact ⟨b, hbfin, hbdom, hb, hc, hdb, hpcf, hn, hsml⟩
/-- **§11 Unconditional invariants and chain exclusion for `B = ℙ¹` with a negative prime curve over any algebraic -/
theorem negative_section_p1_no_chain {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hdeg : 1 < coverDegree f)
    {z : X} (hz : z ∈ NegativePrime X) :
    ∃ (b : source K ⟶ source K) (_ : IsFinite b) (_ : IsDominant b) (d : ℕ),
      1 < d ∧ b ≫ lineBase K = lineBase K ∧ f ≫ p = p ≫ b ∧
      coverDegree b = d ∧ coverDegree f = d ^ 2 ∧
      (∀ L : X.Line, (f.lineMap L).Isomorphic (L ^ d)) ∧
      (exceptionalPoints b = ∅ → ∀ H : X.Line, H.IsAmple → ¬ FieldDML π f hf → ¬ GrowingPrimeChain π f H) := by
  obtain ⟨b, hbdom, hbfin, hb, hc, d, hd, hdb, hpol⟩ :=
    negative_prime_p1_polarized π dim p hp e he f hf hdeg hz
  have := hbfin; have := hbdom
  obtain ⟨⟨s0, hs0ci, hs0, hs0z⟩, _, _, _, b', hb'fin, hb'dom, hb', hc', d', _, hdf, hdb', _, _⟩ :=
    ruled_negative_section_invariants π dim (lineBase K) (Line.source_smooth K) p hp e he
      f hf hdeg hz
  have := hb'fin; have := hb'dom
  have hbb' : b = b' := by
    have hpb : p ≫ b = p ≫ b' := hc.symm.trans hc'
    have hs_pb : s0 ≫ (p ≫ b) = s0 ≫ (p ≫ b') := by rw [hpb]
    simpa only [← Category.assoc, hs0, Category.id_comp] using hs_pb
  subst hbb'
  have hdd' : d = d' := hdb.symm.trans hdb'
  subst hdd'
  refine ⟨b, hbfin, hbdom, d, hd, hb, hc, hdb, hdb ▸ hdf, hpol, fun hn H hH bad => ?_⟩
  by_cases hpcf : LinePCF b
  · have hpolH : (f.lineMap H).Isomorphic (H ^ d) := hpol H
    have : IsClosedImmersion s0 := hs0ci
    obtain ⟨hx, hsr⟩ := section_prime_data (lineBase K) (Line.source_smooth K) s0
    have hneg : weight (primeLine (s0 (genericPoint (source K)))) (s0 (genericPoint (source K))) < 0 := by
      rw [hs0z]; exact hz.2
    exact (negative_section_small_branch_polarized π dim (lineBase K) (Line.source_smooth K)
      p hp s0 hs0 hx hsr hneg e he f hf b hc hdeg hpcf hn hH hd hpolH bad).2
  · exact ruled_p1_nonpcf_no_chain π dim p hp s hs e he f hf b hb hc hd hdb (hdb ▸ hdf) hpcf hH
/-- A finite flat endomorphism `F : X ⟶ X` with `(⇑F) ⁻¹' {x} = {x}` satisfies `(⇑F) ⁻¹' (closure {x}) = closure { -/
private theorem preimage_closure_eq_of_flat {X : Scheme.{0}} (F : X ⟶ X) [Flat F]
    {x : X} (hpre : (⇑F) ⁻¹' {x} = {x}) :
    (⇑F) ⁻¹' (closure {x}) = closure {x} := by
  have hfx : F x = x := by
    have h : x ∈ (⇑F) ⁻¹' {x} := by rw [hpre]; exact mem_singleton x
    exact h
  refine Subset.antisymm (fun u hu => ?_) ?_
  · have h1 : x ⤳ F u := specializes_iff_mem_closure.mpr hu
    obtain ⟨y, hyu, hyF⟩ := Flat.generalizingMap F h1
    have hyx : y = x := by
      have h : y ∈ (⇑F) ⁻¹' {x} := hyF
      rw [hpre] at h
      exact h
    exact specializes_iff_mem_closure.mp (hyx ▸ hyu)
  · intro u hu
    have hsub : F '' closure {x} ⊆ closure {x} :=
      (image_closure_subset_closure_image F.continuous).trans (by rw [Set.image_singleton, hfx])
    exact hsub ⟨u, hu, rfl⟩
/-- Pullback of a 1-dimensional reduced closed subscheme `ι : Csub ⟶ X` along `eL : Sp L ⟶ Sp K` has Krull dimensi -/
private theorem curve_dml_of_invariant_closed {K L : Type} [Field K] [Field L]
    {X Csub : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (ι : Csub ⟶ X) [IsClosedImmersion ι] [IsReduced Csub] (hdimC : topologicalKrullDim Csub ≤ 1)
    (F : X ⟶ X) (hF : F ≫ π = π) (hmap : MapsTo F (range (⇑ι)) (range (⇑ι)))
    (eL : Sp L ⟶ Sp K) (x0 : (pullback π eL : Scheme.{0}))
    (T : Set (pullback π eL : Scheme.{0})) (hT : IsClosed T)
    (hmem : (pullback.fst π eL) x0 ∈ range (⇑ι)) :
    Visits (Extension.baseMap π F hF eL) x0 T := by
  classical
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let j := pullback.fst π eL
  let q := pullback.snd π eL
  let g := Extension.baseMap π F hF eL
  have hjg : g ≫ j = j ≫ F := (Extension.square π F hF eL).w.symm
  have hsq : IsPullback (pullback.fst ι j) (pullback.snd ι j) ι j := IsPullback.of_hasPullback ι j
  have : IsClosedImmersion (pullback.snd ι j) := MorphismProperty.of_isPullback hsq inferInstance
  have hsqC : IsPullback (pullback.fst ι j) (pullback.snd ι j ≫ q) (ι ≫ π) eL := by
    have hw0 : pullback.fst ι j ≫ (ι ≫ π) = (pullback.snd ι j ≫ q) ≫ eL := by
      calc pullback.fst ι j ≫ ι ≫ π = (pullback.fst ι j ≫ ι) ≫ π := (Category.assoc _ _ _).symm
        _ = (pullback.snd ι j ≫ j) ≫ π := by rw [hsq.w]
        _ = pullback.snd ι j ≫ (q ≫ eL) := by rw [Category.assoc, pullback.condition]
        _ = (pullback.snd ι j ≫ q) ≫ eL := (Category.assoc _ _ _).symm
    have hp1 (t : PullbackCone (ι ≫ π) eL) :
        t.fst ≫ ι = pullback.lift (t.fst ≫ ι) t.snd
          (by simpa only [Category.assoc] using t.condition) ≫ j := by
      dsimp only [j]; rw [pullback.lift_fst]
    let c1 (t : PullbackCone (ι ≫ π) eL) : PullbackCone ι j :=
      PullbackCone.mk t.fst
        (pullback.lift (t.fst ≫ ι) t.snd (by simpa only [Category.assoc] using t.condition))
        (hp1 t)
    let liftC (t : PullbackCone (ι ≫ π) eL) : t.pt ⟶ (pullback ι j : Scheme.{0}) :=
      hsq.isLimit.lift (c1 t)
    have hfac1 (t : PullbackCone (ι ≫ π) eL) : liftC t ≫ pullback.fst ι j = t.fst :=
      hsq.isLimit.fac (c1 t) .left
    have hfac2 (t : PullbackCone (ι ≫ π) eL) :
        liftC t ≫ pullback.snd ι j =
        pullback.lift (t.fst ≫ ι) t.snd (by simpa only [Category.assoc] using t.condition) :=
      hsq.isLimit.fac (c1 t) .right
    refine ⟨⟨hw0⟩, ⟨PullbackCone.IsLimit.mk hw0 liftC hfac1
      (fun t => by dsimp only [q]; rw [← Category.assoc, hfac2 t, pullback.lift_snd])
      (fun t m hm1 hm2 => by
        have hm2' : m ≫ pullback.snd ι j =
            pullback.lift (t.fst ≫ ι) t.snd (by simpa only [Category.assoc] using t.condition) :=
          pullback.hom_ext
            (by dsimp only [j]; rw [pullback.lift_fst]
                calc (m ≫ pullback.snd ι j) ≫ pullback.fst π eL
                    = m ≫ (pullback.fst ι j ≫ ι) := by rw [Category.assoc, hsq.w]
                  _ = t.fst ≫ ι := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι) hm1))
            (by dsimp only [q] at hm2; rw [pullback.lift_snd]; exact hm2)
        exact PullbackCone.IsLimit.hom_ext hsq.isLimit
          (hm1.trans (hfac1 t).symm)
          (hm2'.trans (hfac2 t).symm))⟩⟩
  have hdim_pb : topologicalKrullDim (pullback ι j : Scheme.{0}) ≤ 1 :=
    (DML.Extension.dimension (ι ≫ π) eL (pullback.fst ι j) (pullback.snd ι j ≫ q) hsqC).le.trans hdimC
  have hrange_snd : range (⇑(pullback.snd ι j)) = j ⁻¹' (range (⇑ι)) := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      change j (pullback.snd ι j u) ∈ range (⇑ι)
      rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
      exact ⟨pullback.fst ι j u, rfl⟩
    · rintro ⟨c, hc⟩
      obtain ⟨u, _, hu2⟩ := Scheme.Pullback.exists_preimage_pullback (f := ι) (g := j) c w hc
      exact ⟨u, hu2⟩
  set E0 := (pullback π eL : Scheme.{0}).residueField x0
  let v0 : Sp E0 ⟶ (pullback π eL : Scheme.{0}) := (pullback π eL).fromSpecResidueField x0
  let z0 : Sp E0 := Classical.ofNonempty
  have hv0_x : v0 z0 = x0 := (pullback π eL).fromSpecResidueField_apply x0 z0
  have hsub_pt : range (⇑v0) ⊆ range (⇑(pullback.snd ι j)) := by
    rw [hrange_snd]
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w z0, Set.mem_preimage, hv0_x]
    exact hmem
  let v : Sp E0 ⟶ (pullback ι j : Scheme.{0}) :=
    (IsClosedImmersion.exists_lift_of_reduced v0 (pullback.snd ι j) hsub_pt).choose
  have hv : v ≫ pullback.snd ι j = v0 :=
    (IsClosedImmersion.exists_lift_of_reduced v0 (pullback.snd ι j) hsub_pt).choose_spec
  have hF_sub : range (⇑(ι ≫ F)) ⊆ range (⇑ι) := by
    rintro _ ⟨u, rfl⟩; exact hmap ⟨u, rfl⟩
  let FC : Csub ⟶ Csub := (IsClosedImmersion.exists_lift_of_reduced (ι ≫ F) ι hF_sub).choose
  have hFC : FC ≫ ι = ι ≫ F := (IsClosedImmersion.exists_lift_of_reduced (ι ≫ F) ι hF_sub).choose_spec
  let gC : (pullback ι j : Scheme.{0}) ⟶ (pullback ι j : Scheme.{0}) :=
    pullback.lift (pullback.fst ι j ≫ FC) (pullback.snd ι j ≫ g) (by
      calc (pullback.fst ι j ≫ FC) ≫ ι = pullback.fst ι j ≫ ι ≫ F := by rw [Category.assoc, hFC]
        _ = (pullback.fst ι j ≫ ι) ≫ F := (Category.assoc _ _ _).symm
        _ = (pullback.snd ι j ≫ j) ≫ F := by rw [hsq.w]
        _ = pullback.snd ι j ≫ j ≫ F := Category.assoc _ _ _
        _ = pullback.snd ι j ≫ g ≫ j := by rw [hjg]
        _ = (pullback.snd ι j ≫ g) ≫ j := (Category.assoc _ _ _).symm)
  have hgC_snd : gC ≫ pullback.snd ι j = pullback.snd ι j ≫ g := pullback.lift_snd ..
  have : AlgebraicGeometry.IsNoetherian (pullback ι j : Scheme.{0}) := ⟨⟩
  have hvisC : Visits gC (v z0) ((⇑(pullback.snd ι j)) ⁻¹' T) :=
    DML.curve_dml hdim_pb gC.continuous (v z0) (hT.preimage (pullback.snd ι j).continuous)
  have hvz : pullback.snd ι j (v z0) = x0 := by
    rw [← Scheme.Hom.comp_apply, hv, hv0_x]
  rw [← hvz]
  exact (lift_visits (pullback.snd ι j) hgC_snd (v z0) T).mp hvisC
/-- Over an algebraically closed field `K`, `B.fromSpecResidueField y` is a closed immersion. -/
private theorem fibre_closed_immersion {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {B : Scheme.{0}} (ρ : B ⟶ Sp K) [IsProjective ρ] {y : B} (hy : IsClosed {y}) :
    IsClosedImmersion (B.fromSpecResidueField y) := by
  have := IsProjective.isProper ρ
  let iy : Sp K ⟶ B := pointOfClosedPoint ρ y hy
  have hiy : iy ≫ ρ = 𝟙 (Sp K) := pointOfClosedPoint_comp ρ y hy
  have : IsClosedImmersion iy := isClosedImmersion_of_comp_eq_id ρ iy hiy
  let d : Sp (B.residueField y) ⟶ Sp K := Spec.map (residueFieldIsoBase ρ y hy).inv
  have : IsIso d := inferInstanceAs (IsIso (Spec.map (residueFieldIsoBase ρ y hy).inv))
  have : IsClosedImmersion d := inferInstance
  have hcomp : d ≫ iy = B.fromSpecResidueField y := by
    dsimp only [d, iy, pointOfClosedPoint]
    change (Spec.map (residueFieldIsoBase ρ y hy).inv ≫
      Spec.map (residueFieldIsoBase ρ y hy).hom) ≫ B.fromSpecResidueField y = _
    rw [← Spec.map_comp]; simp
  rw [← hcomp]
  have : IsClosedImmersion (d ≫ iy) := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  exact this
set_option maxHeartbeats 400000 in
/-- **§11 Unconditional boundary gluing theorem (`main.tex` lines 2005–2011)**: if `F = morphismIterate f n` (`n > -/
theorem negative_section_totally_invariant_fiber_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {n : ℕ} (hn : 0 < n) {x : X} (hx : x ∈ NegativePrime X) {y : B} (hy : IsClosed {y})
    (hpre : (⇑(morphismIterate f n)) ⁻¹' {x} = {x})
    (hpre_fib : (⇑(morphismIterate f n)) ⁻¹' ((⇑p) ⁻¹' {y}) = (⇑p) ⁻¹' {y})
    (hU : let Z := closure {x} ∪ (⇑p) ⁻¹' {y}
          let U : X.Opens := ⟨Zᶜ, (isClosed_closure.union (hy.preimage p.continuous)).isOpen_compl⟩
          ∀ (F_U : U.toScheme ⟶ U.toScheme) (hF_U : F_U ≫ U.ι = U.ι ≫ morphismIterate f n),
            FieldDML (U.ι ≫ π) F_U (calc
              F_U ≫ U.ι ≫ π = (F_U ≫ U.ι) ≫ π := (Category.assoc _ _ _).symm
              _ = (U.ι ≫ morphismIterate f n) ≫ π := congrArg (· ≫ π) hF_U
              _ = U.ι ≫ (morphismIterate f n ≫ π) := Category.assoc _ _ _
              _ = U.ι ≫ π := by rw [iterate_over f π hf n])) :
    FieldDML π f hf := by
  classical
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsProjective.isProper p
  have hflat_f : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  have hflat_fn : Flat (morphismIterate f n) := (finite_flat_iterate f n).2
  set Z : Set X := closure {x} ∪ (⇑p) ⁻¹' {y}
  have hZ : IsClosed Z := isClosed_closure.union (hy.preimage p.continuous)
  set U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  set F : X ⟶ X := morphismIterate f n
  have hF_over : F ≫ π = π := iterate_over f π hf n
  have hpreS : (⇑F) ⁻¹' (closure {x}) = closure {x} := preimage_closure_eq_of_flat F hpre
  have hmapS : MapsTo F (closure {x}) (closure {x}) := fun u hu => by
    have h : u ∈ (⇑F) ⁻¹' (closure {x}) := by rw [hpreS]; exact hu
    exact h
  have hmapF : MapsTo F ((⇑p) ⁻¹' {y}) ((⇑p) ⁻¹' {y}) := fun u hu => by
    have h : u ∈ (⇑F) ⁻¹' ((⇑p) ⁻¹' {y}) := by rw [hpre_fib]; exact hu
    exact h
  have hmapU : MapsTo F (U : Set X) (U : Set X) := by
    intro u hu
    change F u ∉ Z
    rintro (hS | hFy)
    · have h1 : u ∈ (⇑F) ⁻¹' (closure {x}) := hS
      rw [hpreS] at h1; exact hu (Or.inl h1)
    · have h1 : u ∈ (⇑F) ⁻¹' ((⇑p) ⁻¹' {y}) := hFy
      rw [hpre_fib] at h1; exact hu (Or.inr h1)
  have hF_sub : range (⇑(U.ι ≫ F)) ⊆ range (⇑U.ι) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    exact hmapU u.property
  set F_U : U.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (U.ι ≫ F) hF_sub
  have hF_U : F_U ≫ U.ι = U.ι ≫ F := IsOpenImmersion.lift_fac U.ι (U.ι ≫ F) hF_sub
  have hF_U_over : F_U ≫ U.ι ≫ π = U.ι ≫ π :=
    calc F_U ≫ U.ι ≫ π = (F_U ≫ U.ι) ≫ π := (Category.assoc _ _ _).symm
      _ = (U.ι ≫ F) ≫ π := by rw [hF_U]
      _ = U.ι ≫ F ≫ π := Category.assoc _ _ _
      _ = U.ι ≫ π := by rw [hF_over]
  have hDML_U : FieldDML (U.ι ≫ π) F_U hF_U_over := hU F_U hF_U
  have hDML_F : FieldDML π F hF_over := by
    apply FieldDML.of_extension
    intro L _ eL x0 T hT
    set j := pullback.fst π eL
    set q := pullback.snd π eL
    set g := Extension.baseMap π F hF_over eL
    by_cases hxU : j x0 ∈ (U : Set X)
    · set E0 := (pullback π eL : Scheme.{0}).residueField x0
      set v_src : Sp E0 ⟶ (pullback π eL : Scheme.{0}) := (pullback π eL).fromSpecResidueField x0
      let z : Sp E0 := Classical.ofNonempty
      have hv_x : v_src z = x0 := (pullback π eL).fromSpecResidueField_apply x0 z
      have hsub_U : range (⇑(v_src ≫ j)) ⊆ range (⇑U.ι) := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨w0, rfl⟩
        rw [Subsingleton.elim w0 z]
        change j (v_src z) ∈ (U : Set X)
        rw [hv_x]; exact hxU
      set P0 : Sp E0 ⟶ U.toScheme := IsOpenImmersion.lift U.ι (v_src ≫ j) hsub_U
      have hP0 : P0 ≫ U.ι = v_src ≫ j := IsOpenImmersion.lift_fac U.ι (v_src ≫ j) hsub_U
      set eU : Sp E0 ⟶ Sp K := P0 ≫ U.ι ≫ π
      set gU0 := Extension.baseMap (U.ι ≫ π) F_U hF_U_over eU
      have hSchU0 : SchemeDML gU0 :=
        FieldDML.scheme_change (IsPullback.of_hasPullback (U.ι ≫ π) eU)
          (Extension.over (U.ι ≫ π) F_U hF_U_over eU)
          (Extension.square (U.ι ≫ π) F_U hF_U_over eU).w.symm hDML_U
      set rU : (pullback (U.ι ≫ π) eU : Scheme.{0}) ⟶ (pullback π eL : Scheme.{0}) :=
        pullback.lift (pullback.fst (U.ι ≫ π) eU ≫ U.ι)
          (pullback.snd (U.ι ≫ π) eU ≫ v_src ≫ q) (by
            calc pullback.fst (U.ι ≫ π) eU ≫ U.ι ≫ π
                = pullback.fst (U.ι ≫ π) eU ≫ (U.ι ≫ π) := rfl
              _ = pullback.snd (U.ι ≫ π) eU ≫ (P0 ≫ U.ι ≫ π) := pullback.condition
              _ = pullback.snd (U.ι ≫ π) eU ≫ ((P0 ≫ U.ι) ≫ π) := by rw [Category.assoc]
              _ = pullback.snd (U.ι ≫ π) eU ≫ ((v_src ≫ j) ≫ π) := by rw [hP0]
              _ = pullback.snd (U.ι ≫ π) eU ≫ v_src ≫ (j ≫ π) := by simp only [Category.assoc]
              _ = pullback.snd (U.ι ≫ π) eU ≫ v_src ≫ q ≫ eL := by rw [pullback.condition])
      have hgU_r : gU0 ≫ rU = rU ≫ g := by
        apply pullback.hom_ext
        · calc gU0 ≫ rU ≫ pullback.fst π eL
              = gU0 ≫ (pullback.fst (U.ι ≫ π) eU ≫ U.ι) := by rw [pullback.lift_fst]
            _ = (gU0 ≫ pullback.fst (U.ι ≫ π) eU) ≫ U.ι := (Category.assoc _ _ _).symm
            _ = (pullback.fst (U.ι ≫ π) eU ≫ F_U) ≫ U.ι := by
                  rw [(Extension.square (U.ι ≫ π) F_U hF_U_over eU).w.symm]
            _ = pullback.fst (U.ι ≫ π) eU ≫ U.ι ≫ F := by rw [Category.assoc, hF_U]
            _ = (rU ≫ pullback.fst π eL) ≫ F := by rw [← Category.assoc, pullback.lift_fst]
            _ = rU ≫ (pullback.fst π eL ≫ F) := Category.assoc _ _ _
            _ = rU ≫ g ≫ pullback.fst π eL := by rw [(Extension.square π F hF_over eL).w.symm]
        · calc gU0 ≫ rU ≫ pullback.snd π eL
              = gU0 ≫ (pullback.snd (U.ι ≫ π) eU ≫ v_src ≫ q) := by rw [pullback.lift_snd]
            _ = (gU0 ≫ pullback.snd (U.ι ≫ π) eU) ≫ v_src ≫ q := (Category.assoc _ _ _).symm
            _ = (pullback.snd (U.ι ≫ π) eU ≫ 𝟙 _) ≫ v_src ≫ q := by rw [Extension.over, Category.comp_id]
            _ = pullback.snd (U.ι ≫ π) eU ≫ v_src ≫ q := by rw [Category.comp_id]
            _ = rU ≫ pullback.snd π eL := (pullback.lift_snd ..).symm
            _ = rU ≫ g ≫ pullback.snd π eL := by dsimp only [g]; rw [Extension.over]
      set wU : Sp E0 ⟶ (pullback (U.ι ≫ π) eU : Scheme.{0}) :=
        pullback.lift P0 (𝟙 (Sp E0)) (by rw [Category.id_comp])
      have hwU_r : wU ≫ rU = v_src := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hP0]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.id_comp]
      have hvis : Visits gU0 (wU z) ((⇑rU) ⁻¹' T) :=
        hSchU0 (wU z) _ (hT.preimage rU.continuous)
      have hwUz : rU (wU z) = x0 := by rw [← Scheme.Hom.comp_apply, hwU_r, hv_x]
      rw [← hwUz]
      exact (lift_visits rU hgU_r (wU z) T).mp hvis
    · have hxZ : j x0 ∈ Z := Classical.not_not.mp hxU
      rcases hxZ with hxS | hxFy
      · have hmapS' : MapsTo F (range (⇑(DML.Ramification.incl x))) (range (⇑(DML.Ramification.incl x))) := by
          rw [DML.Ramification.locus_range]; exact hmapS
        exact curve_dml_of_invariant_closed π (DML.Ramification.incl x)
          (DML.Ramification.locus_dim x hx.1).le F hF_over hmapS' eL x0 T hT
          (by rw [DML.Ramification.locus_range]; exact hxS)
      · have hci_y : IsClosedImmersion (B.fromSpecResidueField y) := fibre_closed_immersion ρ hy
        have hci_fib : IsClosedImmersion (p.fiberι y) :=
          MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField y)).flip hci_y
        have hdim_fib : topologicalKrullDim (p.fiber y) ≤ 1 :=
          (fibre_dimension π dim ρ w p hp y).le
        have hmapF' : MapsTo F (range (⇑(p.fiberι y))) (range (⇑(p.fiberι y))) := by
          rw [p.range_fiberι y]; exact hmapF
        exact curve_dml_of_invariant_closed π (p.fiberι y) hdim_fib F hF_over hmapF' eL x0 T hT
          (by rw [p.range_fiberι y]; exact hxFy)
  have hDML_scheme : ∀ (L : Type) [Field L] (eL : Sp L ⟶ Sp K),
      SchemeDML (Extension.baseMap π f hf eL) := by
    intro L _ eL
    have h1 : SchemeDML (Extension.baseMap π F hF_over eL) :=
      FieldDML.scheme_change (IsPullback.of_hasPullback π eL) (Extension.over π F hF_over eL)
        (Extension.square π F hF_over eL).w.symm hDML_F
    rw [baseMap_iterate π f hf eL n] at h1
    exact schemeDML_of_iterate (Extension.baseMap π f hf eL) hn h1
  exact (DML.field_iff_all_changes (π := π) (f := f) (hf := hf)).mpr hDML_scheme
section FinitelyGenerated
variable {K : Type} [Field K] [CharZero K]

/-- **§11 Unconditional `SchemeDML` over any finitely generated char-0 field `K` (`0 ≤ deg K_B`)**: if `π : X ⟶ Sp -/
theorem negative_section_nonneg_canonical_fg_dml
    (fg : (⊤ : IntermediateField ℚ K).FG)
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f)
    (ρ : B ⟶ Sp (AlgebraicClosure K)) [IsProjective ρ] (w : SmoothN ρ 1)
    (hcan : 0 ≤ degree (canonical ρ))
    (p : geom π ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (ho : p ≫ ρ = geomπ π)
    (s : B ⟶ geom π) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0) :
    SchemeDML f ∧
    ∀ (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
      SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K L))) :=
  ⟨generated_negative_ruling_numeric_scheme_dml fg π dim f hf hdeg ρ w hcan p ho s hs e he hneg,
   fun _ _ _ _ =>
     generated_negative_ruling_numeric_algebraic_dml fg π dim f hf hdeg ρ w hcan p ho s hs e he hneg⟩
/-- **§11 Unconditional `SchemeDML` over any finitely generated char-0 field `K` (`B = ℙ¹`, `exceptionalPoints b = -/
theorem negative_section_p1_no_exceptional_fg_dml
    (fg : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ d))
    (p : geom π ⟶ source (AlgebraicClosure K)) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (b : source (AlgebraicClosure K) ⟶ source (AlgebraicClosure K)) [IsFinite b] [IsDominant b]
    (ho : p ≫ lineBase (AlgebraicClosure K) = geomπ π)
    (hb : b ≫ lineBase (AlgebraicClosure K) = lineBase (AlgebraicClosure K))
    (hc : Extension.baseMap π f hf (geomBase K) ≫ p = p ≫ b)
    (s : source (AlgebraicClosure K) ⟶ geom π) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p ((source (AlgebraicClosure K)).fromSpecStalk (genericPoint (source (AlgebraicClosure K)))) : Scheme) ≅
      ProjectiveLine (Sp (source (AlgebraicClosure K)).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ =
      pullback.snd p ((source (AlgebraicClosure K)).fromSpecStalk (genericPoint (source (AlgebraicClosure K)))))
    (hneg : weight (primeLine (s (genericPoint (source (AlgebraicClosure K)))))
      (s (genericPoint (source (AlgebraicClosure K)))) < 0)
    (hn : exceptionalPoints b = ∅) :
    SchemeDML f ∧
    ∀ (F : Type) [Field F] [Algebra K F] [Algebra.IsAlgebraic K F],
      SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) := by
  by_cases hpcf : LinePCF b
  · exact ⟨generated_pcf_negative_scheme_dml π dim f hf ha hd hpol fg (lineBase (AlgebraicClosure K))
        (Line.source_smooth (AlgebraicClosure K)) p ho s hs e he hneg b hc hpcf hn,
      fun F _ _ _ =>
        generated_pcf_negative_algebraic_dml π dim f hf ha hd hpol fg (lineBase (AlgebraicClosure K))
          (Line.source_smooth (AlgebraicClosure K)) p ho s hs e he hneg b hc hpcf hn⟩
  · exact ⟨nonpcf_fibration_auto_scheme_dml π dim f hf ha hd hpol p b ho hb hc hpcf fg,
      fun F _ _ _ =>
        nonpcf_fibration_auto_algebraic_dml π dim f hf ha hd hpol p b ho hb hc hpcf fg⟩
end FinitelyGenerated


/-- External input (`main.tex` §11, genus-0 curve classification): smooth projective curves with `degree (canonica -/
def NegativeCanonicalIsP1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (B : Scheme.{0}) [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (_ : SmoothN ρ 1), degree (canonical ρ) < 0 →
    ∃ eB : B ≅ source K, eB.hom ≫ lineBase K = ρ
/-- External input (`main.tex` §11, lines 2005–2011, Xie's affine plane theorem on `X \ (S ∪ F_y)`). -/
def NegativeSectionAffineComplementDML : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (_dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (_ : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (_hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (_hf : f ≫ π = π) (_hdeg : 1 < coverDegree f)
    {n : ℕ} (_hn : 0 < n) {x : X} (_hx : x ∈ NegativePrime X) {y : B} (_hy : IsClosed {y})
    (_hpre : (⇑(morphismIterate f n)) ⁻¹' {x} = {x})
    (_hpre_fib : (⇑(morphismIterate f n)) ⁻¹' ((⇑p) ⁻¹' {y}) = (⇑p) ⁻¹' {y}),
    let Z := closure {x} ∪ (⇑p) ⁻¹' {y}
    let U : X.Opens := ⟨Zᶜ, (isClosed_closure.union (_hy.preimage p.continuous)).isOpen_compl⟩
    ∀ (F_U : U.toScheme ⟶ U.toScheme) (hF_U : F_U ≫ U.ι = U.ι ≫ morphismIterate f n),
      FieldDML (U.ι ≫ π) F_U (calc
        F_U ≫ U.ι ≫ π = (F_U ≫ U.ι) ≫ π := (Category.assoc _ _ _).symm
        _ = (U.ι ≫ morphismIterate f n) ≫ π := congrArg (· ≫ π) hF_U
        _ = U.ι ≫ (morphismIterate f n ≫ π) := Category.assoc _ _ _
        _ = U.ι ≫ π := by rw [iterate_over f π _hf n])
/-- External input (`main.tex` §7 & §11, arbitrary-transcendence arithmetic descent). -/
def AmpleGapNoChainFieldDML : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (_dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (_ha : H.IsAmple)
    (_hgap : ((f.lineMap H) ^ 2 / H ^ 3).IsAmple)
    (_hno : ¬ GrowingPrimeChain π f H),
    FieldDML π f hf
/-- **§11 Complete DML theorem for `ℙ¹`-bundles over `ℙ¹` with a negative prime curve** (does NOT require `Negativ -/
theorem negative_section_p1_ruled_dml
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (hF : ∀ i : Sp K ⟶ source K, i ≫ lineBase K = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hdeg : 1 < coverDegree f)
    {z : X} (hz : z ∈ NegativePrime X) :
    FieldDML π f hf := by
  have := IsProjective.isProper p
  by_cases hpcf : IsPCF f
  · exact DML.PCF.pcf_surface_fieldDML π dim f hf hpcf
  · by_contra bad
    obtain ⟨b, hbfin, hbdom, d, hd, hb, hc, _, _, _, hno⟩ :=
      negative_section_p1_no_chain π dim p hp s hs e he f hf hdeg hz
    have := hbfin; have := hbdom
    by_cases hex : (exceptionalPoints b).Nonempty
    · obtain ⟨y, hycl, a, ha, hya, hu_uniq⟩ := hex
      have : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
        rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
      set Fa : X ⟶ X := morphismIterate f a
      set ba : source K ⟶ source K := morphismIterate b a
      have : IsFinite Fa := (finite_flat_iterate f a).1
      have : IsDominant Fa := iterate_dominant f a
      have hfix_f : (⇑f) z = z :=
        (negative_prime_total_invariant_on_ruling π dim (lineBase K) (Line.source_smooth K)
          p hp e he f hf hz).1
      have hfix_a : Fa z = z := (iterate_apply f a z).trans (Function.iterate_fixed hfix_f a)
      have hpre_a : (⇑Fa) ⁻¹' {z} = {z} := by
        have h1 : ({z} : Set X) = {Fa z} := by rw [hfix_a]
        exact (congrArg ((⇑Fa) ⁻¹' ·) h1).trans
          (DML.Numeric.negative_prime_unique π dim Fa (iterate_over f π hf a) hz.1 hz.2)
      have hby : ba y = y := (iterate_apply b a y).trans hya
      have hba_pre : (⇑ba) ⁻¹' {y} = {y} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hu => hu_uniq u ((iterate_apply b a u).symm.trans hu), fun hu => hu ▸ hby⟩
      have hpre_fib : (⇑Fa) ⁻¹' ((⇑p) ⁻¹' {y}) = (⇑p) ⁻¹' {y} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        have hcomm_a : Fa ≫ p = p ≫ ba := iterate_compatible p hc a
        have hpt : p (Fa u) = ba (p u) := by
          have h := congrArg (fun φ : X ⟶ source K => φ u) hcomm_a
          simpa only [Scheme.Hom.comp_apply] using h
        rw [hpt]
        have hiff : ba (p u) = y ↔ p u = y := by
          have h1 := Set.ext_iff.mp hba_pre (p u)
          simpa only [Set.mem_preimage, Set.mem_singleton_iff] using h1
        exact hiff
      exact bad (negative_section_totally_invariant_fiber_dml π dim (lineBase K) (Line.source_smooth K)
        p hp f hf ha hz hycl hpre_a hpre_fib (fun F_U hF_U =>
          hAff K π dim (lineBase K) (Line.source_smooth K) p hp f hf hdeg ha hz hycl
            hpre_a hpre_fib F_U hF_U))
    · rw [Set.not_nonempty_iff_eq_empty] at hex
      obtain ⟨_, _, H, _, hH, hgap, _, _⟩ :=
        negative_section_ample_gap_and_no_chain π dim (lineBase K) (Line.source_smooth K)
          p hp s hs e he hF f hf hdeg hz
      exact bad (hGapField K X π dim f hf H hH hgap (hno hex H hH bad))
/-- **§11 Unified DML theorem for ruled surfaces over any algebraically closed char-0 field `K`**. -/
theorem ruled_surface_expanding_dml
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hdeg : 1 < coverDegree f) :
    FieldDML π f hf := by
  by_cases hneg : ∃ z : X, z ∈ NegativePrime X
  · obtain ⟨z, hz⟩ := hneg
    by_cases hpcf : IsPCF f
    · exact DML.PCF.pcf_surface_fieldDML π dim f hf hpcf
    · by_contra bad
      by_cases hcan : 0 ≤ degree (canonical ρ)
      · obtain ⟨_, _, H, _, hH, hgap, _, hno_fn⟩ :=
          negative_section_ample_gap_and_no_chain π dim ρ w p hp s hs e he hF f hf hdeg hz
        obtain ⟨_, _, _, _, _, _, _, _, hno⟩ := hno_fn hcan
        exact bad (hGapField K X π dim f hf H hH hgap (hno bad).2)
      · obtain ⟨_, _, _, _, b, hbfin, hbdom, hb, _, d, hd, _, hdb, _, _⟩ :=
          ruled_negative_section_invariants π dim ρ w p hp e he f hf hdeg hz
        have := hbfin; have := hbdom
        have hlt : degree (canonical ρ) < 0 := by
          have hnotpos : ¬ (0 < degree (canonical ρ)) := fun hpos => by
            have hle := (ruled_positive_genus_no_expanding_base ρ w hpos b hb).1
            rw [hdb] at hle; omega
          omega
        obtain ⟨eB, heB⟩ := hNegP1 K B ρ w hlt
        let p' : X ⟶ source K := p ≫ eB.hom
        have hp' : p' ≫ lineBase K = π := by dsimp [p']; rw [Category.assoc, heB, hp]
        have : IsProjective p' := inferInstance
        have : Smooth p' := inferInstance
        have : GeometricallyIntegral p' := by
          constructor; intro L _ a Z j q sq
          have hw_comb : j ≫ p = q ≫ a ≫ eB.inv := calc
            j ≫ p = j ≫ (p' ≫ eB.inv) := by
              dsimp [p']; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            _ = (j ≫ p') ≫ eB.inv := (Category.assoc _ _ _).symm
            _ = (q ≫ a) ≫ eB.inv := by rw [sq.w]
            _ = q ≫ a ≫ eB.inv := Category.assoc _ _ _
          have hc (t : PullbackCone p (a ≫ eB.inv)) : t.fst ≫ p' = t.snd ≫ a := calc
            t.fst ≫ p' = (t.fst ≫ p) ≫ eB.hom := by dsimp [p']; rw [Category.assoc]
            _ = (t.snd ≫ (a ≫ eB.inv)) ≫ eB.hom := by rw [t.condition]
            _ = t.snd ≫ (a ≫ (eB.inv ≫ eB.hom)) := by simp only [Category.assoc]
            _ = t.snd ≫ a := by rw [Iso.inv_hom_id, Category.comp_id]
          let hlift (t : PullbackCone p (a ≫ eB.inv)) : t.pt ⟶ Z :=
            sq.isLimit.lift (PullbackCone.mk t.fst t.snd (hc t))
          have hfac_j (t : PullbackCone p (a ≫ eB.inv)) : hlift t ≫ j = t.fst :=
            sq.isLimit.fac (PullbackCone.mk t.fst t.snd (hc t)) .left
          have hfac_q (t : PullbackCone p (a ≫ eB.inv)) : hlift t ≫ q = t.snd :=
            sq.isLimit.fac (PullbackCone.mk t.fst t.snd (hc t)) .right
          have hsq_comb : IsPullback j q p (a ≫ eB.inv) :=
            ⟨⟨hw_comb⟩,
             ⟨PullbackCone.IsLimit.mk hw_comb hlift hfac_j hfac_q
               (fun t m hm1 hm2 => PullbackCone.IsLimit.hom_ext sq.isLimit
                 (hm1.trans (hfac_j t).symm)
                 (hm2.trans (hfac_q t).symm))⟩⟩
          let ePb : Z ≅ (pullback p (a ≫ eB.inv) : Scheme) := hsq_comb.isoPullback
          have : Nonempty (pullback p (a ≫ eB.inv) : Scheme) := ⟨Classical.ofNonempty⟩
          have : Nonempty Z := ⟨ePb.inv (Classical.ofNonempty)⟩
          have : AlgebraicGeometry.IsIntegral (pullback p (a ≫ eB.inv) : Scheme) :=
            GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback p (a ≫ eB.inv))
          exact isIntegral_of_isOpenImmersion ePb.hom
        have hsqB : IsPullback (𝟙 X) p' p eB.inv :=
          IsPullback.of_horiz_isIso ⟨by dsimp [p']; rw [Category.id_comp, Category.assoc,
            Iso.hom_inv_id, Category.comp_id]⟩
        have : IsDominant eB.inv := ⟨eB.inv.surjective.denseRange⟩
        obtain ⟨e', he'⟩ := ruled_generic_change_square p eB.inv (𝟙 X) p' hsqB e he
        let s' : source K ⟶ X := eB.inv ≫ s
        have : IsClosedImmersion s' := inferInstance
        have hs' : s' ≫ p' = 𝟙 (source K) := by
          dsimp [s', p']
          rw [Category.assoc, ← Category.assoc s p eB.hom, hs, Category.id_comp, Iso.inv_hom_id]
        have hF' : ∀ i : Sp K ⟶ source K, i ≫ lineBase K = 𝟙 _ →
            ∃ ei : (pullback p' i : Scheme) ≅ source K, ei.hom ≫ lineBase K = pullback.snd p' i := by
          intro i hi
          obtain ⟨ei, hei⟩ := hF (i ≫ eB.inv) (by rw [Category.assoc, ← heB, Iso.inv_hom_id_assoc, hi])
          have hw : pullback.fst p' i ≫ p = pullback.snd p' i ≫ i ≫ eB.inv := calc
            pullback.fst p' i ≫ p = pullback.fst p' i ≫ (p' ≫ eB.inv) := by
              dsimp [p']; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            _ = (pullback.fst p' i ≫ p') ≫ eB.inv := (Category.assoc _ _ _).symm
            _ = (pullback.snd p' i ≫ i) ≫ eB.inv := by rw [pullback.condition]
            _ = pullback.snd p' i ≫ i ≫ eB.inv := Category.assoc _ _ _
          have hpb_eq : IsPullback (pullback.fst p' i) (pullback.snd p' i) p (i ≫ eB.inv) :=
            ⟨⟨hw⟩,
             ⟨PullbackCone.IsLimit.mk hw
               (fun t => pullback.lift t.fst t.snd (calc
                 t.fst ≫ p' = (t.fst ≫ p) ≫ eB.hom := by dsimp [p']; rw [Category.assoc]
                 _ = (t.snd ≫ (i ≫ eB.inv)) ≫ eB.hom := by rw [t.condition]
                 _ = t.snd ≫ (i ≫ (eB.inv ≫ eB.hom)) := by simp only [Category.assoc]
                 _ = t.snd ≫ i := by rw [Iso.inv_hom_id, Category.comp_id]))
               (fun t => pullback.lift_fst ..)
               (fun t => pullback.lift_snd ..)
               (fun t m hm1 hm2 => pullback.hom_ext
                 (hm1.trans (pullback.lift_fst ..).symm)
                 (hm2.trans (pullback.lift_snd ..).symm))⟩⟩
          let isoI : (pullback p' i : Scheme) ≅ (pullback p (i ≫ eB.inv) : Scheme) :=
            hpb_eq.isoPullback
          refine ⟨isoI ≪≫ ei, ?_⟩
          change (isoI.hom ≫ ei.hom) ≫ lineBase K = pullback.snd p' i
          rw [Category.assoc, hei]
          exact hpb_eq.isoPullback_hom_snd
        exact bad (negative_section_p1_ruled_dml hAff hGapField π dim p' hp' s' hs' e' he' hF'
          f hf hdeg hz)
  · push Not at hneg
    have hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z := fun z hz => by
      by_contra hlt
      exact hneg z ⟨hz, not_le.mp hlt⟩
    exact ruled_no_negative_dml hAutFin hP1Prod hEllLift π dim ρ w p hp s hs e he hF
      hself f hf hdeg
/-- **Full `MinimalSurfaceExpandingDML` assembled from the exact remaining external inputs**: combines `ruled_surf -/
theorem minimalSurfaceExpandingDML_of_inputs
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML) :
    MinimalSurfaceExpandingDML :=
  ⟨fun _ _ _ _ _ _ _ _ π _ _ _ dim ρ _ w p _ _ _ hp s _ hs e he hF f _ _ hf _ =>
    ruled_surface_expanding_dml hAutFin hP1Prod hEllLift hNegP1 hAff hGapField
      π dim ρ w p hp s hs e he hF f hf (by assumption),
   fun _ _ _ _ f _ _ hf _ =>
    (plane_dml_of_eigen_and_affine hEigen hAffPlane f hf).1⟩
/-- **Theorem 1.4 (`th:surface`, surjective form)**. -/
theorem smooth_projective_surface_surjective_dml_of_inputs
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    FieldDML π f hf ∧ SchemeDML f := by
  have hmin := minimalSurfaceExpandingDML_of_inputs hAutFin hP1Prod hEllLift hNegP1 hAff hGapField
    hEigen hAffPlane
  have hF := smooth_projective_surface_surjective_fieldDML hCast hEM hmin π dim f hf hsurj
  exact ⟨hF, FieldDML.to_scheme π f hf hF⟩
/-- **Theorem 1.4 (`th:surface`, general form)**. -/
theorem smooth_projective_surface_dml_of_inputs
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf ∧ SchemeDML f :=
  smooth_projective_surface_dml hCast hEM
    (minimalSurfaceExpandingDML_of_inputs hAutFin hP1Prod hEllLift hNegP1 hAff hGapField
      hEigen hAffPlane)
    π dim f hf
/-- **Corollary `cor:pcfall` (unconditional)**. -/
theorem pcf_all_surfaces_unconditional {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ SchemeDML f :=
  pcf_all_surfaces_cor π dim f hf
end DML.NegativeSection
