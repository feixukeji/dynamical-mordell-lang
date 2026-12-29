import CurveRamificationOrder

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry

private theorem infinite_curve {T : Type} [TopologicalSpace T] [IrreducibleSpace T]
    [JacobsonSpace T] (hd : topologicalKrullDim T = 1) : Infinite T := by
  classical
  by_contra hn
  have : Finite T := not_infinite_iff_finite.mp hn
  have hs := subsingleton_image_closure_of_finite_of_isPreirreducible
    (f := id) (S := (univ : Set T)) isClosed_univ.isLocallyClosed
    (IrreducibleSpace.isIrreducible_univ T).isPreirreducible continuous_id
    (by intro s hs; simp_all) (by simp)
  have : Subsingleton T := ⟨fun x y => hs (by simp) (by simp)⟩
  have hh := topologicalKrullDim_zero_of_discreteTopology T
  rw [hd] at hh
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hh

theorem closed_of_finite_image {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (hx : IsClosed {f x}) : IsClosed {x} := by
  apply isClosed_of_closure_subset
  intro z hz
  have hz' : x ⤳ z := specializes_iff_mem_closure.mpr hz
  have he : f x = f z := by
    have hh := hz'.map f.continuous
    exact (mem_singleton_iff.mp (hx.closure_eq ▸
      (specializes_iff_mem_closure.mp hh))).symm
  exact mem_singleton_iff.mpr (IntegralFibers.incomparable f hz' he).symm

set_option backward.isDefEq.respectTransparency false in
theorem fibration_fibre_surjective {X B : Scheme.{0}} (p : X ⟶ B)
    [IsProper p] (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g]
    (he : f ≫ p = p ≫ g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1)
    (y : B) (hy : IsClosed {y}) (hgy : IsClosed {g y}) :
    (⇑f) '' ((⇑p) ⁻¹' {y}) = (⇑p) ⁻¹' {g y} := by
  classical
  let D := (⇑p) ⁻¹' {y}
  let A := (⇑f) '' D
  let v := p.fiberι (g y)
  have hsub : A ⊆ (⇑p) ⁻¹' {g y} := by
    rintro _ ⟨z,hz,rfl⟩
    change p (f z) = g y
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply, show p z = y from hz]
  have hA : IsClosed A := f.isClosedMap _ (hy.preimage p.continuous)
  have hv : range v = (⇑p) ⁻¹' {g y} := p.range_fiberι _
  have : IrreducibleSpace (p.fiber y) := hirr y hy
  have : IrreducibleSpace (p.fiber (g y)) := hirr _ hgy
  have proper_fib (u : B) : IsProper (p.fiberToSpecResidueField u) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField u))
      (inferInstance : IsProper p)
  have (u : B) : LocallyOfFiniteType (p.fiberToSpecResidueField u) := by
    have := proper_fib u
    infer_instance
  have (u : B) : JacobsonSpace (p.fiber u) :=
    LocallyOfFiniteType.jacobsonSpace (p.fiberToSpecResidueField u)
  have : IsNoetherian (p.fiber (g y)) := by
    have := proper_fib (g y)
    exact OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (p.fiberToSpecResidueField (g y))
  let V : Set (p.fiber (g y)) := (⇑v) ⁻¹' A
  have hV : IsClosed V := hA.preimage v.continuous
  have hVA : (⇑v) '' V = A := by
    apply Set.Subset.antisymm (image_preimage_subset ..)
    intro x hx
    obtain ⟨z,hz⟩ := hv.ge (hsub hx)
    exact ⟨z,show v z ∈ A from hz.symm ▸ hx,hz⟩
  have hVall : V = univ := by
    by_contra hn
    have hVfin := (finite_closed_curve (hdim _ hgy) hV hn).1
    have hAfin : A.Finite := hVA ▸ hVfin.image _
    have hDfin : D.Finite := (f.finite_preimage hAfin).subset (fun z hz => ⟨z,hz,rfl⟩)
    let e := p.fiberHomeo y
    let _ : Finite ↥D := hDfin.to_subtype
    have : Finite (p.fiber y) := Finite.of_injective e e.injective
    have := infinite_curve (hdim y hy)
    exact not_finite (p.fiber y)
  apply Set.Subset.antisymm hsub
  intro x hx
  obtain ⟨z,hz⟩ := hv.ge hx
  have hz' : z ∈ V := hVall.ge (mem_univ _)
  exact hz ▸ hz'

theorem fibration_closed_lift {X B : Scheme.{0}} (p : X ⟶ B)
    [IsProper p] (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g]
    (he : f ≫ p = p ≫ g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1)
    (x : X) (hx : IsClosed {x}) (y : B) (hy : g y = p (f x)) :
    ∃ z : X, p z = y ∧ f z = f x := by
  have hfx := image_closed f hx
  have hpf : IsClosed {p (f x)} := by simpa using p.isClosedMap _ hfx
  have hgy : IsClosed {g y} := hy.symm ▸ hpf
  have hyc := closed_of_finite_image g y hgy
  have hh : f x ∈ (⇑p) ⁻¹' {g y} := hy.symm
  rw [← fibration_fibre_surjective p f g he hirr hdim y hyc hgy] at hh
  obtain ⟨z,hz,hzx⟩ := hh
  exact ⟨z,hz,hzx⟩

private theorem finite_iter {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] (n : ℕ) :
    IsFinite (morphismIterate f n) := by
  induction n with
  | zero => change IsFinite (𝟙 _); infer_instance
  | succ n ih =>
    have := ih
    change IsFinite (morphismIterate f n ≫ f)
    infer_instance

theorem fibration_exceptional {X B : Scheme.{0}} (p : X ⟶ B)
    [IsProper p] (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g]
    (he : f ≫ p = p ≫ g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1) :
    ∀ x ∈ exceptionalPoints f, p x ∈ exceptionalPoints g := by
  intro x hx
  obtain ⟨hc,n,hn,hfix,hu⟩ := hx
  have := finite_iter f n
  have := finite_iter g n
  have he' := iterate_compatible p he n
  have hcl : IsClosed {p x} := by simpa using p.isClosedMap _ hc
  have hfix' : (⇑(morphismIterate g n)) (p x) = p x := by
    rw [← Scheme.Hom.comp_apply, ← he', Scheme.Hom.comp_apply, iterate_apply, hfix]
  refine ⟨hcl,n,hn,(iterate_apply g n (p x)).symm.trans hfix',?_⟩
  intro y hy
  have hy' : morphismIterate g n y = p (morphismIterate f n x) := by
    rw [iterate_apply, iterate_apply, hfix, hy]
  obtain ⟨z,hz,hzx⟩ := fibration_closed_lift p (morphismIterate f n) (morphismIterate g n)
    he' hirr hdim x hc y hy'
  have hz' : z = x := hu z ((iterate_apply f n z).symm.trans
    (hzx.trans ((iterate_apply f n x).trans hfix)))
  exact hz.symm.trans (congrArg p hz')

theorem etale_curve_no_exceptional {K : Type} [Field K] [IsAlgClosed K]
    {B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B] (π : B ⟶ Sp K)
    [IsProjective π] (g : B ⟶ B) [IsFinite g] [IsDominant g] [Etale g]
    (_hg : g ≫ π = π) (hd : 1 < coverDegree g) : exceptionalPoints g = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hc,n,hn,hfix,hu⟩ := hx
  have : Flat g := inferInstance
  have := (finite_flat_iterate g n).1
  have := (finite_flat_iterate g n).2
  have := iterate_dominant g n
  have etiter (k : ℕ) : Etale (morphismIterate g k) := by
    induction k with
    | zero => change Etale (𝟙 _); infer_instance
    | succ k ih =>
      have := ih
      change Etale (morphismIterate g k ≫ g)
      infer_instance
  have := etiter n
  have hsing : (⇑(morphismIterate g n)) ⁻¹' {morphismIterate g n x} = {x} := by
    ext y
    rw [iterate_apply, hfix]
    exact ⟨fun h => hu y ((iterate_apply g n y).symm.trans h),fun h => by
      rw [mem_singleton_iff.mp h]
      change morphismIterate g n x = x
      rw [iterate_apply, hfix]⟩
  have hcx : IsClosed {morphismIterate g n x} := by rw [iterate_apply, hfix]; exact hc
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hh := singleton_length π (morphismIterate g n) x hcx hsing
  rw [length_etale ((morphismIterate g n).etaleAt x), degree_iterate g n] at hh
  have : coverDegree g ^ n = 1 := by exact_mod_cast hh.symm
  have := one_lt_pow₀ hd hn.ne'
  omega

theorem etale_fibration_no_exceptional {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B] (π : B ⟶ Sp K)
    [IsProjective π] (p : X ⟶ B) [IsProper p] (f : X ⟶ X) [IsFinite f]
    (g : B ⟶ B) [IsFinite g] [IsDominant g] [Etale g]
    (he : f ≫ p = p ≫ g) (hg : g ≫ π = π) (hd : 1 < coverDegree g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1) :
    exceptionalPoints f = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hh := fibration_exceptional p f g he hirr hdim x hx
  rw [etale_curve_no_exceptional π g hg hd] at hh
  exact hh

end DML.Ramification
