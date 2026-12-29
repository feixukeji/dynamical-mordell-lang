module

public import VisitCurve
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Marked
public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! Produce a smooth projective curve with a common open chart containing
infinitely many of the lifted visits. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K]

theorem compact_curve {C : Scheme.{0}} (π : C ⟶ Sp K)
    [IsQuasiProjective π] [GeometricallyIntegral π] (hd : topologicalKrullDim C = 1) :
    ∃ (U : C.Opens) (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (j : U.toScheme ⟶ Y),
      (U : Set C).Nonempty ∧ IsProjective ρ ∧ GeometricallyIntegral ρ ∧
      SmoothOfRelativeDimension 1 ρ ∧ IsOpenImmersion j ∧ IsDominant j ∧
      j ≫ ρ = U.ι ≫ π := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have : LocallyOfFinitePresentation π := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  let U := π.smoothLocus
  obtain ⟨x,hx⟩ := π.dense_smoothLocus_of_perfectField.nonempty
  have : Nonempty U.toScheme := ⟨⟨x,hx⟩⟩
  have sm : Smooth (U.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq U.ι π]
    exact top_unique fun y _ => y.property
  have := IsQuasiProjective.of_isImmersion U.ι
  have := Resolution.assemblyStep
  obtain ⟨M,proj⟩ := Resolution.compactify _ sm
  have : IsDominant M.j := ⟨M.dense⟩
  have := Smooth.isReduced M.π
  have := qp_noetherian M.π
  have geom : GeometricallyIntegral M.π := by
    apply geom_integral_of_dominant _ M.j
    rw [M.over]
    exact geom_integral_of_open π U.ι
  have := GeometricallyIntegral.isIntegral_of_subsingleton M.π
  refine ⟨U,M.Y,M.π,M.j,⟨x,hx⟩,proj,geom,?_,inferInstance,inferInstance,M.over⟩
  let z : U.toScheme := ⟨x,hx⟩
  have hsm : π.SmoothAt (U.ι z) := ⟨π.fpAt _, Scheme.Hom.mem_smoothLocus.mp hx⟩
  have hr : (U.ι ≫ π).rdim z = 1 := by
    rw [(U.ι.smoothAt z).rdim_comp hsm,U.ι.rdim_of_etale,zero_add]
    exact_mod_cast (hsm.rdim_eq_of_irreducible.trans hd)
  rw [← M.over,Scheme.Hom.rdim_comp,M.j.rdim_of_etale,zero_add] at hr
  refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance,fun w => ?_⟩
  rw [← hr]
  exact_mod_cast (M.π.rdim_eq_dim w).trans (M.π.rdim_eq_dim _).symm

theorem Candidate.visit_model (c : Candidate K) (u : sectionsOf c.π) (z : Sp K)
    (hx : u.val z = c.x) (i : ℕ) :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (down : Y → c.X),
      IsProjective ρ ∧ GeometricallyIntegral ρ ∧ SmoothOfRelativeDimension 1 ρ ∧
      ∃ᶠ n in atTop, ∃ s : sectionsOf ρ, down (s.val z) = (⇑c.f)^[n] c.x ∧
        (⇑c.f)^[n] c.x ∈ (c.chain.layer i).carrier := by
  classical
  obtain ⟨C,k,hk,hr,hC,hqp,hg,hd,hl⟩ := c.visit_curve u z hx i
  obtain ⟨U,Y,ρ,j,hn,hp,hgeo,hsm,hj,hdom,hover⟩ := compact_curve (k ≫ c.π) hd
  have : Nonempty U.toScheme := hn.to_subtype
  let down : Y → c.X := fun w => k (U.ι (Function.invFun j w))
  refine ⟨Y,ρ,down,hp,hgeo,hsm,?_⟩
  let A := c.chain.layer i
  have hnot : ¬ Often c.f c.x (k '' (U : Set C)ᶜ) := by
    intro h
    have sub := A.minimal.small _ (k.isClosedMap _ U.isOpen.isClosed_compl)
      ((image_subset_range _ _).trans hr.le) h
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,he⟩ := sub (hr.le (mem_range_self x))
    exact hy ((k.injective he).symm ▸ hx)
  apply (A.minimal.hits.and_eventually (not_frequently.mp hnot)).mono
  rintro n ⟨hvisit,hout⟩
  obtain ⟨s,hs⟩ := hl n hvisit
  have hsU : range s.val ⊆ range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z]
    exact by_contra fun h => hout ⟨s.val z,h,hs⟩
  let t := IsOpenImmersion.lift U.ι s.val hsU
  have ht : t ≫ U.ι = s.val := IsOpenImmersion.lift_fac _ _ _
  have hbase : (t ≫ j) ≫ ρ = 𝟙 _ := by
    rw [Category.assoc,hover,← Category.assoc,ht,s.property]
  refine ⟨⟨t ≫ j,hbase⟩,?_,hvisit⟩
  change k (U.ι (Function.invFun j ((t ≫ j) z))) = _
  rw [Scheme.Hom.comp_apply, Function.leftInverse_invFun j.injective (t z),
    ← Scheme.Hom.comp_apply t U.ι, ht,hs]

/-- On every layer over a rational starting point, infinitely many
actual visits lift to pairwise distinct rational points of a smooth
projective curve. The marks can be taken from those very visits. -/
theorem Candidate.marked_model (c : Candidate K) (u : sectionsOf c.π) (z : Sp K)
    (hx : u.val z = c.x) (i : ℕ) :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (down : Y → c.X),
      IsProjective ρ ∧ GeometricallyIntegral ρ ∧ SmoothOfRelativeDimension 1 ρ ∧
      ∃ (τ : ℕ → ℕ) (s : ℕ → sectionsOf ρ) (N : ℕ),
      StrictMono τ ∧ Function.Injective (fun n => (s n).val z) ∧
      (∀ n, down ((s n).val z) = (⇑c.f)^[τ n] c.x ∧
        (⇑c.f)^[τ n] c.x ∈ (c.chain.layer i).carrier) ∧
      let D := Set.range (fun j : Fin N => (s j.val).val z)
      IsClosed D ∧ D ≠ Set.univ ∧ GeomLogGeneral ρ D := by
  obtain ⟨Y,ρ,down,hp,hg,hs,hh⟩ := c.visit_model u z hx i
  obtain ⟨τ,ht,hl⟩ := Nat.exists_strictMono_subsequence
    (P := fun m => ∃ s : sectionsOf ρ, down (s.val z) = (⇑c.f)^[m] c.x ∧
      (⇑c.f)^[m] c.x ∈ (c.chain.layer i).carrier) (fun n => frequently_atTop.mp hh (n+1))
  choose s he using hl
  have inj : Function.Injective (fun n => (s n).val z) := by
    intro a b h
    exact ht.injective (c.distinct ((he a).1.symm.trans ((congrArg down h).trans (he b).1)))
  obtain ⟨N,hN⟩ := Marked.mark_visits ρ
  exact ⟨Y,ρ,down,hp,hg,hs,τ,s,N,ht,inj,he,hN s z inj⟩

/-- Over a finitely generated field the unmarked curve cannot be of
general type, by the same arithmetic input applied to its rational points. -/
theorem not_general_of_visits (hK : (⊤ : IntermediateField ℚ K).FG)
    {Y : Scheme.{0}} (ρ : Y ⟶ Sp K) [IsProjective ρ] [GeometricallyIntegral ρ]
    [SmoothOfRelativeDimension 1 ρ] (s : ℕ → sectionsOf ρ) (z : Sp K)
    (hinj : Function.Injective (fun n => (s n).val z)) : ¬ GeomLogGeneral ρ ∅ := by
  intro hg
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
  have e := (exceptional_valid ρ isClosed_empty (Set.empty_ne_univ (α := Y))).props hg
  have hf := (Lang.curve_finite ρ e.closed e.ne_univ).1
  have he := (integralFiniteness hK ρ ∅ isClosed_empty Set.empty_ne_univ hg
    (IntermediateField.fg_top K K)).1 rfl
  apply Set.infinite_range_of_injective hinj
  apply (hf.union (he.image (fun a => a z))).subset
  rintro _ ⟨n,rfl⟩
  by_cases h : (s n).val z ∈ exceptional ρ ∅
  · exact Or.inl h
  · refine Or.inr ⟨(s n).val,⟨?_,?_⟩,rfl⟩
    · rw [(s n).property]
      exact (Sp.map_id (A := K)).symm
    · rintro _ ⟨w,rfl⟩
      rw [Subsingleton.elim w z]
      exact h

end DML
