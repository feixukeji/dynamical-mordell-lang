module

public import BiratSupport

/-! Keep birationality through the finite-field-of-definition and
normalization steps of the surface obstruction. The two optional
properties track projectivity and quasi-finiteness independently. -/
@[expose] public noncomputable section
namespace DML.BiratReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {P Q : Prop}

def Retains (P Q : Prop) (X : Scheme.{0}) (π : X ⟶ Sp K) (f : X ⟶ X) : Prop :=
  Birat f ∧ (P → IsProjective π) ∧ (Q → LocallyQuasiFinite f)

variable {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X}

theorem Retains.iterate (h : Retains P Q X π f) (n : ℕ) :
    Retains P Q X π (morphismIterate f n) := by
  induction n with
  | zero =>
    rw [morphismIterate]
    exact ⟨Birat.id X,h.2.1,fun _ => inferInstance⟩
  | succ n ih =>
    rw [morphismIterate]
    refine ⟨ih.1.comp h.1,h.2.1,fun hq => ?_⟩
    have := ih.2.2 hq
    have := h.2.2 hq
    infer_instance

theorem Retains.lift_finite (h : Retains P Q X π f)
    {W : Scheme.{0}} (j : W ⟶ X) [IsFinite j] [IsQuasiProjective (j ≫ π)]
    (g : W ⟶ W) (he : g ≫ j = j ≫ f) (hb : Birat g) :
    Retains P Q W (j ≫ π) g := by
  refine ⟨hb,fun hp => ?_,fun hq => ?_⟩
  · have := h.2.1 hp
    have := IsProjective.isProper π
    exact (isProjective_iff _).mpr ⟨inferInstance,inferInstance⟩
  · have := h.2.2 hq
    have : LocallyQuasiFinite (g ≫ j) := by rw [he]; infer_instance
    exact LocallyQuasiFinite.of_comp g j

variable [CharZero K]

theorem from_integral {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y)
    (hb : ¬ Visits f (u.val z) Y) :
    Retains P Q X π f → ∃ r : RationalCandidate K, Retains P Q r.c.X r.c.π r.c.f := by
  intro hr
  have := qp_noetherian π
  obtain ⟨W,_,j,_,g,_,hgj,hj,hqp,hnorm,U,hU,b,hb'⟩ := normal_return π f
  have hdense : DenseRange (fun n : ℕ => (⇑f)^[n] (u.val z)) := by
    apply denseRange_iff_closure_range.mpr
    exact of_not_not (fun he => hb (nondense_dml hdim f.continuous he hy))
  obtain ⟨n,hn⟩ := hdense.exists_mem_open U.isOpen hU
  let a := u.val ≫ morphismIterate f n
  have ha : a ≫ π = 𝟙 _ := by
    unfold a
    rw [Category.assoc,iterate_over f π hf,u.property]
  have hav : a z = (⇑f)^[n] (u.val z) :=
    (Scheme.Hom.comp_apply _ _ _).trans (iterate_apply _ _ _)
  have hsub : range a ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z,hav]
    exact hn
  let t := IsOpenImmersion.lift U.ι a hsub
  have ht : t ≫ U.ι = a := IsOpenImmersion.lift_fac ..
  let w := t ≫ b
  have hw : w ≫ j = a := by unfold w; rw [Category.assoc,hb',ht]
  have hpoint : HasSectionAt (j ≫ π) (w z) :=
    ⟨⟨w,by rw [← Category.assoc,hw,ha]⟩,z,rfl⟩
  have hbad : ¬ Visits g (w z) (j ⁻¹' Y) := by
    intro h
    have h' := (lift_visits j hgj (w z) Y).mp h
    rw [← Scheme.Hom.comp_apply w j,hw,hav] at h'
    exact hb (Visits.of_shift n h')
  have hg : g ≫ j ≫ π = j ≫ π := by rw [← Category.assoc,hgj,Category.assoc,hf]
  have bj := birat_of_finite_section j hj U hU b hb'
  have bg : Birat g := bj.cancel_right (by rw [hgj]; exact bj.comp hr.1)
  have hrg := hr.lift_finite j g hgj bg
  obtain ⟨c,hc,hret⟩ := candidate_of_normal_orbit_over (j ≫ π)
    (j.dim_le_of_locallyQuasiFinite.trans hdim) hnorm g hg _ _ (hy.preimage j.continuous)
    hbad (Retains P Q) (fun n _ => hrg.iterate n)
  obtain ⟨u',z',hz⟩ := hc hpoint
  exact ⟨⟨c,u',z',hz⟩,hret⟩

theorem from_rational (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y)
    (hb : ¬ Visits f (u.val z) Y) (hr : Retains P Q X π f) :
    ∃ r : RationalCandidate K, Retains P Q r.c.X r.c.π r.c.f := by
  have := qp_noetherian π
  obtain ⟨k,m,_,Z,C,h⟩ := obstruction_of_bad f.continuous hy hb
  let B : Closeds X := ⟨Z,Z.isClosed⟩
  let j := (vanishingIdeal B).subschemeι
  let F := morphismIterate f k
  have he : (⇑F) = (⇑f)^[k] := funext (iterate_apply f k)
  have hZ : closure (F '' (B : Set X)) = (B : Set X) := by
    change closure (F '' (Z : Set X)) = (Z : Set X)
    rw [h.support,he]
    exact h.dense.dominates (f.continuous.iterate k)
  obtain ⟨g,hg,hgj⟩ := restrict_dominant B F hZ
  let v := u.val ≫ morphismIterate f m
  have hv : v ≫ π = 𝟙 _ := by
    unfold v
    rw [Category.assoc,iterate_over f π hf,u.property]
  have hvz : v z = (⇑f)^[m] (u.val z) :=
    (Scheme.Hom.comp_apply _ _ _).trans (iterate_apply _ _ _)
  have hsub : range v ⊆ B := by
    rintro _ ⟨w,rfl⟩
    change v w ∈ (Z : Set X)
    rw [Subsingleton.elim w z,hvz,h.support]
    exact in_hull _ _ 0
  obtain ⟨w,hw⟩ := lift_field_point v B hsub
  change w ≫ j = v at hw
  have hbase : g ≫ j ≫ π = j ≫ π := by
    rw [← Category.assoc,hgj,Category.assoc,iterate_over f π hf]
  have := integral_support B Z.isIrreducible
  have := IsQuasiProjective.of_isImmersion j
  have hs : range j ∈ irreducibleComponents X := by
    rw [range_subschemeι,coe_support_vanishingIdeal]
    exact surface_component hd h.dimension.2
  have hg' := birat_component j hs F (hr.iterate k).1 g hgj
  have hret := (hr.iterate k).lift_finite j g hgj hg'
  refine from_integral (j ≫ π) (j.isEmbedding.isInducing.topologicalKrullDim_le.trans hd)
    g hbase ⟨w,by rw [← Category.assoc,hw,hv]⟩ z _ (hy.preimage j.continuous) ?_ hret
  intro hh
  have he' := (lift_visits j hgj (w z) Y).mp hh
  rw [← Scheme.Hom.comp_apply w j,hw,hvz,he] at he'
  exact h.bad he'


theorem birat_base_change {Z : Scheme.{0}} {j : Z ⟶ X} [UniversallyOpen j]
    {g : Z ⟶ Z} (sq : IsPullback j g f j) (hb : Birat f) : Birat g := by
  obtain ⟨U,i,_,_,_,_⟩ := hb
  have h₁ := IsPullback.of_hasPullback i j
  have h₂ := h₁.paste_vert sq
  exact ⟨_,pullback.snd i j,inferInstance,
    isDominant_fst_of_isPullback_open h₁.flip j.isOpenMap,
    MorphismProperty.of_isPullback h₂ inferInstance,
    isDominant_fst_of_isPullback_open h₂.flip j.isOpenMap⟩

theorem from_closed (fg : (⊤ : IntermediateField ℚ K).FG)
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (x : X) (hx : IsClosed {x})
    (Y : Set X) (hy : IsClosed Y) (hb : ¬ Visits f x Y) (hr : Retains P Q X π f) :
    ∃ t : ArithmeticCandidate, Retains P Q t.r.c.X t.r.c.π t.r.c.f := by
  have := IsQuasiProjective.locallyOfFiniteType π
  let L := X.residueField x
  let i : Sp L ⟶ X := X.fromSpecResidueField x
  let a : Sp L ⟶ Sp K := i ≫ π
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  have ha : IsFinite a := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (locallyOfFiniteType_comp i π)
  let j := pullback.fst π a
  let q := pullback.snd π a
  have sq : IsPullback j q π a := .of_hasPullback ..
  have hj : IsFinite j := MorphismProperty.of_isPullback sq.flip ha
  have hq : IsQuasiProjective q := MorphismProperty.of_isPullback sq
    (inferInstance : IsQuasiProjective π)
  let g := sq.lift (j ≫ f) q (by rw [Category.assoc,hf,sq.w])
  have hg : g ≫ j = j ≫ f := sq.lift_fst ..
  have hgq : g ≫ q = q := sq.lift_snd ..
  let u : sectionsOf q := ⟨sq.lift i (𝟙 _) (by rw [Category.id_comp]),sq.lift_snd ..⟩
  have hu : u.val ≫ j = i := sq.lift_fst ..
  let z : Sp L := Classical.ofNonempty
  have hpt : j (u.val z) = x := by
    rw [← Scheme.Hom.comp_apply,hu]
    exact X.fromSpecResidueField_apply x z
  let _ := (Sp.pre a).toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have sq' : IsPullback j g f j := IsPullback.of_bot (by rw [hf,hgq]; exact sq) hg.symm sq
  have hr' : Retains P Q _ q g :=
    ⟨birat_base_change sq' hr.1,fun hp => IsProjective.of_isPullback sq (hr.2.1 hp),
      fun hq => MorphismProperty.of_isPullback sq' (hr.2.2 hq)⟩
  obtain ⟨r,hret⟩ := from_rational q (j.dim_le_of_locallyQuasiFinite.trans hd)
    g hgq u z _ (hy.preimage j.continuous)
    (fun h => hb (hpt ▸ (lift_visits j hg (u.val z) Y).mp h)) hr'
  exact ⟨⟨L,fg_of_finite_base fg a,r⟩,hret⟩

theorem from_fg (fg : (⊤ : IntermediateField ℚ K).FG)
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (x : X) (Y : Set X) (hy : IsClosed Y)
    (hb : ¬ Visits f x Y) (hr : Retains P Q X π f) :
    ∃ t : ArithmeticCandidate, Retains P Q t.r.c.X t.r.c.π t.r.c.f := by
  have := qp_noetherian π
  obtain ⟨_,hx,hn⟩ := closed_tail hd f hy hb
  exact from_closed fg π hd f hf _ hx Y hy hn hr

end DML.BiratReduction
