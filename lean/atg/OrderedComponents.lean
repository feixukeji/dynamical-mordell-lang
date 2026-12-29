module

public import OrderedResolution

/-! Components of the closure of the distinct-last-steps open.
The common map on the ambient fibre product only needs to be finite
and generalizing. We derive dominance and the dimension bound. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

variable {T X : Scheme.{0}}

theorem maximal_open_closure [AlgebraicGeometry.IsNoetherian T] {U : Set T}
    (hu : IsOpen U) {t : T} (ht : Maximal (· ∈ closure U) t) :
    t ∈ U ∧ IsMax t := by
  let S := {C ∈ irreducibleComponents T | (C ∩ U).Nonempty}
  have hfin : S.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  have sub : closure U ⊆ ⋃ C ∈ S, C := by
    apply closure_minimal _ (hfin.isClosed_biUnion fun C h =>
      isClosed_of_mem_irreducibleComponents _ h.1)
    intro z hz
    obtain ⟨C,hc,hz'⟩ := (show z ∈ ⋃₀ irreducibleComponents T by rw [sUnion_irreducibleComponents]; trivial)
    exact mem_iUnion₂.mpr ⟨C,⟨hc,z,hz',hz⟩,hz'⟩
  obtain ⟨C,⟨hc,z,hz,hzu⟩,htc⟩ := mem_iUnion₂.mp (sub ht.1)
  have hg := hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)
  have htu : t ∈ U :=
    (show t ⤳ hc.1.genericPoint from ht.2
      (subset_closure ((hg.specializes hz).mem_open hu hzu)) (hg.specializes htc)).mem_open hu
        ((hg.specializes hz).mem_open hu hzu)
  exact ⟨htu,fun y hy => ht.2
    (subset_closure ((show y ⤳ t from hy).mem_open hu htu)) hy⟩

def distinctSteps {r : ℕ} (z : Fin r → (T ⟶ X)) : Set T :=
  {t | ∀ i j, i ≠ j → t ∉ range (equalizer.ι (z i) (z j))}

theorem distinct_open [X.IsSeparated] {r : ℕ} (z : Fin r → (T ⟶ X)) :
    IsOpen (distinctSteps z) := by
  have e : distinctSteps z = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
      (range (equalizer.ι (z i) (z j)))ᶜ := by
    ext t
    simp [distinctSteps]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
      (equalizer.ι (z i) (z j)).isClosedMap.isClosed_range.isOpen_compl

theorem distinct_component {r : ℕ} (z : Fin r → (T ⟶ X)) {t : T}
    (ht : t ∈ distinctSteps z) :
    Function.Injective (fun i => incl t ≫ z i) := by
  intro i j e
  by_contra h
  apply ht i j h
  exact ⟨equalizer.lift (incl t) e (genericPoint (locus t)), by
    rw [← Scheme.Hom.comp_apply,equalizer.lift_ι,locus_generic]⟩

variable [AlgebraicGeometry.IsIntegral X] {K : Type} [Field K] {π : X ⟶ Sp K}

theorem full_height (h : SmoothN π 2) {x : X} (hx : height x = 2) :
    x = genericPoint X := by
  have := h.smooth
  by_contra hn
  have lt : x < genericPoint X := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes _,fun he => hn ((show x ⤳ genericPoint X from he).antisymm
      (genericPoint_specializes _)).eq⟩
  have hh := height_strictMono lt (π.height_lt_top _)
  rw [hx,generic_height (dim_surface h)] at hh
  exact lt_irrefl _ hh

theorem component_dominant (h : SmoothN π 2)
    (g : T ⟶ X) [IsFinite g] (hg : GeneralizingMap g)
    (t : T) (ht : IsMax t) (v : T ⟶ X)
    (f : X ⟶ X) [IsFinite f] (l : ℕ) (he : v ≫ morphismIterate f l = g) :
    topologicalKrullDim (locus t) = 2 ∧ IsDominant (incl t ≫ v) := by
  have := h.smooth
  obtain ⟨y,hy,hey⟩ := hg (genericPoint_specializes (g t))
  have hgen : g t = genericPoint X :=
    (congrArg g ((show t ⤳ y from ht hy).antisymm hy).eq).trans hey
  have hv : v t = genericPoint X := by
    apply full_height h
    rw [← height_iterate π f (v t) l,← iterate_apply,← Scheme.Hom.comp_apply,he,hgen,
      generic_height (dim_surface h)]
  constructor
  · have hh : height ((incl t ≫ g) (genericPoint (locus t))) = 2 := by
      rw [Scheme.Hom.comp_apply,locus_generic,hgen,generic_height (dim_surface h)]
    apply le_antisymm ((incl t ≫ g).dim_le_of_locallyQuasiFinite.trans (dim_surface h).le)
    exact le_trans (show (2 : WithBot ℕ∞) ≤ ↑(height (genericPoint (locus t))) from
      WithBot.coe_le_coe.mpr (hh.ge.trans (π.height_apply_le _ _))) (Scheme.height_le_dim _)
  · refine ⟨fun z => (genericPoint_specializes z).mem_closed isClosed_closure
      (subset_closure ⟨genericPoint (locus t),?_⟩)⟩
    rw [Scheme.Hom.comp_apply,locus_generic,hv]

end DML.Ramification
