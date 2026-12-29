import CriticalRational

/-! The postcritically finite case on smooth quasi-projective surfaces.
The postcritical set can be any invariant closed set with dense
complement containing every critical value. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace Function
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)

include hd hf

theorem Critical.components {T : Set X} (ht : IsClosed T) (hn : Dense Tᶜ)
    (hm : MapsTo f T T) (hs : ∀ x, f x ∉ T → f.SmoothAt x)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y := by
  have := qp_noetherian π
  by_contra bad
  obtain ⟨k,m,_,Z,C,h⟩ := obstruction_of_bad f.continuous hy bad
  have hc := surface_component hd h.dimension.2
  let U : X.Opens := ⟨Z,(π.isClopen_component_of_smooth hc).isOpen⟩
  have : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp Z.isIrreducible
  have := IsQuasiProjective.of_isImmersion U.ι
  let F := morphismIterate f k
  have he : (⇑F) = (⇑f)^[k] := funext (iterate_apply f k)
  have hmF : MapsTo F U U := by
    change MapsTo F (Z : Set X) (Z : Set X)
    rw [h.support,he]
    exact hull_maps (f.continuous.iterate k) _
  let g := F.resLE U U hmF
  have hg : g ≫ U.ι = U.ι ≫ F := F.resLE_comp_ι hmF
  have hv : g ≫ U.ι ≫ π = U.ι ≫ π := by
    rw [← Category.assoc,hg,Category.assoc,iterate_over f π hf]
  have sc : Semiconj U.ι g F := fun x => by
    rw [← Scheme.Hom.comp_apply,hg,Scheme.Hom.comp_apply]
  have conf : Confined U.toScheme g := by
    refine ⟨U.ι ⁻¹' T,ht.preimage U.ι.continuous,?_,?_,?_⟩
    · obtain ⟨x,hx,hxU⟩ := meets_component hc hn
      intro eq
      exact hx (eq.ge (mem_univ (⟨x,hxU⟩ : U.toScheme)))
    · intro x hx
      rw [mem_preimage,sc,he]
      exact hm.iterate k hx
    · intro x hx
      rw [mem_preimage,sc,he] at hx
      apply Scheme.Hom.SmoothAt.of_comp (g := U.ι) _ (U.ι.etaleAt _)
      rw [hg]
      apply (U.ι.smoothAt x).comp
      apply Stalk.smooth_iterate
      intro i hi
      refine hs _ (fun ht' => hx ?_)
      rw [← Nat.sub_add_cancel hi,iterate_add_apply,iterate_succ_apply']
      exact hm.iterate _ ht'
  let v := u.val ≫ morphismIterate f m
  have hz : v z = (⇑f)^[m] (u.val z) := (Scheme.Hom.comp_apply ..).trans (iterate_apply ..)
  have sub : range v ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w,rfl⟩
    change v w ∈ (Z : Set X)
    rw [Subsingleton.elim w z,hz,h.support]
    exact in_hull _ _ 0
  let b := IsOpenImmersion.lift U.ι v sub
  have hb : b ≫ U.ι = v := IsOpenImmersion.lift_fac ..
  have hb' : b ≫ U.ι ≫ π = 𝟙 _ := by
    rw [← Category.assoc,hb,show v = u.val ≫ morphismIterate f m from rfl,Category.assoc,iterate_over f π hf,u.property]
  have result := Critical.rational (U.ι ≫ π)
    (U.ι.isEmbedding.isInducing.topologicalKrullDim_le.trans hd) g hv conf ⟨b,hb'⟩ z _
    (hy.preimage U.ι.continuous)
  have hh := (lift_visits U.ι hg (b z) Y).mp result
  rw [← Scheme.Hom.comp_apply,hb,hz,he] at hh
  exact h.bad hh

theorem dense_complement_field_dml {T : Set X} (ht : IsClosed T) (hn : Dense Tᶜ)
    (hm : MapsTo f T T) (hs : ∀ x, f x ∉ T → f.SmoothAt x) : FieldDML π f hf := by
  intro L _ P z Y hy
  let e := P ≫ π
  let q := pullback.snd π e
  let j := pullback.fst π e
  let g := Extension.baseMap π f hf e
  let u : sectionsOf q := ⟨Extension.iteratePoint π f hf P 0,pullback.lift_snd ..⟩
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
  have sc : Semiconj j g f := fun y => by
    rw [← Scheme.Hom.comp_apply,← (Extension.square π f hf e).w,Scheme.Hom.comp_apply]
  have em : MapsTo g (j ⁻¹' T) (j ⁻¹' T) := fun x hx => by rw [mem_preimage,sc]; exact hm hx
  have sm (x) (hx : g x ∉ j ⁻¹' T) : g.SmoothAt x := by
    rw [mem_preimage,sc] at hx
    exact Scheme.Hom.SmoothAt.baseChange (Extension.square π f hf e) (hs _ hx)
  have eq := funext (Extension.point_eq π f hf P z)
  change PeriodicTail (fun n => (fun i => Extension.iteratePoint π f hf P i z) n ∈ Y)
  rw [eq]
  exact Critical.components q ((Extension.dimension π e j q (.of_hasPullback ..)).le.trans hd)
    g (Extension.over π f hf e) (ht.preimage j.continuous) (hn.preimage j.isOpenMap) em sm u z Y hy

theorem postcritical_field_dml [IrreducibleSpace X] (hc : Confined X f) :
    FieldDML π f hf := by
  obtain ⟨T,ht,hn,hm,hs⟩ := hc
  exact dense_complement_field_dml π hd f hf ht
    (ht.isOpen_compl.dense (nonempty_compl.mpr hn)) hm hs

theorem nondense_critical_field_dml [IrreducibleSpace X]
    (h : ∀ x, ¬ f.SmoothAt x → hull f (f x) ≠ univ) : FieldDML π f hf := by
  have := qp_noetherian π
  apply postcritical_field_dml π hd f hf
  by_contra hn
  obtain ⟨x,hx,hfull⟩ := dense_critical_value f hn
  exact h x hx hfull

end DML
