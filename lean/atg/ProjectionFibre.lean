module

public import PencilProjection
public import ProjectiveExt

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {hc : IsClosed {p}} (ρ : Projection hc)

omit [CharZero K] in
theorem projection_sameRay {x w : (punctured hc).toScheme}
    (hx : IsClosed {x}) (hw : IsClosed {w}) :
    ρ.map x = ρ.map w ↔ SameRay p ((punctured hc).ι x) ((punctured hc).ι w) := by
  have := punctured_finite_type hc
  let u := pointOfClosedPoint (puncturedBase hc) x hx
  let v := pointOfClosedPoint (puncturedBase hc) w hw
  have hu : u ≫ puncturedBase hc = 𝟙 _ := pointOfClosedPoint_comp ..
  have hv : v ≫ puncturedBase hc = 𝟙 _ := pointOfClosedPoint_comp ..
  have hx' : (⟨u⟩ : (punctured hc).toScheme.pt K).support = x :=
    pointOfClosedPoint_apply _ _ _ _
  have hw' : (⟨v⟩ : (punctured hc).toScheme.pt K).support = w :=
    pointOfClosedPoint_apply _ _ _ _
  have hx'' : (⟨u ≫ (punctured hc).ι⟩ : (space K).pt K).support = (punctured hc).ι x := by
    change (u ≫ (punctured hc).ι) (show Sp K from closedPoint K) = _
    change (punctured hc).ι (u (show Sp K from closedPoint K)) = _
    rw [show u (show Sp K from closedPoint K) = x from hx']
  have hw'' : (⟨v ≫ (punctured hc).ι⟩ : (space K).pt K).support = (punctured hc).ι w := by
    change (punctured hc).ι (v (show Sp K from closedPoint K)) = _
    rw [show v (show Sp K from closedPoint K) = w from hw']
  have ha : (u ≫ (punctured hc).ι) (show Sp K from closedPoint K) = (punctured hc).ι x := hx''
  have hb : (v ≫ (punctured hc).ι) (show Sp K from closedPoint K) = (punctured hc).ι w := hw''
  have hr := ρ.rays u v hu hv
  rw [ha,hb] at hr
  have he := sections_eq_iff_support (puncturedBase hc) (lineBase K) ρ.map ρ.over u v hu hv
  rw [hx',hw'] at he
  exact he.symm.trans hr

omit [CharZero K] in
theorem projection_closed {w : (punctured hc).toScheme} (hw : IsClosed {w}) :
    IsClosed {ρ.map w} := by
  have := punctured_finite_type hc
  let a := pointOfClosedPoint (puncturedBase hc) w hw
  have ha : a ≫ puncturedBase hc = 𝟙 _ := pointOfClosedPoint_comp ..
  have hh : (a ≫ ρ.map) ≫ lineBase K = 𝟙 _ := by rw [Category.assoc,ρ.over,ha]
  have : IsSeparated (lineBase K) := by infer_instance
  have h := closed_image_point (a ≫ ρ.map) (lineBase K) hh
  have he : (⟨a ≫ ρ.map⟩ : (source K).pt K).support = ρ.map w := by
    change ρ.map (a (show Sp K from closedPoint K)) = ρ.map w
    rw [show a (show Sp K from closedPoint K) = w from pointOfClosedPoint_apply ..]
  rwa [he] at h

theorem projection_fibre_of_point (l : Line K) {w : (punctured hc).toScheme}
    (hw : IsClosed {w}) (hl : p ∈ l.carrier) (hlw : (punctured hc).ι w ∈ l.carrier) :
    (⇑ρ.map) ⁻¹' {ρ.map w} = (⇑(punctured hc).ι) ⁻¹' l.carrier := by
  have := punctured_finite_type hc
  have := LocallyOfFiniteType.jacobsonSpace (puncturedBase hc)
  have h₁ : IsClosed ((⇑ρ.map) ⁻¹' {ρ.map w}) := (projection_closed ρ hw).preimage ρ.map.continuous
  have h₂ : IsClosed ((⇑(punctured hc).ι) ⁻¹' l.carrier) := l.closed.preimage (punctured hc).ι.continuous
  have he : ((⇑ρ.map) ⁻¹' {ρ.map w}) ∩ closedPoints (punctured hc).toScheme =
      ((⇑(punctured hc).ι) ⁻¹' l.carrier) ∩ closedPoints (punctured hc).toScheme := by
    ext x
    constructor
    · rintro ⟨hx,hxc⟩
      have hr := (projection_sameRay ρ hxc hw).mp (mem_singleton_iff.mp hx)
      obtain ⟨m,hmp,hmx,hmw⟩ := hr
      exact ⟨(Line.pair_unique m l hc (off_vertex hc w).symm hmp hmw hl hlw).le hmx,hxc⟩
    · rintro ⟨hx,hxc⟩
      have hr : SameRay p ((punctured hc).ι x) ((punctured hc).ι w) := ⟨l,hl,hx,hlw⟩
      exact ⟨(projection_sameRay ρ hxc hw).mpr hr,hxc⟩
  have hh := congrArg closure he
  rwa [JacobsonSpace.closure_inter_closedPoints_eq_closure h₁.isLocallyClosed,
    JacobsonSpace.closure_inter_closedPoints_eq_closure h₂.isLocallyClosed,
    h₁.closure_eq,h₂.closure_eq] at hh

theorem projection_fibre (y : source K) (hy : IsClosed {y}) :
    ∃ l : Line K, p ∈ l.carrier ∧
      (⇑ρ.map) ⁻¹' {y} = (⇑(punctured hc).ι) ⁻¹' l.carrier := by
  obtain ⟨σ,hσ,hσ'⟩ := ρ.transversal
  let a := pointOfClosedPoint (lineBase K) y hy ≫ σ
  have ha : a ≫ puncturedBase hc = 𝟙 _ := by
    dsimp [a]
    rw [Category.assoc,hσ',pointOfClosedPoint_comp]
  let w := a (show Sp K from closedPoint K)
  have hw : IsClosed {w} := by
    have : IsSeparated (puncturedBase hc) := by unfold puncturedBase; infer_instance
    have h := closed_image_point a (puncturedBase hc) ha
    exact h
  have hw' : IsClosed { (punctured hc).ι w } := by
    have hh : (a ≫ (punctured hc).ι) ≫ base K = 𝟙 _ := by
      rw [Category.assoc]
      exact ha
    exact closed_image_point (a ≫ (punctured hc).ι) (base K) hh
  have hy' : ρ.map w = y := by
    have he : a ≫ ρ.map = pointOfClosedPoint (lineBase K) y hy := by
      dsimp [a]
      rw [Category.assoc,hσ,Category.comp_id]
    exact (congrArg (fun f : Sp K ⟶ source K => f (show Sp K from closedPoint K)) he).trans
      (pointOfClosedPoint_apply ..)
  obtain ⟨l,hl,hlw⟩ := Line.through hc hw' (off_vertex hc w).symm
  exact ⟨l,hl,hy' ▸ projection_fibre_of_point ρ l hw hl hlw⟩

theorem line_is_projection_fibre (l : Line K) (hl : p ∈ l.carrier) :
    ∃ y : source K, IsClosed {y} ∧
      (⇑ρ.map) ⁻¹' {y} = (⇑(punctured hc).ι) ⁻¹' l.carrier := by
  obtain ⟨q,hq,hqc,hqp⟩ := exists_other_closed l hc hl
  let w : (punctured hc).toScheme := ⟨q,hqp⟩
  have hw : IsClosed {w} := by
    have h : IsClosed ((⇑(punctured hc).ι) ⁻¹' {q}) := hqc.preimage (punctured hc).ι.continuous
    have he : (⇑(punctured hc).ι) ⁻¹' {q} = {w} := by
      ext z
      exact ⟨fun hz => Subtype.ext (mem_singleton_iff.mp hz),
        fun hz => by rw [mem_singleton_iff.mp hz]; rfl⟩
    rwa [he] at h
  exact ⟨ρ.map w,projection_closed ρ hw,projection_fibre_of_point ρ l hw hl hq⟩

end DML.ProjectivePlane
