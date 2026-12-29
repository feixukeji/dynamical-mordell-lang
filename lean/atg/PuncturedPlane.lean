module

public import PencilDegreeMap
public import TransversalLine

/-! Remove the vertex of a pencil. A map whose fibre over the vertex
is just the vertex restricts to this open scheme. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {p : space K} (hc : IsClosed {p})

def punctured (hc : IsClosed {p}) : (space K).Opens := ⟨{p}ᶜ,hc.isOpen_compl⟩

abbrev puncturedBase : (punctured hc).toScheme ⟶ Sp K := (punctured hc).ι ≫ base K

theorem off_vertex (z : (punctured hc).toScheme) : (punctured hc).ι z ≠ p := z.property

theorem transverse_lift (l : Line K) (hl : p ∉ l.carrier) :
    ∃ a : source K ⟶ (punctured hc).toScheme,
      a ≫ (punctured hc).ι = l.incl ∧ a ≫ puncturedBase hc = lineBase K := by
  have hs : range l.incl ⊆ range (punctured hc).ι := by
    rw [Scheme.Opens.range_ι]
    exact fun _ h hz => hl ((show _ = p from hz) ▸ h)
  let a := IsOpenImmersion.lift (punctured hc).ι l.incl hs
  have he : a ≫ (punctured hc).ι = l.incl := IsOpenImmersion.lift_fac ..
  exact ⟨a,he,by rw [puncturedBase,← Category.assoc,he,l.over]⟩

theorem restrict_pencil (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hs : (⇑f) ⁻¹' {p} = {p}) :
    ∃ F : (punctured hc).toScheme ⟶ (punctured hc).toScheme,
      F ≫ (punctured hc).ι = (punctured hc).ι ≫ f ∧
      F ≫ puncturedBase hc = puncturedBase hc := by
  let j := (punctured hc).ι
  have h : range (j ≫ f) ⊆ range j := by
    rw [show range j = (punctured hc : Set (space K)) from Scheme.Opens.range_ι _]
    rintro _ ⟨x,rfl⟩
    exact fun he => off_vertex hc x (hs.le (show f (j x) = p from he))
  let F := IsOpenImmersion.lift j (j ≫ f) h
  have he : F ≫ j = j ≫ f := IsOpenImmersion.lift_fac ..
  refine ⟨F,he,?_⟩
  change F ≫ j ≫ base K = j ≫ base K
  rw [← Category.assoc,he,Category.assoc,hf]

theorem punctured_finite_type : LocallyOfFiniteType (puncturedBase hc) := by
  unfold puncturedBase
  infer_instance

theorem closed_image_point {T : Scheme.{0}} (u : Sp K ⟶ T) (q : T ⟶ Sp K)
    [IsSeparated q] (h : u ≫ q = 𝟙 _) : IsClosed {(⟨u⟩ : T.pt K).support} := by
  have : IsClosedImmersion (u ≫ q) := by rw [h]; infer_instance
  have := IsClosedImmersion.of_comp u q
  have he : range u = {(⟨u⟩ : T.pt K).support} := by
    ext y
    exact ⟨fun ⟨z,hz⟩ => hz.symm.trans (congrArg u (Subsingleton.elim z _)),
      fun hy => ⟨_,(mem_singleton_iff.mp hy).symm⟩⟩
  rw [← he]
  exact u.isClosedMap.isClosed_range

/-- The geometric incidence property defining the projection on closed points. -/
def SameRay (p x y : space K) : Prop :=
  ∃ l : Line K, p ∈ l.carrier ∧ x ∈ l.carrier ∧ y ∈ l.carrier

theorem SameRay.map {x y : space K} (h : SameRay p x y)
    (f : space K ⟶ space K) {d : ℕ} (hp : Pencil f p d) : SameRay p (f x) (f y) := by
  obtain ⟨l,hl,hx,hy⟩ := h
  obtain ⟨m,hm,he,_⟩ := hp l hl
  exact ⟨m,hm,he.le (mem_image_of_mem f hx),he.le (mem_image_of_mem f hy)⟩

end DML.ProjectivePlane
