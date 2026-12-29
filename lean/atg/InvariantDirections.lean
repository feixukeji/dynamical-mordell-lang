module

public import ProjectionFibre
public import PencilBase

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d) (hs : (⇑f) ⁻¹' {p} = {p})

omit [IsAlgClosed K] [CharZero K] in
include hs in
private theorem invariant_from_directions {S : Set (source K)} (hS : (⇑B.b) ⁻¹' S = S)
    {U : Set (space K)} (hp : p ∈ U)
    (he : (⇑B.map) ⁻¹' S = (⇑(punctured hc).ι) ⁻¹' U) :
    (⇑f) ⁻¹' U = U := by
  have hfp : f p = p := hs.ge (mem_singleton p)
  ext x
  by_cases hx : x = p
  · subst x
    exact ⟨fun _ => hp, fun _ => by change f p ∈ U; rwa [hfp]⟩
  let z : (punctured hc).toScheme := ⟨x,hx⟩
  have hz : (punctured hc).ι z = x := rfl
  have hfz : (punctured hc).ι (B.F z) = f x := by
    change ((B.F ≫ (punctured hc).ι) z) = _
    rw [B.restrict,Scheme.Hom.comp_apply,hz]
  have hbz : B.map (B.F z) = B.b (B.map z) :=
    congrArg (fun a : (punctured hc).toScheme ⟶ source K => a z) B.commute
  have hz' : B.map z ∈ S ↔ x ∈ U := by
    have h := Set.ext_iff.mp he z
    change B.map z ∈ S ↔ (punctured hc).ι z ∈ U at h
    rwa [hz] at h
  have hfz' : B.map (B.F z) ∈ S ↔ f x ∈ U := by
    have h := Set.ext_iff.mp he (B.F z)
    change B.map (B.F z) ∈ S ↔ (punctured hc).ι (B.F z) ∈ U at h
    rwa [hfz] at h
  have hb' : B.b (B.map z) ∈ S ↔ B.map z ∈ S := Set.ext_iff.mp hS (B.map z)
  exact (hfz'.symm.trans ((by rw [hbz] : B.map (B.F z) ∈ S ↔ B.b (B.map z) ∈ S).trans hb')).trans hz'

include hs in
theorem invariant_directions {S : Set (source K)} (hfin : S.Finite) (hne : S.Nonempty)
    (hclosed : ∀ y ∈ S, IsClosed {y}) (hinv : (⇑B.b) ⁻¹' S = S) :
    ∃ I : Set (Line K), I.Finite ∧ I.Nonempty ∧ (∀ l ∈ I, p ∈ l.carrier) ∧
      (⇑f) ⁻¹' (⋃ l ∈ I, l.carrier) = ⋃ l ∈ I, l.carrier := by
  classical
  choose L hL hLe using fun y : S => projection_fibre B.toProjection y.val (hclosed y y.property)
  let I := Set.range L
  have hI : I.Finite := by
    let _ := hfin.fintype
    exact Set.finite_range L
  have hIp : ∀ l ∈ I, p ∈ l.carrier := by
    rintro _ ⟨y,rfl⟩
    exact hL y
  have hU : p ∈ ⋃ l ∈ I, l.carrier := by
    obtain ⟨y,hy⟩ := hne
    exact Set.mem_iUnion₂.mpr ⟨L ⟨y,hy⟩, ⟨⟨y,hy⟩,rfl⟩, hL _⟩
  have he : (⇑B.map) ⁻¹' S = (⇑(punctured hc).ι) ⁻¹' (⋃ l ∈ I, l.carrier) := by
    ext x
    constructor
    · intro hx
      let y : S := ⟨B.map x,hx⟩
      have ht : (punctured hc).ι x ∈ (L y).carrier := by
        exact (Set.ext_iff.mp (hLe y) x).mp (mem_singleton _)
      exact Set.mem_iUnion₂.mpr ⟨L y,⟨y,rfl⟩,ht⟩
    · intro hx
      obtain ⟨l,⟨y,rfl⟩,hl⟩ := Set.mem_iUnion₂.mp hx
      have ht := (Set.ext_iff.mp (hLe y) x).mpr hl
      change B.map x ∈ S
      rw [mem_singleton_iff.mp ht]
      exact y.property
  exact ⟨I,hI,⟨L ⟨hne.choose,hne.choose_spec⟩,⟨_,rfl⟩⟩,hIp,
    invariant_from_directions B hs hinv hU he⟩

include hs in
theorem invariant_direction_single {y : source K} (hy : IsClosed {y})
    (hinv : (⇑B.b) ⁻¹' {y} = {y}) :
    ∃ l : Line K, p ∈ l.carrier ∧ (⇑f) ⁻¹' l.carrier = l.carrier := by
  obtain ⟨l,hl,he⟩ := projection_fibre B.toProjection y hy
  exact ⟨l,hl,invariant_from_directions B hs hinv hl he⟩

end DML.ProjectivePlane
