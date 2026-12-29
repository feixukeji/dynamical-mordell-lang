module

public import LinearPencil

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] {T : Scheme.{0}} (q : T ⟶ Sp K)
    {L : T.Line} {s : Fin 2 → T.Raw} (h : L.Generates s)

def directionMap (s : Fin 2 → T.Raw) (h : L.Generates s) : T ⟶ source K := prod.lift q h.hom

@[simp] theorem directionMap_over : directionMap q s h ≫ lineBase K = q :=
  prod.lift_fst ..

theorem directionMap_pull :
    ((directionMap q s h).lineMap (PSpace.relO1 (Sp K) (Fin 2))).Isomorphic L := by
  change ((prod.lift q h.hom : T ⟶ Sp K ⨯ PSpace (Fin 2)).lineMap
    (PSpace.relO1 (Sp K) (Fin 2))).Isomorphic L
  rw [PSpace.prod_lift_lineMap_relO1]
  exact h.hom_lineMap

set_option backward.isDefEq.respectTransparency false in
theorem directionMap_eq_iff {T' : Scheme.{0}} (q' : T' ⟶ Sp K)
    {L' : T'.Line} {s' : Fin 2 → T'.Raw} (h' : L'.Generates s')
    (u : Sp K ⟶ T) (v : Sp K ⟶ T') (hu : u ≫ q = 𝟙 _) (hv : v ≫ q' = 𝟙 _) :
    u ≫ directionMap q s h = v ≫ directionMap q' s' h' ↔
      ∃ a : Kˣ, ∀ i, (⟨u⟩ : T.pt K).eval (s i) = (a : K) * (⟨v⟩ : T'.pt K).eval (s' i) := by
  let x : T.pt K := ⟨u⟩
  let y : T'.pt K := ⟨v⟩
  have hx := h.hasCoords.rep x
  have hy := h'.hasCoords.rep y
  have heq : u ≫ directionMap q s h = v ≫ directionMap q' s' h' ↔
      h.hom.pt x = h'.hom.pt y := by
    constructor
    · intro he
      apply Scheme.pt.ext
      change u ≫ h.hom = v ≫ h'.hom
      have hh := congrArg (fun a : Sp K ⟶ source K => a ≫ prod.snd) he
      simpa only [directionMap, Category.assoc, prod.lift_snd] using hh
    · intro he
      apply prod.hom_ext
      · simpa only [directionMap, Category.assoc, prod.lift_fst] using hu.trans hv.symm
      · have hh := congrArg Scheme.pt.hom he
        change u ≫ h.hom = v ≫ h'.hom at hh
        simpa only [directionMap, Category.assoc, prod.lift_snd] using hh
  rw [heq]
  constructor
  · intro he
    obtain ⟨a,ha⟩ := (hy.eq_iff hx).mp he.symm
    exact ⟨a, fun i => (congrFun ha i).symm⟩
  · rintro ⟨a,ha⟩
    apply Eq.symm
    apply (hy.eq_iff hx).mpr
    exact ⟨a, funext fun i => (ha i).symm⟩

end DML.ProjectivePlane
