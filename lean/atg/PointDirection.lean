module

public import DirectionMap
public import ProjectionForms

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

abbrev raySections {K : Type} [Field K] (a b : Fin 3 → K) :
    Fin 2 → (space K).Raw := fun i => linearSection (![a,b] i)

set_option backward.isDefEq.respectTransparency false in
theorem ray_generates {K : Type} [Field K] [IsAlgClosed K] {T : Scheme.{0}}
    (p : space K) (a b : Fin 3 → K)
    (ha : ∀ z : space K, (¬ IsUnit (linearSection a z) ∧ ¬ IsUnit (linearSection b z)) ↔ z = p)
    (i : T ⟶ space K) (hi : ∀ t, i t ≠ p) :
    ((i.lineMap (hyperplane K)).Generates (fun k => i.rawMap (raySections a b k))) := by
  have hr (k : Fin 2) : (hyperplane K).Reg (raySections a b k) :=
    DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _
  refine ⟨fun k => (hr k).pull i, fun t => ?_⟩
  have ht : IsUnit (linearSection a (i t)) ∨ IsUnit (linearSection b (i t)) := by
    by_contra! hh
    exact hi t ((ha _).mp hh)
  rcases ht with ht | ht
  · exact ⟨0, by simpa [Scheme.Hom.rawMap_apply, raySections] using ht⟩
  · exact ⟨1, by simpa [Scheme.Hom.rawMap_apply, raySections] using ht⟩

set_option backward.isDefEq.respectTransparency false in
theorem directionMap_naturality {K : Type} [Field K] {U T : Scheme.{0}}
    (a : U ⟶ T) (q : T ⟶ Sp K) {L : T.Line} {s : Fin 2 → T.Raw} (h : L.Generates s) :
    a ≫ directionMap q s h =
      directionMap (a ≫ q) (fun k => a.rawMap (s k)) (h.pull a) := by
  apply prod.hom_ext
  · simp only [Category.assoc, directionMap, prod.lift_fst]
  · have he := h.pull_hom a
    simpa only [Category.assoc, directionMap, prod.lift_snd] using he.symm

set_option backward.isDefEq.respectTransparency false in
theorem ray_direction_eq_iff {K : Type} [Field K] {T T' : Scheme.{0}}
    (i : T ⟶ space K) (j : T' ⟶ space K)
    (a b : Fin 3 → K) (u : Sp K ⟶ T) (v : Sp K ⟶ T')
    (h : ((i.lineMap (hyperplane K)).Generates (fun k => i.rawMap (raySections a b k))))
    (h' : ((j.lineMap (hyperplane K)).Generates (fun k => j.rawMap (raySections a b k))))
    (hu : u ≫ i ≫ base K = 𝟙 _) (hv : v ≫ j ≫ base K = 𝟙 _) :
    u ≫ directionMap (i ≫ base K) _ h = v ≫ directionMap (j ≫ base K) _ h' ↔
      ∃ c : Kˣ, ∀ k, (⟨u ≫ i⟩ : (space K).pt K).eval (raySections a b k) =
        (c : K) * (⟨v ≫ j⟩ : (space K).pt K).eval (raySections a b k) := by
  rw [directionMap_eq_iff _ h _ h' u v (by simpa only [Category.assoc] using hu)
    (by simpa only [Category.assoc] using hv)]
  have hu' (r : (space K).Raw) : (⟨u ≫ i⟩ : (space K).pt K).eval r =
      (⟨u⟩ : T.pt K).eval (i.rawMap r) := Scheme.pt.eval_pt i ⟨u⟩ r
  have hv' (r : (space K).Raw) : (⟨v ≫ j⟩ : (space K).pt K).eval r =
      (⟨v⟩ : T'.pt K).eval (j.rawMap r) := Scheme.pt.eval_pt j ⟨v⟩ r
  simp only [hu', hv']

end DML.ProjectivePlane
