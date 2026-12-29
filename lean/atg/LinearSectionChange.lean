module
public import PlaneTowerMap
public import ProjectionForms
public import LineEquation
public import OAI.NumberTheory.Transcendence.Geo.Point.Params

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open scoped Matrix
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

private theorem sp_raw_change {K F : Type} [Field K] [Field F] (e : Sp F ⟶ Sp K) (a : K) :
    e.rawMap (Sp.raw a) = Sp.raw (Sp.pre e a) := by
  conv_lhs => rw [← Sp.map_pre e]
  exact Sp.rawMap_map (Sp.pre e) a

theorem linear_section_change {K F : Type} [Field K] [Field F] (e : Sp F ⟶ Sp K)
    (a : Fin 3 → K) : (dropPlane e).rawMap (linearSection a) =
      linearSection (fun i => Sp.pre e (a i)) := by
  classical
  simp only [linearSection, DML.Equations.combination, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · change (dropPlane e).rawMap ((Scheme.Hom.rawMap (base K)) (Sp.raw (a i))) = _
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap]
    have he : dropPlane e ≫ base K = base F ≫ e := prod.map_fst ..
    rw [he, Scheme.Hom.comp_rawMap, RingHom.comp_apply, sp_raw_change]
    rfl
  · change (dropPlane e).rawMap ((Scheme.Hom.rawMap prod.snd) (PSpace.X i)) = _
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap]
    have he : dropPlane e ≫ prod.snd = (prod.snd : Sp F ⨯ PSpace (Fin 3) ⟶ _) := by
      rw [dropPlane, prod.map_snd, Category.comp_id]
    rw [he]


set_option backward.isDefEq.respectTransparency false in
theorem line_change {K F : Type} [Field K] [Field F] [IsAlgClosed K] [IsAlgClosed F]
    [CharZero K] [CharZero F] (e : Sp F ⟶ Sp K) (l : Line K) :
    ∃ m : Line F, (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier := by
  classical
  let b : (Sp K).pt K := ⟨𝟙 _⟩
  let B : Matrix (Fin 3) (Fin 2) K := l.A.map b.evalTop
  obtain ⟨c, hc, hs⟩ := DML.Equations.dependent (by decide : 2 < 3) B.transpose
  have hcol : ∀ j : Fin 2, ∑ i, c i * B i j = 0 := hs
  have he : ∀ v : Fin 2 → K, ∑ i, c i * (B *ᵥ v) i = 0 :=
    annihilates_mulVec_of_columns hcol
  have hl : ∀ p : space K, ¬ IsUnit (linearSection c p) ↔ p ∈ l.carrier :=
    l.equation_of_closed (DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _)
      (combination_relMat_iff l.A l.inj c hc he)
  let d : Fin 3 → F := fun i => Sp.pre e (c i)
  have hd : d ≠ 0 := by
    intro h
    apply hc
    funext i
    have hi := congrFun h i
    exact (map_eq_zero_iff (Sp.pre e) (Sp.pre e).injective).mp hi
  obtain ⟨m, hm⟩ := Line.of_combination d hd
  refine ⟨m, ?_⟩
  ext z
  change (dropPlane e) z ∈ l.carrier ↔ z ∈ m.carrier
  rw [← hl, ← hm]
  exact (not_congr ((dropPlane e).isUnit_rawMap (linearSection c) z)).symm.trans
    (by rw [linear_section_change])

end DML.ProjectivePlane
