module

public import PicardExcision

/-! A line-bundle generator gives a single integral multiplier for pullback
on every line bundle. Over an algebraically closed field it also determines
the real numerical rank. -/
@[expose] public noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification

variable {X Y : Scheme.{0}}

def Cyclic (X : Scheme.{0}) : Prop :=
  ∃ B : X.Line, ∀ L : X.Line, ∃ n : ℤ, (B^n).Isomorphic L

theorem Cyclic.of_iso (h : Cyclic X) (e : Y ≅ X) : Cyclic Y := by
  obtain ⟨B,h⟩ := h
  refine ⟨e.hom.lineMap B,fun L => ?_⟩
  obtain ⟨n,hn⟩ := h (e.inv.lineMap L)
  refine ⟨n,?_⟩
  have hh := hn.pull e.hom
  have eq : e.hom.lineMap (e.inv.lineMap L) = L := by
    change (e.hom.lineMap.comp e.inv.lineMap) _ = _
    rw [← Scheme.Hom.comp_lineMap,e.hom_inv_id,Scheme.Hom.id_lineMap]; rfl
  rwa [eq,map_zpow] at hh

theorem Cyclic.multiplier (h : Cyclic X) (f : X ⟶ X) :
    ∃ d : ℤ, ∀ L : X.Line, (f.lineMap L).Isomorphic (L^d) := by
  obtain ⟨B,h⟩ := h
  obtain ⟨d,hd⟩ := h (f.lineMap B)
  refine ⟨d,fun L => ?_⟩
  obtain ⟨n,hn⟩ := h L
  refine (hn.pull f).symm.trans ?_
  rw [map_zpow]
  refine (hd.symm.zpow n).trans ?_
  rw [← zpow_mul,mul_comm,zpow_mul]
  exact hn.zpow d

theorem Cyclic.rank_one [AlgebraicGeometry.IsIntegral X] (h : Cyclic X)
    {K : Type} [Field K] [IsAlgClosed K] (π : X ⟶ Sp K) [IsProjective π]
    {H : X.Line} (ha : H.IsAmple) {x : X} (hx : Order.height x = 1) :
    Module.finrank ℝ (NOne X) = 1 := by
  obtain ⟨B,h⟩ := h
  have eq (L : X.Line) : ∃ c : ℝ, c • degrees B = degrees L := by
    obtain ⟨n,hn⟩ := h L
    refine ⟨n,?_⟩
    have he := numClass_congr π hn
    rw [numClass_zpow π,← Int.cast_smul_eq_zsmul ℝ] at he
    exact congrArg Subtype.val he
  have hn : degrees B ≠ 0 := by
    intro hz
    obtain ⟨c,hc⟩ := eq H
    rw [hz,smul_zero] at hc
    let t : Test X := ⟨locus x,inferInstance,locus_dim x hx,incl x,inferInstance⟩
    have ht : (0:ℝ) < weight H x := by exact_mod_cast weight_pos x π hx ha
    exact ht.ne (congrFun hc t)
  have hh : NOne X = Submodule.span ℝ {degrees B} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨L,rfl⟩
      exact Submodule.mem_span_singleton.mpr (eq L)
    · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_range_self _))
  rw [hh,finrank_span_singleton hn]

end DML.Picard
