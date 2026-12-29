import P1PairSchemeFG
import AbsoluteDML

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem scheme_dml_baseMap_of_square {K L : Type} [Field K] [Field L]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) (ρ : Y ⟶ Sp L)
    (a : Sp L ⟶ Sp K) (j : Y ⟶ X) (sq : IsPullback j ρ π a)
    (f : X ⟶ X) (g : Y ⟶ Y) (hf : f ≫ π = π) (hg : g ≫ ρ = ρ)
    (hc : g ≫ j = j ≫ f) (h : DML.SchemeDML g) :
    DML.SchemeDML (DML.Extension.baseMap π f hf a) := by
  let e := sq.isoPullback
  let F := DML.Extension.baseMap π f hf a
  have he : e.hom ≫ pullback.fst π a = j := sq.isoPullback_hom_fst
  have he' : e.hom ≫ pullback.snd π a = ρ := sq.isoPullback_hom_snd
  have hcomm : g ≫ e.hom = e.hom ≫ F := by
    apply pullback.hom_ext
    · change (g ≫ e.hom) ≫ pullback.fst π a =
        (e.hom ≫ DML.Extension.baseMap π f hf a) ≫ pullback.fst π a
      have hh : DML.Extension.baseMap π f hf a ≫ pullback.fst π a =
          pullback.fst π a ≫ f := pullback.lift_fst ..
      rw [Category.assoc,he,hc,Category.assoc,hh,← Category.assoc,he]
    · change (g ≫ e.hom) ≫ pullback.snd π a =
        (e.hom ≫ DML.Extension.baseMap π f hf a) ≫ pullback.snd π a
      rw [Category.assoc,he',hg,Category.assoc,DML.Extension.over,he']
  intro x W hW
  let z := e.inv x
  have hh := (DML.lift_visits e.hom hcomm z W).mp
    (h z _ (hW.preimage e.hom.continuous))
  have hz : e.hom z = x := by
    change (e.inv ≫ e.hom) x = x
    rw [e.inv_hom_id]
    rfl
  rwa [hz] at hh

set_option backward.isDefEq.respectTransparency false in
theorem p1_pair_baseMap_scheme {K L : Type} [Field K] [Field L]
    (a : Sp L ⟶ Sp K) (u v : source K ⟶ source K)
    (hu : u ≫ lineBase K = lineBase K) (hv : v ≫ lineBase K = lineBase K)
    (h : DML.SchemeDML (productMap (lineBase L) (lineBase L)
      (p1BaseMap a u) (p1BaseMap a v) (p1BaseMap_over a u) (p1BaseMap_over a v))) :
    DML.SchemeDML (DML.Extension.baseMap
      (pullback.fst (lineBase K) (lineBase K) ≫ lineBase K)
      (productMap (lineBase K) (lineBase K) u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc,← Category.assoc (rightMap (lineBase K) (lineBase K) v hv),
          right_fst,← Category.assoc,left_fst,Category.assoc,hu]) a) := by
  let τ := pullback.fst (lineBase K) (lineBase K) ≫ lineBase K
  let τ' := pullback.fst (lineBase L) (lineBase L) ≫ lineBase L
  let F := productMap (lineBase K) (lineBase K) u v hu hv
  let G := productMap (lineBase L) (lineBase L) (p1BaseMap a u) (p1BaseMap a v)
    (p1BaseMap_over a u) (p1BaseMap_over a v)
  have hF : F ≫ τ = τ := by
    dsimp [F,τ,productMap]
    rw [Category.assoc,← Category.assoc (rightMap (lineBase K) (lineBase K) v hv),
      right_fst,← Category.assoc,left_fst,Category.assoc,hu]
  have sq : IsPullback (p1PairProjection a) τ' τ a := p1Pair_square a
  exact scheme_dml_baseMap_of_square τ τ' a (p1PairProjection a) sq F G hF
    (by
      dsimp [G,τ',productMap]
      rw [Category.assoc,← Category.assoc (rightMap (lineBase L) (lineBase L)
        (p1BaseMap a v) (p1BaseMap_over a v)),right_fst,← Category.assoc,left_fst,
        Category.assoc,p1BaseMap_over])
    (p1Pair_comm a u v hu hv) h

end DML.Product
