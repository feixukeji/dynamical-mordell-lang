import PeriodicProductVisits

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

def swapProduct {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) : (pullback π ρ : Scheme) ≅ (pullback ρ π : Scheme) where
  hom := pullback.lift (pullback.snd π ρ) (pullback.fst π ρ) pullback.condition.symm
  inv := pullback.lift (pullback.snd ρ π) (pullback.fst ρ π) pullback.condition.symm
  hom_inv_id := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, Category.id_comp]

@[simp] theorem swapProduct_fst {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) :
    (swapProduct π ρ).hom ≫ pullback.fst ρ π = pullback.snd π ρ := pullback.lift_fst ..
@[simp] theorem swapProduct_snd {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) :
    (swapProduct π ρ).hom ≫ pullback.snd ρ π = pullback.fst π ρ := pullback.lift_snd ..
@[simp] theorem swapProduct_inv_fst {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) :
    (swapProduct π ρ).inv ≫ pullback.fst π ρ = pullback.snd ρ π := pullback.lift_fst ..
@[simp] theorem swapProduct_inv_snd {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) :
    (swapProduct π ρ).inv ≫ pullback.snd π ρ = pullback.fst ρ π := pullback.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem product_visits_periodic_right {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π]
    (dx : topologicalKrullDim X = 1)
    (F : (pullback π ρ : Scheme) ⟶ (pullback π ρ : Scheme))
    (u : X ⟶ X) (v : Y ⟶ Y)
    (hc : F ≫ pullback.fst π ρ = pullback.fst π ρ ≫ u)
    (hc' : F ≫ pullback.snd π ρ = pullback.snd π ρ ≫ v)
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ)
    (x : (pullback π ρ : Scheme).pt K) (hx : x.hom ≫ (pullback.fst π ρ ≫ π) = 𝟙 _)
    {d : ℕ} (hd : 0 < d)
    (hper : (v.pt^[d]) ((pullback.snd π ρ).pt x) = (pullback.snd π ρ).pt x)
    (W : Set (pullback π ρ : Scheme)) (hW : IsClosed W) : DML.Visits F x.support W := by
  classical
  let e := swapProduct π ρ
  let G := e.inv ≫ F ≫ e.hom
  have hcomm : G ≫ e.inv = e.inv ≫ F := by
    dsimp [G]
    rw [Category.assoc,Category.assoc,e.hom_inv_id,Category.comp_id]
  have h₁ : G ≫ pullback.fst ρ π = pullback.fst ρ π ≫ v := by
    change (swapProduct π ρ).inv ≫ (F ≫ ((swapProduct π ρ).hom ≫ pullback.fst ρ π)) = _
    rw [swapProduct_fst,hc',← Category.assoc,swapProduct_inv_snd]
  have h₂ : G ≫ pullback.snd ρ π = pullback.snd ρ π ≫ u := by
    change (swapProduct π ρ).inv ≫ (F ≫ ((swapProduct π ρ).hom ≫ pullback.snd ρ π)) = _
    rw [swapProduct_snd,hc,← Category.assoc,swapProduct_inv_fst]
  let y := e.hom.pt x
  have hy : y.hom ≫ (pullback.fst ρ π ≫ ρ) = 𝟙 _ := by
    change (x.hom ≫ e.hom) ≫ _ = _
    rw [Category.assoc,← Category.assoc e.hom,swapProduct_fst]
    rw [pullback.condition.symm]
    exact hx
  have hy' : (v.pt^[d]) ((pullback.fst ρ π).pt y) = (pullback.fst ρ π).pt y := by
    have he : (pullback.fst ρ π).pt y = (pullback.snd π ρ).pt x := by
      apply Scheme.pt.ext
      exact congrArg (fun h => x.hom ≫ h) (swapProduct_fst π ρ)
    rw [he]
    exact hper
  have hh := product_visits_periodic_left ρ π dx G v u h₁ h₂ hv hu y hy hd hy'
    (⇑e.inv ⁻¹' W) (hW.preimage e.inv.continuous)
  have hv' := (DML.lift_visits e.inv hcomm y.support W).mp hh
  have he : e.inv y.support = x.support := by
    rw [← Scheme.pt.support_pt]
    have : e.inv.pt y = x := by
      apply Scheme.pt.ext
      change (x.hom ≫ e.hom) ≫ e.inv = x.hom
      rw [Category.assoc,e.hom_inv_id,Category.comp_id]
    rw [this]
  rwa [he] at hv'

end DML.Product
