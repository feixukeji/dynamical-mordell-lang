module

public import ZeroSamples

/-! Compare equations over the ground field and over its algebraic
closure by restricting to the same reduced geometric curve. -/
@[expose] public noncomputable section
namespace DML.Equations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)

def overPoint (x : X.pt (AlgebraicClosure K)) (h : x.hom ≫ π = geomBase K) :
    (geom π).pt (AlgebraicClosure K) :=
  ⟨pullback.lift x.hom (𝟙 _) (h.trans (Category.id_comp _).symm)⟩

theorem over_fst {x : X.pt (AlgebraicClosure K)} (h : x.hom ≫ π = geomBase K) :
    (geomProj π).pt (overPoint π x h) = x := Scheme.pt.ext (pullback.lift_fst ..)

theorem over_snd {x : X.pt (AlgebraicClosure K)} (h : x.hom ≫ π = geomBase K) :
    (overPoint π x h).hom ≫ geomπ π = 𝟙 _ := pullback.lift_snd ..

theorem over_support {x : X.pt (AlgebraicClosure K)} (h : x.hom ≫ π = geomBase K) :
    geomProj π (overPoint π x h).support = x.support := by
  rw [← Scheme.pt.support_pt,over_fst]

variable {n m B : ℕ} [IsProjective π]
    (s : Fin n → X.Raw) {H : X.Line} (hs : ∀ j, (H^m).Reg (s j))

include hs in
theorem algebraic_test (x : geom π) (hx : Order.height x = 1)
    (hd : weight ((geomProj π).lineMap H) x ≤ B)
    (p : Fin (m*B+1) → X.pt (AlgebraicClosure K))
    (hp : ∀ i, (p i).hom ≫ π = geomBase K)
    (hsup : ∀ i, (overPoint π (p i) (hp i)).support ∈ closure {x})
    (hi : Function.Injective fun i => (p i).support) (c : Fin n → AlgebraicClosure K) :
    Solves (fun i j => (p i).eval (s j)) c ↔
      (incl x).rawMap (combination (geomπ π) (fun j => (geomProj π).rawMap (s j)) c) = 0 := by
  let a := fun i => overPoint π (p i) (hp i)
  have hreg (j) : ((geomProj π).lineMap H ^ m).Reg ((geomProj π).rawMap (s j)) := by
    rw [← map_pow]
    exact (hs j).pull _
  have inj : Function.Injective (fun i => (a i).support) := fun i j e =>
    hi ((over_support π (hp i)).symm.trans
      ((congrArg (geomProj π) e).trans (over_support π (hp j))))
  have := IsProjective.of_isPullback (IsPullback.of_hasPullback π (geomBase K))
    (inferInstance : IsProjective π)
  rw [← zero_on_curve (geomπ π) x hx hd (reg_combination _ _ hreg c) a hsup inj]
  unfold Solves
  apply forall_congr'
  intro i
  rw [evaluate _ _ _ (a i) (over_snd π (hp i))]
  simp only [a,← Scheme.pt.eval_pt,over_fst]

include hs in
theorem compare_samples (x : geom π) (hx : Order.height x = 1)
    (hd : weight ((geomProj π).lineMap H) x ≤ B) {Z : Set X}
    (hz : closure {x} = geomProj π ⁻¹' Z)
    (u : Fin (m*B+1) → X.pt K) (hu : ∀ i, (u i).hom ≫ π = 𝟙 _)
    (huz : ∀ i, (u i).support ∈ Z) (hui : Function.Injective fun i => (u i).support)
    (p : Fin (m*B+1) → X.pt (AlgebraicClosure K))
    (hp : ∀ i, (p i).hom ≫ π = geomBase K)
    (hpz : ∀ i, (p i).support ∈ Z) (hpi : Function.Injective fun i => (p i).support)
    (c : Fin n → AlgebraicClosure K) :
    Solves (liftRows (algebraMap K (AlgebraicClosure K)) (fun i j => (u i).eval (s j))) c ↔
      Solves (fun i j => (p i).eval (s j)) c := by
  let σ := algebraMap K (AlgebraicClosure K)
  let v := fun i => (u i).map σ
  have hv (i) : (v i).hom ≫ π = geomBase K := by
    change (Sp.map σ ≫ (u i).hom) ≫ π = _
    rw [Category.assoc,hu,Category.comp_id]
  have hvz (i) : (overPoint π (v i) (hv i)).support ∈ closure {x} := by
    rw [hz,mem_preimage,over_support,show v i = (u i).map σ from rfl,Scheme.pt.support_map]
    exact huz _
  have inj : Function.Injective (fun i => (v i).support) := by
    simpa only [v,Scheme.pt.support_map] using hui
  have hy (i) : (overPoint π (p i) (hp i)).support ∈ closure {x} := by
    rw [hz,mem_preimage,over_support]
    exact hpz _
  have h := (algebraic_test π s hs x hx hd v hv hvz inj c).trans
    (algebraic_test π s hs x hx hd p hp hy hpi c).symm
  unfold liftRows
  simpa only [v,σ,Scheme.pt.eval_map] using h

end DML.Equations
