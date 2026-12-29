module

public import GeometricSamples

/-! The ground-field equation obtained from a sufficiently large
sample cuts out a proper closed set containing the entire layer. -/
@[expose] public noncomputable section
namespace DML.Equations
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    {n m B : ℕ} (s : Fin n → X.Raw) {H : X.Line} (hs : ∀ j, (H^m).Reg (s j))

include hs in
theorem cut_layer (x : geom π) (hx : Order.height x = 1)
    (hd : weight ((geomProj π).lineMap H) x ≤ B) {Z : Set X}
    (hz : closure {x} = geomProj π ⁻¹' Z)
    (u : Fin (m*B+1) → X.pt K) (hu : ∀ i, (u i).hom ≫ π = 𝟙 _)
    (huz : ∀ i, (u i).support ∈ Z) (hui : Function.Injective fun i => (u i).support)
    {c : Fin n → K} (h : Solves (fun i j => (u i).eval (s j)) c) :
    Z ⊆ (X.unitOpen (combination π s c) : Set X)ᶜ := by
  let r := geomProj π
  let σ := algebraMap K (AlgebraicClosure K)
  let v := fun i => (u i).map σ
  have hv (i) : (v i).hom ≫ π = geomBase K := by
    change (Sp.map σ ≫ (u i).hom) ≫ π = _
    rw [Category.assoc,hu,Category.comp_id]
  let w i := overPoint π (v i) (hv i)
  have he (i) : r (w i).support = (u i).support :=
    (over_support π (hv i)).trans ((u i).support_map σ)
  have hwz (i) : (w i).support ∈ closure {x} := by
    rw [hz,mem_preimage,he]
    exact huz _
  have inj : Function.Injective (fun i => (w i).support) := fun i j e =>
    hui ((he i).symm.trans ((congrArg r e).trans (he j)))
  let b := combination π s c
  have hreg : (r.lineMap H ^ m).Reg (r.rawMap b) := by
    rw [← map_pow]
    exact (reg_combination π s hs c).pull _
  have := IsProjective.of_isPullback (IsPullback.of_hasPullback π (geomBase K))
    (inferInstance : IsProjective π)
  have zero : (incl x).rawMap (r.rawMap b) = 0 := by
    apply (zero_on_curve (geomπ π) x hx hd hreg w hwz inj).mp
    intro i
    rw [← Scheme.pt.eval_pt,show r.pt (w i) = v i from over_fst π (hv i)]
    unfold v b
    rw [Scheme.pt.eval_map,evaluate _ _ _ _ (hu i),h,map_zero]
  intro y hy hu
  obtain ⟨z,rfl⟩ := (geomProj π).surjective y
  have hz' : z ∈ closure {x} := hz.ge hy
  obtain ⟨a,rfl⟩ := (locus_range x).ge hz'
  have hunit : IsUnit (b (r (incl x a))) := X.isUnit_of_mem_unitOpen hu
  have hh := ((incl x).isUnit_rawMap _ a).mpr ((r.isUnit_rawMap _ _).mpr hunit)
  exact hh.ne_zero (congrFun zero a)

theorem proper_cut [AlgebraicGeometry.IsIntegral X] {L : X.Line} {s : X.Raw}
    (hs : L.Reg s) (hn : s ≠ 0) : (X.unitOpen s : Set X)ᶜ ≠ univ := by
  intro he
  exact (he.ge (mem_univ (genericPoint X))) (hs.mem_unitOpen.mpr (Numerical.gen_unit_of_ne hs hn))

end DML.Equations
