import BranchOrderComparison
import FibreComparison
import RationalProductFibre

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

def fibrationLift {X B : Scheme.{0}} (p : X ⟶ B) (f : X ⟶ X) (g : B ⟶ B)
    (hf : f ≫ p = p ≫ g) : X ⟶ (pullback p g : Scheme) := pullback.lift f p hf

@[simp] theorem fibrationLift_fst {X B : Scheme.{0}} (p : X ⟶ B) (f : X ⟶ X) (g : B ⟶ B)
    (hf : f ≫ p = p ≫ g) : fibrationLift p f g hf ≫ pullback.fst p g = f :=
  pullback.lift_fst ..

@[simp] theorem fibrationLift_snd {X B : Scheme.{0}} (p : X ⟶ B) (f : X ⟶ X) (g : B ⟶ B)
    (hf : f ≫ p = p ≫ g) : fibrationLift p f g hf ≫ pullback.snd p g = p :=
  pullback.lift_snd ..

theorem fibrationLift_finite {X B : Scheme.{0}} (p : X ⟶ B) (f : X ⟶ X)
    [IsFinite f] (g : B ⟶ B) [IsFinite g] (hf : f ≫ p = p ≫ g) : IsFinite (fibrationLift p f g hf) := by
  have : IsFinite (fibrationLift p f g hf ≫ pullback.fst p g) := by rw [fibrationLift_fst]; infer_instance
  have : IsFinite (pullback.fst p g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p g).flip (inferInstance : IsFinite g)
  exact IsFinite.of_comp _ (pullback.fst p g)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_local_length {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (p : X ⟶ B) (hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] [Flat f] (g : B ⟶ B) [IsFinite g] [Flat g]
    (hf : f ≫ p = p ≫ g)
    [Flat (fibrationLift p f g hf)] (x : X) (hx : IsClosed {x}) :
    localLength f x = localLength (fibrationLift p f g hf) x * localLength g (p x) := by
  classical
  let w := fibrationLift p f g hf
  let a := pullback.fst p g
  let b := pullback.snd p g
  have ha : w ≫ a = f := fibrationLift_fst ..
  have hb : w ≫ b = p := fibrationLift_snd ..
  have hw : Flat w := inferInstance
  have hfx : IsClosed {f x} := image_closed f hx
  have := IsProjective.isProper π
  have : LocallyOfFiniteType π := inferInstance
  let i := pointOfClosedPoint π (f x) hfx
  have hi : i ≫ π = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id π i hi
  have hpi : (i ≫ p) ≫ ρ = 𝟙 _ := by rw [Category.assoc, hp, hi]
  have : IsClosedImmersion (i ≫ p) := isClosedImmersion_of_comp_eq_id ρ _ hpi
  have hix : ∃ k, i k = a (w x) := by
    refine ⟨(IsLocalRing.closedPoint K), ?_⟩
    rw [← Scheme.Hom.comp_apply, ha]
    exact pointOfClosedPoint_apply ..
  have sq : IsPullback b a g p := (IsPullback.of_hasPullback p g).flip
  have he : localLength a (w x) = localLength g (p x) := by
    have hh := fibre_pullback_le b a g p sq (w x) i hix
    rw [← Scheme.Hom.comp_apply w b x, hb] at hh
    exact hh
  calc
    localLength f x = localLength (w ≫ a) x := by rw [ha]
    _ = _ := by rw [fibre_length_comp a w x, he, mul_comm]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem finite_flat_point_card {K : Type} [Field K] [IsAlgClosed K]
    {X T : Scheme.{0}} (π : X ⟶ Sp K) [LocallyOfFiniteType π]
    (τ : T ⟶ Sp K) (w : X ⟶ T) [IsFinite w] [Flat w]
    (hw : w ≫ τ = π) {x : X} (hx : IsClosed {x})
    {ι : Type} [Fintype ι] (v : ι → X) (hv : ∀ i, w (v i) = w x)
    (hin : Function.Injective v) : Fintype.card ι ≤ w.finrank (w x) := by
  classical
  let j := pointOfClosedPoint π x hx
  let i := j ≫ w
  have hi : i ≫ τ = 𝟙 _ := by
    dsimp [i, j]
    rw [Category.assoc, hw, pointOfClosedPoint_comp]
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id τ i hi
  let k : Sp K := IsLocalRing.closedPoint K
  have hk : i k = w x := by
    dsimp [i, j]
    rw [pointOfClosedPoint_apply]
  let a := pullback.fst w i
  let b := pullback.snd w i
  have := b.finite_of_isFinite_field
  let _ := Fintype.ofFinite (pullback w i : Scheme)
  choose z hz hz' using fun t : ι =>
    Scheme.Pullback.exists_preimage_pullback (v t) k ((hv t).trans hk.symm)
  have hzj (t : ι) : a (z t) = v t := hz t
  have hzi : Function.Injective z := by
    intro t u h
    exact hin ((hzj t).symm.trans ((congrArg a h).trans (hzj u)))
  have hc : (Fintype.card (pullback w i : Scheme) : ℕ∞) ≤
      ∑ t : (pullback w i : Scheme), Module.length ((pullback w i).Os t) ((pullback w i).Os t) := by
    rw [show (Fintype.card (pullback w i : Scheme) : ℕ∞) = ∑ _t : (pullback w i : Scheme), (1:ℕ∞) by simp]
    exact Finset.sum_le_sum fun t _ => Order.one_le_iff_pos.mpr
      (Module.length_pos_iff.mpr inferInstance)
  rw [← b.finrank_field, Scheme.Hom.finrank_pullback_snd, hk] at hc
  have hc' : Fintype.card (pullback w i : Scheme) ≤ w.finrank (w x) := by
    exact_mod_cast hc
  exact (Fintype.card_le_of_injective z hzi).trans hc'

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_point_card {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} (π : X ⟶ Sp K) [LocallyOfFiniteType π]
    (ρ : B ⟶ Sp K) (p : X ⟶ B) (hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g]
    (hg : g ≫ ρ = ρ) (hf : f ≫ p = p ≫ g) [Flat (fibrationLift p f g hf)]
    {d : ℕ} {x : X} (hx : IsClosed {x})
    (hdeg : (fibrationLift p f g hf).finrank (fibrationLift p f g hf x) ≤ d)
    (v : Fin (d+1) → X) (hin : Function.Injective v)
    (hv : ∀ i, f (v i) = f x ∧ p (v i) = p x) : False := by
  classical
  have hvc (i : Fin (d+1)) : IsClosed {v i} :=
    IntegralFibers.reflects_closed f (v i) (by rw [(hv i).1]; exact image_closed f hx)
  let w := fibrationLift p f g hf
  have := fibrationLift_finite p f g hf
  let τ := pullback.snd p g ≫ ρ
  have hw : w ≫ τ = π := by dsimp [w, τ]; rw [← Category.assoc, fibrationLift_snd, hp]
  have hpoint (i : Fin (d+1)) : w (v i) = w x := by
    let a := pointOfClosedPoint π (v i) (hvc i)
    let b := pointOfClosedPoint π x hx
    have ha : a ≫ π = 𝟙 _ := pointOfClosedPoint_comp ..
    have hb : b ≫ π = 𝟙 _ := pointOfClosedPoint_comp ..
    have heq : a ≫ w = b ≫ w := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, fibrationLift_fst]
        apply DML.equal_on_sections π
        · rw [Category.assoc]
          have hh : f ≫ π = π := by rw [← hp, ← Category.assoc, hf, Category.assoc, hg]
          rw [hh, ha]
        · rw [Category.assoc]
          have hh : f ≫ π = π := by rw [← hp, ← Category.assoc, hf, Category.assoc, hg]
          rw [hh, hb]
        · exact ((congrArg f (pointOfClosedPoint_apply π (v i) (hvc i) (IsLocalRing.closedPoint K))).trans
            ((hv i).1.trans (congrArg f (pointOfClosedPoint_apply π x hx (IsLocalRing.closedPoint K))).symm))
      · rw [Category.assoc, Category.assoc, fibrationLift_snd]
        apply DML.equal_on_sections ρ
        · rw [Category.assoc, hp, ha]
        · rw [Category.assoc, hp, hb]
        · exact ((congrArg p (pointOfClosedPoint_apply π (v i) (hvc i) (IsLocalRing.closedPoint K))).trans
            ((hv i).2.trans (congrArg p (pointOfClosedPoint_apply π x hx (IsLocalRing.closedPoint K))).symm))
    have hh := congrArg (fun h : Sp K ⟶ (pullback p g : Scheme) => h (IsLocalRing.closedPoint K)) heq
    simpa only [Scheme.Hom.comp_apply, a, b, pointOfClosedPoint_apply] using hh
  have hh := finite_flat_point_card π τ w hw hx v hpoint hin
  change Fintype.card (Fin (d+1)) ≤ _ at hh
  rw [Fintype.card_fin] at hh
  exact (Nat.not_succ_le_self d) (hh.trans hdeg)

end DML.Ramification
