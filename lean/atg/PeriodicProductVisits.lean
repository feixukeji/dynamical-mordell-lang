import PeriodicCurveVisits
import RationalProductFibre

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

theorem curve_function_visits {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (hd : topologicalKrullDim X = 1) (f : X → X) (x : X)
    (W : Set X) (hW : IsClosed W) : DML.Visits f x W := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  by_cases hi : Function.Injective (fun n : ℕ => f^[n] x)
  · by_cases hw : W = univ
    · subst W
      exact ⟨1,by decide,Eventually.of_forall fun _ => iff_of_true (mem_univ _) (mem_univ _)⟩
    · exact DML.PeriodicTail.of_eventually_not
        (avoids_finite hi (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve hd hW hw).1)
  · obtain ⟨m,n,he,hn⟩ := Function.not_injective_iff.mp hi
    rcases lt_or_gt_of_ne hn with h|h
    · exact visits_of_repeat f x W h he
    · exact visits_of_repeat f x W h he.symm

theorem product_section_ext {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) {x y : (pullback π ρ : Scheme).pt K}
    (h₁ : (pullback.fst π ρ).pt x = (pullback.fst π ρ).pt y)
    (h₂ : (pullback.snd π ρ).pt x = (pullback.snd π ρ).pt y) : x = y := by
  apply Scheme.pt.ext
  apply pullback.hom_ext
  · exact congrArg Scheme.pt.hom h₁
  · exact congrArg Scheme.pt.hom h₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem product_visits_periodic_left {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective ρ]
    (dy : topologicalKrullDim Y = 1)
    (F : (pullback π ρ : Scheme) ⟶ (pullback π ρ : Scheme))
    (u : X ⟶ X) (v : Y ⟶ Y)
    (hc : F ≫ pullback.fst π ρ = pullback.fst π ρ ≫ u)
    (hc' : F ≫ pullback.snd π ρ = pullback.snd π ρ ≫ v)
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ)
    (x : (pullback π ρ : Scheme).pt K) (hx : x.hom ≫ (pullback.fst π ρ ≫ π) = 𝟙 _)
    {d : ℕ} (hd : 0 < d)
    (hper : (u.pt^[d]) ((pullback.fst π ρ).pt x) = (pullback.fst π ρ).pt x)
    (W : Set (pullback π ρ : Scheme)) (hW : IsClosed W) : DML.Visits F x.support W := by
  classical
  let p := pullback.fst π ρ
  let r := pullback.snd π ρ
  have hsc : Function.Semiconj (Scheme.pt.support (X := (pullback π ρ : Scheme)) (A := K))
      F.pt F := fun z => Scheme.pt.support_pt F z
  have hpx : (p.pt x).hom ≫ π = 𝟙 _ := hx
  have hrx : (r.pt x).hom ≫ ρ = 𝟙 _ := by
    change (x.hom ≫ r) ≫ ρ = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact hx
  apply DML.Visits.of_classes hd
  intro i
  let y := (F.pt^[i.val]) x
  let a := p.pt y
  let b := r.pt y
  have hya : a = (u.pt^[i.val]) (p.pt x) := section_projection_iterate p F u hc x i.val
  have ha : a.hom ≫ π = 𝟙 _ := by
    rw [hya]
    exact section_orbit_over π u hu (p.pt x) hpx _
  have hfix : (u.pt^[d]) a = a := by
    rw [hya, ← iterate_add_apply, Nat.add_comm d i.val, iterate_add_apply, hper]
  let s : Y ⟶ (pullback π ρ : Scheme) :=
    pullback.lift (ρ ≫ a.hom) (𝟙 _) (by rw [Category.assoc,ha,Category.comp_id,Category.id_comp])
  have hs₁ : s ≫ p = ρ ≫ a.hom := pullback.lift_fst ..
  have hs₂ : s ≫ r = 𝟙 _ := pullback.lift_snd ..
  have hpt (k : ℕ) : (((F.pt^[d])^[k]) y) = s.pt (((v.pt^[d])^[k]) b) := by
    have hl (k : ℕ) : p.pt (((F.pt^[d])^[k]) y) = a := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ← iterate_mul, section_projection_iterate p F u hc,
          iterate_mul, ih, hfix]
    have hh (k : ℕ) : r.pt (((F.pt^[d])^[k]) y) = ((v.pt^[d])^[k]) b := by
      rw [← iterate_mul, section_projection_iterate r F v hc', iterate_mul]
    have hb (k : ℕ) : ((((v.pt^[d])^[k]) b)).hom ≫ ρ = 𝟙 _ := by
      rw [← iterate_mul]
      exact section_orbit_over ρ v hv b (by
        dsimp [b,y]
        change (((F.pt^[i.val]) x).hom ≫ r) ≫ ρ = _
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        exact section_orbit_over (p ≫ π) F (by
          rw [← Category.assoc,hc,Category.assoc,hu]) x hx _) _
    apply product_section_ext π ρ
    · change p.pt (((F.pt^[d])^[k]) y) = p.pt (s.pt (((v.pt^[d])^[k]) b))
      rw [hl]
      apply Scheme.pt.ext
      change a.hom = ((((v.pt^[d])^[k]) b).hom ≫ s) ≫ p
      rw [Category.assoc,hs₁,← Category.assoc,hb,Category.id_comp]
    · change r.pt (((F.pt^[d])^[k]) y) = r.pt (s.pt (((v.pt^[d])^[k]) b))
      rw [hh]
      apply Scheme.pt.ext
      change _ = ((((v.pt^[d])^[k]) b).hom ≫ s) ≫ r
      rw [Category.assoc,hs₂,Category.comp_id]
  have hvsc : Function.Semiconj (Scheme.pt.support (X := Y) (A := K)) v.pt v :=
    fun z => Scheme.pt.support_pt v z
  have heq (k : ℕ) : (((⇑F)^[d])^[k]) ((⇑F)^[i.val] x.support) =
      s ((((⇑v)^[d])^[k]) b.support) := by
    rw [← hsc.iterate_right i.val x]
    change (((⇑F)^[d])^[k]) y.support = _
    rw [← (hsc.iterate_right d).iterate_right k y,
      ← (hvsc.iterate_right d).iterate_right k b]
    exact (congrArg Scheme.pt.support (hpt k)).trans (Scheme.pt.support_pt s _)
  have hh := curve_function_visits ρ dy ((⇑v)^[d]) b.support (s ⁻¹' W) (hW.preimage s.continuous)
  change DML.Visits ((⇑F)^[d]) ((⇑F)^[i.val] x.support) W
  simpa only [DML.Visits, heq, mem_preimage] using hh

end DML.Product
