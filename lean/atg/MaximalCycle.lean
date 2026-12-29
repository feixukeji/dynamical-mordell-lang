module

public import MaximalFibre

/-! The exceptional set selected by the rate alone is finite and
totally invariant. Moving to the next point of the cycle costs at most
one extra return. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Topology IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Extension

variable {X : Scheme.{0}} (f : X ⟶ X)

theorem order_slide {z : X} {a : ℕ} (ha : 0 < a) (hfix : (⇑f)^[a] z = z)
    (k n : ℕ) (hk : localIdeal (morphismIterate f a) z k ≤ maximalIdeal (X.Os z)^n) :
    localIdeal (morphismIterate f a) (f z) (k+1) ≤ maximalIdeal (X.Os (f z))^n := by
  let p := morphismIterate f (a-1)
  let g := morphismIterate f a
  have he : p (f z) = z := by
    rw [show p = morphismIterate f (a-1) from rfl,iterate_apply,
      ← Function.iterate_succ_apply, show (a-1).succ = a by omega,hfix]
  have eq : morphismIterate g (k+1) = p ≫ morphismIterate g k ≫ f := by
    unfold g p
    rw [morphismIterate,iterate_mul_hom,← Category.assoc,iterate_add_hom,iterate_add_hom,
      ← show morphismIterate f (a-1+a*k+1) = morphismIterate f (a-1+a*k) ≫ f from rfl,
      show a-1+a*k+1 = a*k+a by omega]
  have hb : fibreIdeal (morphismIterate g k) (p (f z)) ≤ maximalIdeal (X.Os (p (f z)))^n := by
    rw [he]; exact hk
  change fibreIdeal (morphismIterate g (k+1)) (f z) ≤ _
  rw [eq,fibre_comp,fibre_comp]
  have ht : fibreIdeal f (morphismIterate g k (p (f z))) ≤
      maximalIdeal (X.Os (morphismIterate g k (p (f z)))) := map_maximalIdeal_le _
  refine (Ideal.map_mono ((Ideal.map_mono ht).trans hb)).trans ?_
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono (map_maximalIdeal_le _) _

variable {K : Type} [Field K] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    [IsFinite f] [IsDominant f] [Flat f] {d : ℕ} (hd : 1 < d) (hr : coverDegree f ≤ d^2)
include π dim hd hr

theorem maximal_iff {z : X} :
    z ∈ maximalCycles f d ↔ IsClosed {z} ∧ ∃ a : ℕ, 0 < a ∧ (⇑f)^[a] z = z ∧
      MaximalAttraction (morphismIterate f a) z (d^a) := by
  constructor
  · rintro ⟨hc,a,h,he,_,ht⟩
    exact ⟨hc,a,h,he,ht⟩
  rintro ⟨hc,a,h,he,ht⟩
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := iterate_dominant f a
  obtain ⟨_,_⟩ := finite_flat_iterate f a
  have hr' : coverDegree (morphismIterate f a) ≤ (d^a)^2 := by
    rw [degree_iterate f a,← pow_mul,Nat.mul_comm a 2,pow_mul]
    exact Nat.pow_le_pow_left hr _
  have eq := maximal_singleton π dim _ hc (one_lt_pow₀ hd h.ne') hr'
    ((iterate_apply f a z).trans he) ht
  exact ⟨hc,a,h,he,fun y hy => eq.le (show morphismIterate f a y = z from
    (iterate_apply f a y).trans hy),ht⟩

theorem maximal_forward {z : X} (hz : z ∈ maximalCycles f d) :
    f z ∈ maximalCycles f d := by
  obtain ⟨hc,a,ha,he,_,ht⟩ := hz
  have hc' := image_closed f hc
  have he' : (⇑f)^[a] (f z) = f z := by
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',he]
  apply (maximal_iff f π dim hd hr).mpr
  refine ⟨hc',a,ha,he',?_⟩
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := iterate_dominant f a
  obtain ⟨_,_⟩ := finite_flat_iterate f a
  let g := morphismIterate f a
  have hg : g z = z := (iterate_apply f a z).trans he
  have hg' : g (f z) = f z := (iterate_apply f a (f z)).trans he'
  have hr' : coverDegree g ≤ (d^a)^2 := by
    rw [degree_iterate f a,← pow_mul,Nat.mul_comm a 2,pow_mul]
    exact Nat.pow_le_pow_left hr _
  by_contra hn
  obtain ⟨b,hb,hlt,hu⟩ := exists_bound_of_not_tendsto _ _ (one_lt_pow₀ hd ha.ne')
    (one_le_attract π dim g hc' hg' hr') (attract_mul_le π dim g hc' hg' hr')
    (attract_le π dim g hc' hg' (one_lt_pow₀ hd ha.ne') hr') hn
  apply ht.no_gap (C := b) hb hlt
  intro k
  have hle : attract g z k ≤ attract g (f z) (k+1) :=
    le_attract π dim g hc' hg' hr' (order_slide f ha he k _
      (localIdeal_le_attract π dim g hc hg hr' k))
  rw [← pow_succ']
  exact (Nat.cast_le.mpr hle).trans (hu _ (Nat.succ_pos k))

theorem maximal_invariant : (⇑f) ⁻¹' maximalCycles f d = maximalCycles f d := by
  ext z
  refine ⟨fun h => ?_,fun h => maximal_forward f π dim hd hr h⟩
  have hz := exceptional_back f (maximal_subset f d h)
  obtain ⟨_,a,ha,he,_⟩ := hz
  have h' : (⇑f)^[a-1] (f z) ∈ maximalCycles f d :=
    Set.MapsTo.iterate (show MapsTo (⇑f) (maximalCycles f d) (maximalCycles f d)
      from fun _ h => maximal_forward f π dim hd hr h) _ h
  rwa [← Function.iterate_succ_apply,show (a-1).succ = a by omega,he] at h'

end DML.Ramification
