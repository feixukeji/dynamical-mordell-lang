module

public import PrimeCurve

/-! Lemma late for a smooth projective surface: a numerical
polarization suffices. On the chosen late image, at most d distinct
geometric last preimages can come from the preceding prime. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order TopologicalSpace Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{0}} (π : X ⟶ Sp k) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ}
    (hpol : numClass (f.lineMap H) = (d : ℤ) • numClass H)

include π hf ha hpol in
theorem step_bound (x : X) (hx : height x = 1)
    {Ω : Type} [Field Ω] (y : X.pt Ω) (hy : y.support = f x)
    {r : ℕ} (a : Fin r → X.pt Ω) (hi : Function.Injective a)
    (hs : ∀ i, (a i).support = x) (he : ∀ i, f.pt (a i) = y) :
    (r : ℤ) * weight H (f x) ≤ (d : ℤ) * weight H x := by
  have := IsProjective.isProper π
  obtain ⟨g,hfin,hdom,hg⟩ := between x f
  choose b hb using fun i => lift_locus x (a i) (hs i)
  obtain ⟨w,hw⟩ := lift_locus (f x) y hy
  have hgen : w.support = genericPoint (locus (f x)) := by
    apply (incl (f x)).isEmbedding.injective
    rw [locus_generic,← Scheme.pt.support_pt,hw,hy]
  have hbi : Function.Injective b := fun i j hij =>
    hi ((hb i).symm.trans ((congrArg (incl x).pt hij).trans (hb j)))
  have hbw (i) : g.pt (b i) = w := by
    apply (incl (f x)).pt_injective
    rw [← Scheme.pt.pt_comp,hg,Scheme.pt.pt_comp,hb,he,hw]
  let q := incl (f x) ≫ π
  have := IsProjective.of_isClosedImmersion (incl (f x))
  have : IsProjective q := IsProjective.comp _ _
  have : IsProjective (g ≫ q) := by
    unfold q
    rw [← Category.assoc,hg,Category.assoc,hf]
    have := IsProjective.of_isClosedImmersion (incl x)
    exact IsProjective.comp _ _
  have hfy : height (f x) = 1 := (height_image π f x).trans hx
  have h := geometric_fiber_bound q (locus_dim x hx) (locus_dim (f x) hfy)
    g (ha.pull_affine (incl (f x))) w hgen b hbi hbw
  change _ ≤ degree ((g.lineMap.comp (incl (f x)).lineMap) H) at h
  rw [← Scheme.Hom.comp_lineMap,hg,Scheme.Hom.comp_lineMap] at h
  have e := degree_eq_mul (locus_dim x hx) (numClass_restrict (incl x) hpol)
  exact h.trans_eq e

/-- The entire bound is uniform over extensions of the residue
field of the generic point of the target curve. -/
def Few (f : X ⟶ X) (x : X) (d : ℕ) : Prop :=
  ∀ {Ω : Type} [Field Ω] (y : X.pt Ω), y.support = f x →
    ∀ {r : ℕ} (a : Fin r → X.pt Ω), Function.Injective a →
      (∀ i, (a i).support = x) → (∀ i, f.pt (a i) = y) → r ≤ d

variable [AlgebraicGeometry.IsIntegral X] [Smooth π] [IsDominant f]
    (hd : topologicalKrullDim X = 2)

include π hf ha hpol hd in
theorem late (x : X) (hx : height x = 1)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x)) :
    ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ Late f x n ∧ Few f ((⇑f)^[n] x) d := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  let B (n : ℕ) := (⇑f)^[n] x
  have hB (n) : height (B n) = 1 := (height_iterate π f x n).trans hx
  have hp (n) := weight_pos (B n) π (hB n) ha
  apply ((often_rises (fun n => (weight H (B n)).toNat)).and_eventually
    ((eventually_ge_atTop 1).and (eventually_late π hd f hf x hx hi))).mono
  rintro n ⟨hr,hn,hl⟩
  refine ⟨hn,hl,?_⟩
  intro Ω _ y hy r a hinj hs he
  have e : weight H (B n) ≤ weight H (f (B n)) := by
    have eq : f (B n) = B (n+1) := (iterate_succ_apply' _ _ _).symm
    rw [eq]
    have := hp n
    have := hp (n+1)
    omega
  have le := step_bound π f hf ha hpol (B n) (hB n) y hy a hinj hs he
  have hh := (mul_le_mul_of_nonneg_left e (Int.natCast_nonneg r)).trans le
  exact_mod_cast (mul_le_mul_iff_left₀ (hp n)).mp hh

end DML.Ramification
