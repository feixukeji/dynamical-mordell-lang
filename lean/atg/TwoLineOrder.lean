import ExcludeFullCentre

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

private theorem twoLine_fixed_raw {X : Scheme.{0}} (f : X ⟶ X) {p : X} (hfix : f p = p)
    (s : X.Raw) : fixedStalk f hfix (s p) = f.rawMap s p := by
  have aux (q : X) (hq : f p = q) : f.mapOs' p q hq (s q) = f.rawMap s p := by
    subst q
    rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.rawMap_apply]
  exact aux p hfix

set_option backward.isDefEq.respectTransparency false in
theorem two_line_order {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m : Line K) (hne : l.carrier ≠ m.carrier)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (hm : (⇑f) ⁻¹' m.carrier = m.carrier)
    {p : space K} (hc : IsClosed {p}) (hpl : p ∈ l.carrier)
    (hpm : p ∈ m.carrier) (hfix : f p = p) :
    localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d := by
  classical
  obtain ⟨s,u,hs,hsl,hsp⟩ := line_pull_power hf hd hp l hl
  obtain ⟨t,v,ht,htm,htp⟩ := line_pull_power hf hd hp m hm
  let M := maximalIdeal ((space K).Os p)
  let φ := fixedStalk f hfix
  have hM : M = Ideal.span {s p} ⊔ Ideal.span {t p} :=
    line_pair_germs l m hne hc hpl hpm hs ht hsl htm
  have hs' : (Ideal.span {s p}).map φ ≤ M^d := by
    rw [Ideal.map_span, Set.image_singleton]
    apply Ideal.span_le.mpr
    rintro _ rfl
    change fixedStalk f hfix (s p) ∈ _
    rw [twoLine_fixed_raw f hfix, hsp]
    exact (M^d).mul_mem_left _ (Ideal.pow_mem_pow (mem_nonunits_iff.mpr ((hsl p).mpr hpl)) _)
  have ht' : (Ideal.span {t p}).map φ ≤ M^d := by
    rw [Ideal.map_span, Set.image_singleton]
    apply Ideal.span_le.mpr
    rintro _ rfl
    change fixedStalk f hfix (t p) ∈ _
    rw [twoLine_fixed_raw f hfix, htp]
    exact (M^d).mul_mem_left _ (Ideal.pow_mem_pow (mem_nonunits_iff.mpr ((htm p).mpr hpm)) _)
  have hle : M.map φ ≤ M^d := by
    nth_rw 1 [hM]
    rw [Ideal.map_sup]
    exact sup_le hs' ht'
  have hh := (fixedStalk_ideal f hfix).symm ▸ hle
  change DML.Extension.fibreIdeal (morphismIterate f 1) p ≤ _
  simpa only [morphismIterate, Category.id_comp] using hh

theorem two_line_iterate_order {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m : Line K) (hne : l.carrier ≠ m.carrier)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    {p : space K} (hc : IsClosed {p}) (hpl : p ∈ l.carrier)
    (hpm : p ∈ m.carrier) (hfix : f p = p) (n : ℕ) (hn : 0 < n)
    (hm : (⇑(morphismIterate f n)) ⁻¹' m.carrier = m.carrier) :
    localIdeal f p n ≤ maximalIdeal ((space K).Os p)^(d^n) := by
  classical
  have := integral K
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K)
    (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  have := iterate_dominant f n
  have hfix' : morphismIterate f n p = p :=
    (iterate_apply f n p).trans (Function.iterate_fixed hfix n)
  have hh := two_line_order (iterate_over f _ hf n) (one_lt_pow₀ hd hn.ne')
    (polarized_iterate f hp n) l m hne (line_invariant_iterate l f hl n) hm
    hc hpl hpm hfix'
  change DML.Extension.fibreIdeal (morphismIterate (morphismIterate f n) 1) p ≤ _ at hh
  rw [iterate_mul_hom, mul_one] at hh
  exact hh

end DML.ProjectivePlane
