import BoundarySystem
import AlternatingDependence
import SingletonGeometry

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function MvPolynomial IsLocalRing DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem system_two_label_arithmetic {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (S : BoundarySystem f l d hl) (p : BoundaryLabel f l)
    (hpq : p ≠ labelStep hl p)
    (hb0 : S.σ p (S.b p) = 0) (hb : S.σ (labelStep hl p) (S.b (labelStep hl p)) ≠ 0)
    (hper : ∃ n : ℕ, 0 < n ∧ ∃ j : BoundaryLabel f l,
      (S.step)^[n] (0,j) = (0,j)) :
    let q := labelStep hl p
    let a := S.σ q (S.a q)
    let b := S.σ q (S.b q)
    let u := S.σ q (S.u.val q.val)
    let A := S.σ p (S.a p)
    let v := S.σ p (S.u.val p.val)
    let c := a*b^(d*d-1)/(v*u^d/A^d)
    IsIntegral ℤ c ∧ IsIntegral ℤ c⁻¹ ∧
      ∀ r : ℚ, c = algebraMap ℚ K r → c = -1 := by
  classical
  dsimp only
  let q := labelStep hl p
  let a := S.σ q (S.a q)
  let b := S.σ q (S.b q)
  let u := S.σ q (S.u.val q.val)
  let A := S.σ p (S.a p)
  let v := S.σ p (S.u.val p.val)
  let P : K → K := fun x => (A*x)^d/v
  let Q : K → K := fun x => (a*x+b)^d/u
  let label : BoundaryLabel f l → Fin 2 := fun t => if t = p then 0 else 1
  have hqp : q ≠ p := Ne.symm hpq
  have hstep : labelStep hl q = p := labelStep_square hf hd hp hl p
  have hsc : Semiconj (fun x : K × BoundaryLabel f l => (x.1,label x.2))
      (S.step) (alternatingStep P Q) := by
    rintro ⟨x,j⟩
    rcases two_label_cap hf hd hp l hl p hpq j with hj | hj
    · subst j
      simp [BoundarySystem.step,systemStep,alternatingStep,label,P,A,v,hb0]
      exact hpq.symm
    · subst j
      change ((S.residue q x), label (labelStep hl q)) =
        alternatingStep P Q (x,label q)
      simp [BoundarySystem.residue,alternatingStep,label,hqp,hstep,Q,a,b,u]
  obtain ⟨n,hn,j,hj⟩ := hper
  have hh := (hsc.iterate_right n) (0,j)
  rw [hj] at hh
  have hper' : ∃ n : ℕ, 0 < n ∧ ∃ j : Fin 2, (alternatingStep P Q)^[n] (0,j) = (0,j) :=
    ⟨n,hn,label j,hh.symm⟩
  have ha : a ≠ 0 := (S.unitA q |>.map (S.σ q)).ne_zero
  have hA : A ≠ 0 := (S.unitA p |>.map (S.σ p)).ne_zero
  have hu : u ≠ 0 := (S.u.isUnit.map (Pi.evalRingHom _ q.val) |>.map (S.σ q)).ne_zero
  have hv : v ≠ 0 := (S.u.isUnit.map (Pi.evalRingHom _ p.val) |>.map (S.σ p)).ne_zero
  have h := alternating_arithmetic hd ha hb hu hA hv hper'
  exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩


set_option backward.isDefEq.respectTransparency false in
theorem system_two_label_dependence {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (S : BoundarySystem f l d hl) (p : BoundaryLabel f l)
    (hpq : p ≠ labelStep hl p)
    (hb0 : S.σ p (S.b p) ≠ 0) (hb : S.σ (labelStep hl p) (S.b (labelStep hl p)) ≠ 0)
    (hper : ∃ n : ℕ, 0 < n ∧ ∃ j : BoundaryLabel f l,
      (S.step)^[n] (0,j) = (0,j)) :
    let q := labelStep hl p
    let a := S.σ q (S.a q)
    let b := S.σ q (S.b q)
    let u := S.σ q (S.u.val q.val)
    let A := S.σ p (S.a p)
    let v := S.σ p (S.u.val p.val)
    let B₀ := S.σ p (S.b p)
    let c := a*B₀^d/(b*v)
    let C := A*b^d/(B₀*u)
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ constantCoeff P = 1 ∧
      (aeval ![c,C] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) P = 0 := by
  classical
  dsimp only
  let q := labelStep hl p
  let a := S.σ q (S.a q)
  let b := S.σ q (S.b q)
  let u := S.σ q (S.u.val q.val)
  let A := S.σ p (S.a p)
  let v := S.σ p (S.u.val p.val)
  let P : K → K := fun x => (A*x+S.σ p (S.b p))^d/v
  let Q : K → K := fun x => (a*x+b)^d/u
  let label : BoundaryLabel f l → Fin 2 := fun t => if t = p then 0 else 1
  have hqp : q ≠ p := Ne.symm hpq
  have hstep : labelStep hl q = p := labelStep_square hf hd hp hl p
  have hsc : Semiconj (fun x : K × BoundaryLabel f l => (x.1,label x.2))
      (S.step) (alternatingStep P Q) := by
    rintro ⟨x,j⟩
    rcases two_label_cap hf hd hp l hl p hpq j with hj | hj
    · subst j
      simp [BoundarySystem.step,systemStep,alternatingStep,label,P,A,v]
      exact hpq.symm
    · subst j
      change ((S.residue q x), label (labelStep hl q)) =
        alternatingStep P Q (x,label q)
      simp [BoundarySystem.residue,alternatingStep,label,hqp,hstep,Q,a,b,u]
  obtain ⟨n,hn,j,hj⟩ := hper
  have hh := (hsc.iterate_right n) (0,j)
  rw [hj] at hh
  have hper' : ∃ n : ℕ, 0 < n ∧ ∃ j : Fin 2, (alternatingStep P Q)^[n] (0,j) = (0,j) :=
    ⟨n,hn,label j,hh.symm⟩
  have ha : a ≠ 0 := (S.unitA q |>.map (S.σ q)).ne_zero
  have hA : A ≠ 0 := (S.unitA p |>.map (S.σ p)).ne_zero
  have hu : u ≠ 0 := (S.u.isUnit.map (Pi.evalRingHom _ q.val) |>.map (S.σ q)).ne_zero
  have hv : v ≠ 0 := (S.u.isUnit.map (Pi.evalRingHom _ p.val) |>.map (S.σ p)).ne_zero
  exact alternating_coeff_dependence (by omega : 0 < d) hA hb0 hv ha hb hu hper'


theorem system_fixed_cycle_iff {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    {l : Line K} {d : ℕ} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
    (S : BoundarySystem f l d hl) (p : BoundaryLabel f l) (hp : labelStep hl p = p) :
    (∃ n : ℕ, 0 < n ∧ S.step^[n] (0,p) = (0,p)) ↔
      zeroCycle d (S.σ p (S.a p)) (S.σ p (S.b p)) (S.σ p (S.u.val p.val)) := by
  have hi (n : ℕ) (x : K) : S.step^[n] (x,p) = ((S.residue p)^[n] x,p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, S.step_apply, hp, iterate_succ_apply']
  change (∃ n : ℕ, 0 < n ∧ S.step^[n] (0,p) = (0,p)) ↔
    ∃ n : ℕ, 0 < n ∧ (S.residue p)^[n] 0 = 0
  simp only [hi, Prod.mk.injEq, and_true]

private theorem system_fixed_raw {X : Scheme.{0}} (f : X ⟶ X) {p : X} (hf : f p = p)
    (s : X.Raw) : fixedStalk f hf (s p) = f.rawMap s p := by
  have aux (q : X) (hq : f p = q) : f.mapOs' p q hq (s q) = f.rawMap s p := by
    subst q
    rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.rawMap_apply]
  exact aux p hf

set_option backward.isDefEq.respectTransparency false in
theorem system_fixed_zero_full {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    {l : Line K} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
    (S : BoundarySystem f l 2 hl) (p : BoundaryLabel f l)
    (hp : labelStep hl p = p) (hb : S.σ p (S.b p) = 0) : FullAt f p.val := by
  classical
  have hfix : f p.val = p.val := congrArg Subtype.val hp
  have hcl := p.property.2.1
  have hm : maximalIdeal ((space K).Os p.val) =
      Ideal.span {S.s p.val} ⊔ Ideal.span {S.t p p.val} :=
    line_pair_germs l (S.m p) (S.different p) hcl p.property.1 (S.incidence p)
      S.regularS (S.regular p) S.equationS (S.equation p)
  have hs : S.s p.val ∈ maximalIdeal ((space K).Os p.val) :=
    mem_nonunits_iff.mpr ((S.equationS _).mpr p.property.1)
  have ht : S.t p p.val ∈ maximalIdeal ((space K).Os p.val) :=
    mem_nonunits_iff.mpr ((S.equation p _).mpr (S.incidence p))
  have hb' : S.b p ∈ maximalIdeal ((space K).Os p.val) := by
    have := S.localHom p
    rw [← maximalIdeal_comap (S.σ p)]
    change S.σ p (S.b p) ∈ maximalIdeal K
    rw [hb]
    exact (maximalIdeal K).zero_mem
  have hs' : fixedStalk f hfix (S.s p.val) ∈ maximalIdeal ((space K).Os p.val)^2 := by
    rw [system_fixed_raw, S.powerS]
    change S.u.val p.val * (S.s p.val)^2 ∈ _
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hs 2)
  have ht' : fixedStalk f hfix (S.t p p.val) ∈ maximalIdeal ((space K).Os p.val)^2 := by
    rw [system_fixed_raw]
    have hh := S.pullT p
    rw [hp] at hh
    rw [hh, pow_two (S.t p p.val)]
    apply add_mem
    · rw [← pow_two]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ht 2)
    · rw [pow_two]
      exact Ideal.mul_mem_mul hs hb'
  apply full_fibre_iff.mpr
  rw [← fixedStalk_ideal f hfix]
  nth_rw 1 [hm]
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  exact sup_le (Ideal.span_le.mpr (singleton_subset_iff.mpr hs'))
    (Ideal.span_le.mpr (singleton_subset_iff.mpr ht'))

theorem system_fixed_zero_not_strict {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    {l : Line K} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
    (S : BoundarySystem f l 2 hl) (p : BoundaryLabel f l)
    (hp : labelStep hl p = p) (hb : S.σ p (S.b p) = 0) :
    ¬ StrictReturns f p.val 2 := by
  intro h
  have hf : f p.val = p.val := congrArg Subtype.val hp
  have hh := system_fixed_zero_full S p hp hb
  exact h 1 (by decide) (by simpa using hf) (by simpa [FullAt] using hh)

end DML.ProjectivePlane
