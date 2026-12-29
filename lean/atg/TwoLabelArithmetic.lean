import MovingFrames
import AlternatingArithmetic
import LineCycleCap

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

def movingResidue {K : Type} [Field K] {f : space K ⟶ space K}
    [IsFinite f] [IsDominant f] {l : Line K} {d : ℕ}
    {w : OriginalMarked f l d} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
    (B : MovingFrames w hl) (p : BoundaryLabel f l) (x : K) : K :=
  (B.σ p (B.a p) * x + B.σ p (B.b p))^d / B.σ p (w.u.val p.val)

def movingState {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {l : Line K} {d : ℕ}
    {w : OriginalMarked f l d} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
    (B : MovingFrames w hl) (x : K × BoundaryLabel f l) : K × BoundaryLabel f l :=
  (movingResidue B x.2 x.1, labelStep hl x.2)

theorem two_label_cap {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (p : BoundaryLabel f l) (hpq : p ≠ labelStep hl p) :
    ∀ q : BoundaryLabel f l, q = p ∨ q = labelStep hl p := by
  intro q
  have hne : p.val ≠ (labelStep hl p).val := fun h => hpq (Subtype.ext h)
  rcases line_exceptional_cap hf hd hp l hl p.property.1 (labelStep hl p).property.1
    q.property.1 p.property.2 (labelStep hl p).property.2 q.property.2 with h | h | h
  · exact (hne h).elim
  · exact Or.inl (Subtype.ext h.symm)
  · exact Or.inr (Subtype.ext h.symm)

set_option backward.isDefEq.respectTransparency false in
theorem two_label_arithmetic {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (w : OriginalMarked f l d)
    (B : MovingFrames w hl) (p : BoundaryLabel f l)
    (hpq : p ≠ labelStep hl p)
    (hb0 : B.σ p (B.b p) = 0) (hb : B.σ (labelStep hl p) (B.b (labelStep hl p)) ≠ 0)
    (hper : ∃ n : ℕ, 0 < n ∧ ∃ j : BoundaryLabel f l,
      (movingState B)^[n] (0,j) = (0,j)) :
    let q := labelStep hl p
    let a := B.σ q (B.a q)
    let b := B.σ q (B.b q)
    let u := B.σ q (w.u.val q.val)
    let A := B.σ p (B.a p)
    let v := B.σ p (w.u.val p.val)
    let c := a*b^(d*d-1)/(v*u^d/A^d)
    IsIntegral ℤ c ∧ IsIntegral ℤ c⁻¹ ∧
      ∀ r : ℚ, c = algebraMap ℚ K r → c = -1 := by
  classical
  dsimp only
  let q := labelStep hl p
  let a := B.σ q (B.a q)
  let b := B.σ q (B.b q)
  let u := B.σ q (w.u.val q.val)
  let A := B.σ p (B.a p)
  let v := B.σ p (w.u.val p.val)
  let P : K → K := fun x => (A*x)^d/v
  let Q : K → K := fun x => (a*x+b)^d/u
  let label : BoundaryLabel f l → Fin 2 := fun t => if t = p then 0 else 1
  have hqp : q ≠ p := Ne.symm hpq
  have hstep : labelStep hl q = p := labelStep_square hf hd hp hl p
  have hsc : Semiconj (fun x : K × BoundaryLabel f l => (x.1,label x.2))
      (movingState B) (alternatingStep P Q) := by
    rintro ⟨x,j⟩
    rcases two_label_cap hf hd hp l hl p hpq j with hj | hj
    · subst j
      simp [movingState,movingResidue,alternatingStep,label,P,A,v,hb0]
      exact hpq.symm
    · subst j
      change ((movingResidue B q x), label (labelStep hl q)) =
        alternatingStep P Q (x,label q)
      simp [movingResidue,alternatingStep,label,hqp,hstep,Q,a,b,u]
  obtain ⟨n,hn,j,hj⟩ := hper
  have hh := (hsc.iterate_right n) (0,j)
  rw [hj] at hh
  have hper' : ∃ n : ℕ, 0 < n ∧ ∃ j : Fin 2, (alternatingStep P Q)^[n] (0,j) = (0,j) :=
    ⟨n,hn,label j,hh.symm⟩
  have ha : a ≠ 0 := (B.unitA q |>.map (B.σ q)).ne_zero
  have hA : A ≠ 0 := (B.unitA p |>.map (B.σ p)).ne_zero
  have hu : u ≠ 0 := (w.u.isUnit.map (Pi.evalRingHom _ q.val) |>.map (B.σ q)).ne_zero
  have hv : v ≠ 0 := (w.u.isUnit.map (Pi.evalRingHom _ p.val) |>.map (B.σ p)).ne_zero
  have h := alternating_arithmetic hd ha hb hu hA hv hper'
  exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩

end DML.ProjectivePlane
