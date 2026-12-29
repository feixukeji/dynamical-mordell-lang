import MovingFrames
import TwoLabelArithmetic
import AlternatingDependence
import LineCycleCap

noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial
open AlgebraicGeometry CategoryTheory Set Function DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem two_label_dependence {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (w : OriginalMarked f l d)
    (B : MovingFrames w hl) (p : BoundaryLabel f l)
    (hpq : p ≠ labelStep hl p)
    (hb0 : B.σ p (B.b p) ≠ 0) (hb : B.σ (labelStep hl p) (B.b (labelStep hl p)) ≠ 0)
    (hper : ∃ n : ℕ, 0 < n ∧ ∃ j : BoundaryLabel f l,
      (movingState B)^[n] (0,j) = (0,j)) :
    let q := labelStep hl p
    let a := B.σ q (B.a q)
    let b := B.σ q (B.b q)
    let u := B.σ q (w.u.val q.val)
    let A := B.σ p (B.a p)
    let v := B.σ p (w.u.val p.val)
    let B₀ := B.σ p (B.b p)
    let c := a*B₀^d/(b*v)
    let C := A*b^d/(B₀*u)
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ constantCoeff P = 1 ∧
      (aeval ![c,C] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) P = 0 := by
  classical
  dsimp only
  let q := labelStep hl p
  let a := B.σ q (B.a q)
  let b := B.σ q (B.b q)
  let u := B.σ q (w.u.val q.val)
  let A := B.σ p (B.a p)
  let v := B.σ p (w.u.val p.val)
  let P : K → K := fun x => (A*x+B.σ p (B.b p))^d/v
  let Q : K → K := fun x => (a*x+b)^d/u
  let label : BoundaryLabel f l → Fin 2 := fun t => if t = p then 0 else 1
  have hqp : q ≠ p := Ne.symm hpq
  have hstep : labelStep hl q = p := labelStep_square hf hd hp hl p
  have hsc : Semiconj (fun x : K × BoundaryLabel f l => (x.1,label x.2))
      (movingState B) (alternatingStep P Q) := by
    rintro ⟨x,j⟩
    rcases two_label_cap hf hd hp l hl p hpq j with hj | hj
    · subst j
      simp [movingState,movingResidue,alternatingStep,label,P,A,v]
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
  exact alternating_coeff_dependence (by omega : 0 < d) hA hb0 hv ha hb hu hper'

end DML.ProjectivePlane
