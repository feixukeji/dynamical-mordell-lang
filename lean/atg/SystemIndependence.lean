import BoundarySystem
import MovingResidueTransport
import LabelConjugacy

/-! The residue dynamics do not depend on the choice of equations
or of the transverse lines. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate
variable (S T : BoundarySystem f l d hl)

theorem system_change_data (p : BoundaryLabel f l) :
    ∃ L A B : (space K).Os p.val, IsUnit L ∧ IsUnit A ∧
      T.s p.val = L*S.s p.val ∧ T.t p p.val = A*S.t p p.val+B*S.s p.val := by
  obtain ⟨_,_,L,A,B,hL,hA,h₁,h₂⟩ := transverse_change p.property.2.1 l (S.m p) (T.m p)
    (S.different p) (T.different p) p.property.1 (S.incidence p) (T.incidence p)
    S.regularS T.regularS (S.regular p) (T.regular p)
    S.equationS T.equationS (S.equation p) (T.equation p)
  exact ⟨L,A,B,hL,hA,h₁,h₂⟩

include hf hd in
theorem system_conjugate :
    ∃ c : BoundaryLabel f l → K, (∀ p, c p ≠ 0) ∧
      Semiconj (fun x : K × BoundaryLabel f l => (c x.2*x.1,x.2))
        (S.step) (T.step) := by
  classical
  choose L A B hL hA hx hy using system_change_data l hl S T
  let c (p : BoundaryLabel f l) := (S.σ p (A p))^d / S.σ p (L p)
  refine ⟨c,fun p => div_ne_zero (pow_ne_zero _ ((hA p).map (S.σ p)).ne_zero)
    ((hL p).map (S.σ p)).ne_zero,?_⟩
  rintro ⟨x,p⟩
  let q := labelStep hl p
  let hpLocal := S.localHom p
  let hqLocal := S.localHom q
  let hTpLocal := T.localHom p
  have := (base K).isRegularLocalRing p.val
  have : IsDomain ((space K).Os p.val) := IsRegularLocalRing.isDomain _
  obtain ⟨hs,hn,_⟩ := transverse_change p.property.2.1 l (S.m p) (S.m p)
    (S.different p) (S.different p) p.property.1 (S.incidence p) (S.incidence p)
    S.regularS S.regularS (S.regular p) (S.regular p)
    S.equationS S.equationS (S.equation p) (S.equation p)
  have hs0 : S.σ p (S.s p.val) = 0 := not_ne_iff.mp fun h =>
    (S.equationS p.val).mpr p.property.1 (IsUnit.of_map _ _ (isUnit_iff_ne_zero.mpr h))
  have ht0 : S.σ p (S.t p p.val) = 0 := not_ne_iff.mp fun h =>
    (S.equation p p.val).mpr (S.incidence p) (IsUnit.of_map _ _ (isUnit_iff_ne_zero.mpr h))
  have hsp : f.mapOs p.val (S.s q.val) = S.u.val p.val * (S.s p.val)^d := congrFun S.powerS p.val
  have htp : f.mapOs p.val (T.s q.val) = T.u.val p.val * (T.s p.val)^d := congrFun T.powerS p.val
  obtain ⟨h₁,h₂,h₃⟩ := moving_transverse_coefficients (f.mapOs p.val) (S.σ p) (S.σ q)
    (fun z => @map_residue K _ _ f hf p.val q.property.2.1 (S.σ p) hpLocal (S.coeff p) (S.σ q) hqLocal (S.coeff q) z)
    hd hs hn hs0 ht0 (hx p) (hy p) (hx q) (hy q) hsp htp (S.pullT p) (T.pullT p)
  have hσ : T.σ p = S.σ p :=
    residue_unique (base K) _ p.property.2.1 _ _ (T.coeff p) (S.coeff p)
  apply Prod.ext
  · change c q * S.residue p x = T.residue p (c p*x)
    symm
    unfold BoundarySystem.residue c
    rw [hσ]
    exact moving_scale ((hL p).map (S.σ p)).ne_zero ((hL q).map (S.σ q)).ne_zero
      ((S.u.isUnit.apply _).map (S.σ p)).ne_zero ((T.u.isUnit.apply _).map (S.σ p)).ne_zero
      h₁ h₂ h₃ x
  rfl

include hf hd in
theorem system_periodic_iff (n : ℕ) (p : BoundaryLabel f l) :
    (S.step)^[n] (0,p) = (0,p) ↔ (T.step)^[n] (0,p) = (0,p) := by
  obtain ⟨c,hc,h⟩ := system_conjugate hf hd l hl S T
  exact label_conjugacy _ _ c hc h n p

end DML.ProjectivePlane
