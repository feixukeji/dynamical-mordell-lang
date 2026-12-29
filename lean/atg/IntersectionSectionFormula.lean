import IntersectionDifference

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (j : Y ⟶ X) [IsClosedImmersion j]
    (dy : topologicalKrullDim Y = 1) {A L M : X.Line} (ha : A.IsVeryAmple π)
    {s : X.Raw} (hj : Cut j L s)

include π dy ha hj

theorem cut_difference_shifted : IntersectionDifference π A L M (degree (j.lineMap M)) := by
  intro B
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have haj := ha.pull_immersion j
  filter_upwards [hj.eventually ha (B*L*M),hj.eventually ha (B*L),
    eventually_degree (j ≫ π) dy haj (j.lineMap (B*L)) (j.lineMap M)] with n hn h0 hdeg
  have e₁ : A^n * (B*L*M) / L = A^n*B*M := by
    calc
      _ = (A^n*B*M)*L / L := by congr 1; ac_rfl
      _ = _ := mul_div_cancel_right _ _
  have e₂ : A^n*(B*L)/L = A^n*B := by
    rw [← mul_assoc,mul_div_cancel_right]
  rw [e₁,← mul_assoc,← mul_assoc,map_mul,map_mul,map_mul,map_zpow] at hn
  rw [e₂,← mul_assoc,map_mul,map_mul,map_zpow] at h0
  have e₃ : j.lineMap A ^ n * (j.lineMap B * j.lineMap L) =
      j.lineMap A ^ n * j.lineMap B * j.lineMap L := by rw [mul_assoc]
  simp only [map_mul] at hdeg
  rw [e₃] at hdeg
  unfold sectionDifference
  omega

variable [AlgebraicGeometry.IsIntegral X] [Smooth π] (dim : topologicalKrullDim X = 2)

omit dy hj in
include π dim ha in
theorem intersection_section_formula (L M : X.Line) :
    IntersectionDifference π A L M (intersection π dim L M) := by
  classical
  let P := primePresentation π dim L
  rw [intersection_eq_of_presentation π dim P M]
  have hbase (x : X) (hx : Order.height x = 1) :
      IntersectionDifference π A (primeLine x) M (weight M x) :=
    cut_difference_shifted π (incl x) (locus_dim x hx) ha (prime_curve_cut π dim x hx)
  have hprod (F : Finset X) (hF : ∀ x ∈ F, Order.height x = 1) :
      IntersectionDifference π A (∏ x ∈ F, (primeLine x)^(P.a x)) M
        (∑ x ∈ F, P.a x * weight M x) := by
    induction F using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty,Finset.sum_empty] using IntersectionDifference.one π A M
    | @insert z F hz ih =>
      rw [Finset.prod_insert hz,Finset.sum_insert hz]
      exact IntersectionDifference.mul π
        (IntersectionDifference.zpow π (hbase z (hF z (Finset.mem_insert_self ..))) (P.a z))
        (ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)))
  exact IntersectionDifference.congr π (hprod P.F P.prime) P.iso

end DML.Ramification
