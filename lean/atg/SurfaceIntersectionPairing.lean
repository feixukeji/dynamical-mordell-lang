import SurfaceIntersection
import PicardDecomposition

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)

structure PrimePresentation (L : X.Line) where
  F : Finset X
  a : X → ℤ
  prime : ∀ x ∈ F, Order.height x = 1
  iso : (∏ x ∈ F, (primeLine x)^(a x)).Isomorphic L

def primePresentation (L : X.Line) : PrimePresentation L :=
  Classical.choice (by
    obtain ⟨F,hF,a,ha⟩ := DML.Picard.picard_decomposition π dim L
    exact ⟨⟨F,a,hF,ha⟩⟩)

include π in
omit [AlgebraicGeometry.IsIntegral X] [Smooth π] in
theorem weight_prod_prime {ι : Type} (F : Finset ι) (L : ι → X.Line)
    {x : X} (hx : Order.height x = 1) :
    weight (∏ i ∈ F, L i) x = ∑ i ∈ F, weight (L i) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    have := weight_mul_prime π hx (1 : X.Line) 1
    rw [one_mul] at this
    omega
  | @insert y F hy ih =>
    rw [Finset.prod_insert hy,Finset.sum_insert hy,weight_mul_prime π hx,ih]

include π in
omit [AlgebraicGeometry.IsIntegral X] [Smooth π] in
theorem PrimePresentation.weight_eq {L : X.Line} (P : PrimePresentation L)
    {x : X} (hx : Order.height x = 1) :
    weight L x = ∑ z ∈ P.F, P.a z * weight (primeLine z) x := by
  rw [← weight_congr_prime π hx P.iso,weight_prod_prime π P.F _ hx]
  apply Finset.sum_congr rfl
  intro z hz
  exact weight_zpow_prime π hx _ _

def intersection (L M : X.Line) : ℤ :=
  let P := primePresentation π dim L
  ∑ x ∈ P.F, P.a x * weight M x

include π dim in
theorem intersection_exchange {L M : X.Line} (P : PrimePresentation L) (Q : PrimePresentation M) :
    ∑ x ∈ P.F, P.a x * weight M x =
      ∑ y ∈ Q.F, Q.a y * weight L y := by
  calc
    _ = ∑ x ∈ P.F, ∑ y ∈ Q.F, P.a x * (Q.a y * weight (primeLine y) x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Q.weight_eq π (P.prime x hx),Finset.mul_sum]
    _ = ∑ y ∈ Q.F, ∑ x ∈ P.F, Q.a y * (P.a x * weight (primeLine x) y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro x hx
      rw [prime_intersection_symm π dim (Q.prime y hy) (P.prime x hx)]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [P.weight_eq π (Q.prime y hy),Finset.mul_sum]

theorem intersection_comm (L M : X.Line) :
    intersection π dim L M = intersection π dim M L :=
  intersection_exchange π dim (primePresentation π dim L) (primePresentation π dim M)

theorem intersection_eq_of_presentation {L : X.Line} (P : PrimePresentation L) (M : X.Line) :
    intersection π dim L M = ∑ x ∈ P.F, P.a x * weight M x := by
  rw [intersection_comm]
  exact intersection_exchange π dim (primePresentation π dim M) P

theorem intersection_prime {x : X} (hx : Order.height x = 1) (M : X.Line) :
    intersection π dim (primeLine x) M = weight M x := by
  classical
  let P : PrimePresentation (primeLine x) :=
    ⟨{x},fun _ => 1,by simpa using hx,by simp; exact .refl _⟩
  rw [intersection_eq_of_presentation π dim P M]
  simp [P]

theorem intersection_mul (L M N : X.Line) :
    intersection π dim L (M*N) = intersection π dim L M + intersection π dim L N := by
  let P := primePresentation π dim L
  rw [intersection_eq_of_presentation π dim P,intersection_eq_of_presentation π dim P,
    intersection_eq_of_presentation π dim P,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [weight_mul_prime π (P.prime x hx),mul_add]

theorem intersection_zpow (L M : X.Line) (n : ℤ) :
    intersection π dim L (M^n) = n * intersection π dim L M := by
  let P := primePresentation π dim L
  rw [intersection_eq_of_presentation π dim P,intersection_eq_of_presentation π dim P,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [weight_zpow_prime π (P.prime x hx)]
  ring

theorem intersection_numeric (L M N : X.Line)
    (h : ∀ x : X, Order.height x = 1 → weight L x = weight M x) :
    intersection π dim N L = intersection π dim N M := by
  let P := primePresentation π dim N
  rw [intersection_eq_of_presentation π dim P,intersection_eq_of_presentation π dim P]
  exact Finset.sum_congr rfl (fun x hx => congrArg (P.a x * ·) (h x (P.prime x hx)))

end DML.Ramification
