import RayPullBound
import RayFactorisation

/-! The inverse image of a ray of a preserved pencil is locally a
product of at most d rays, counted with multiplicity. -/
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

variable {p : space K} (hc : IsClosed {p}) (h : Pencil f p d)

include hf hd hp hc h in
theorem ray_factor_list {t : (space K).Raw} (ht : RayAt p t) :
    ∃ (n : ℕ) (r : Fin n → (space K).Raw), n ≤ d ∧ (∀ i, RayAt p (r i)) ∧
      Associated (f.rawMap t p) (∏ i, r i p) := by
  have := (base K).isRegularLocalRing p
  have := IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os p)
  obtain ⟨m,hm,he⟩ := ht.2
  have hbound := ray_pull_bound hf hd hp hc h m hm ht.1 he
  let I := {s : (space K).Raw // RayAt p s}
  obtain ⟨n,r,hn,hr⟩ := bounded_factors (fun a : I => a.val p) hbound (by
    intro q hq ha
    obtain ⟨s,hs,e⟩ := ray_prime_factor hc h ht hq ha
    exact ⟨⟨s,hs⟩,e⟩)
  exact ⟨n,fun i => (r i).val,hn,fun i => (r i).property,hr⟩

end DML.ProjectivePlane
