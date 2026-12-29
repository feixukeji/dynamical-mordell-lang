import BoundaryLabels
import OriginalMarkedChain
import MovingParameterUnit

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

structure MovingFrames {K : Type} [Field K] {f : space K ⟶ space K}
    [IsFinite f] [IsDominant f] {l : Line K} {d : ℕ} (w : OriginalMarked f l d)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) where
  m : BoundaryLabel f l → Line K
  t : BoundaryLabel f l → (space K).Raw
  incidence : ∀ p, p.val ∈ (m p).carrier
  different : ∀ p, l.carrier ≠ (m p).carrier
  regular : ∀ p, (hyperplane K).Reg (t p)
  equation : ∀ p z, ¬ IsUnit (t p z) ↔ z ∈ (m p).carrier
  σ : ∀ p : BoundaryLabel f l, (space K).Os p.val →+* K
  localHom : ∀ p, IsLocalHom (σ p)
  coeff : ∀ p c, σ p ((base K).spOs p.val c) = c
  a : ∀ p : BoundaryLabel f l, (space K).Os p.val
  b : ∀ p : BoundaryLabel f l, (space K).Os p.val
  unitA : ∀ p, IsUnit (a p)
  pullT : ∀ p, f.rawMap (t (labelStep hl p)) p.val =
    a p * (t p p.val)^d + w.s p.val * b p
  order : ∀ p n, 0 < n → n ≤ d →
    localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^n →
      b p ∈ maximalIdeal ((space K).Os p.val)^(n-1)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
noncomputable def movingFrames {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (w : OriginalMarked f l d) :
    MovingFrames w hl := by
  classical
  have ex (p : BoundaryLabel f l) : ∃ m : Line K, p.val ∈ m.carrier ∧
      l.carrier ≠ m.carrier := other_direction p.property.2.1 l p.property.1
  choose m hm hne using ex
  choose t ht et using fun p : BoundaryLabel f l => (m p).equation
  have exσ (p : BoundaryLabel f l) :
      ∃ σ : (space K).Os p.val →+* K, IsLocalHom σ ∧ ∀ c, σ ((base K).spOs p.val c) = c :=
    exists_stalk_coefficient_retraction (base K) p.val p.property.2.1
  choose σ hσ hcoeff using exσ
  have exab (p : BoundaryLabel f l) :
      ∃ a b : (space K).Os p.val, IsUnit a ∧
        f.rawMap (t (labelStep hl p)) p.val = a * (t p p.val)^d + w.s p.val * b ∧
        ∀ n : ℕ, 0 < n → n ≤ d → localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^n →
          b ∈ maximalIdeal ((space K).Os p.val)^(n-1) := by
    have hs : Sole f p.val := sole_of_exceptional p.property.2
    have hstep : f p.val ∈ (m (labelStep hl p)).carrier := hm (labelStep hl p)
    exact moving_parameter_unit f hf hd hp hs l l (m p) (m (labelStep hl p))
      hl p.property.1 (hm p) hstep (hne p) (hne (labelStep hl p))
      w.regular (ht p) (ht (labelStep hl p)) w.equation (et p) (et (labelStep hl p))
  choose a b ha hab hord using exab
  exact ⟨m,t,hm,hne,ht,et,σ,hσ,hcoeff,a,b,ha,hab,hord⟩

end DML.ProjectivePlane
