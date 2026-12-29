import StrictMovingResidue
import SystemLabels

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

structure BoundarySystem {K : Type} [Field K] (f : space K ⟶ space K)
    [IsFinite f] [IsDominant f] (l : Line K) (d : ℕ)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) where
  s : (space K).Raw
  u : (space K).Rawˣ
  regularS : (hyperplane K).Reg s
  equationS : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier
  powerS : f.rawMap s = u.val * s^d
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
  pullT : ∀ p, f.rawMap (t (labelStep hl p)) p.val = a p * (t p p.val)^d + s p.val * b p
  order : ∀ p n, 0 < n → n ≤ d →
    localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^n →
      b p ∈ maximalIdeal ((space K).Os p.val)^(n-1)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    {l : Line K} {d : ℕ} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}

def BoundarySystem.residue (S : BoundarySystem f l d hl) (p : BoundaryLabel f l) (x : K) : K :=
  (S.σ p (S.a p) * x + S.σ p (S.b p))^d / S.σ p (S.u.val p.val)

def BoundarySystem.step (S : BoundarySystem f l d hl) :
    K × BoundaryLabel f l → K × BoundaryLabel f l :=
  systemStep hl d (fun p => S.σ p (S.a p)) (fun p => S.σ p (S.b p))
    (fun p => S.σ p (S.u.val p.val))

omit [IsAlgClosed K] [CharZero K] in
theorem BoundarySystem.step_apply (S : BoundarySystem f l d hl) (x : K × BoundaryLabel f l) :
    S.step x = (S.residue x.2 x.1, labelStep hl x.2) := rfl

def MovingFrames.toSystem {w : OriginalMarked f l d} (B : MovingFrames w hl) :
    BoundarySystem f l d hl :=
  ⟨w.s,w.u,w.regular,w.equation,w.power,B.m,B.t,B.incidence,B.different,
   B.regular,B.equation,B.σ,B.localHom,B.coeff,B.a,B.b,B.unitA,B.pullT,B.order⟩

theorem MovingFrames.toSystem_step {w : OriginalMarked f l d} (B : MovingFrames w hl) :
    B.toSystem.step = movingState B := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem system_exists (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) :
    Nonempty (BoundarySystem f l d hl) := by
  classical
  obtain ⟨s,u,hs,es,hu⟩ := line_pull_power hf hd hp l hl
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
        f.rawMap (t (labelStep hl p)) p.val = a * (t p p.val)^d + s p.val * b ∧
        ∀ n : ℕ, 0 < n → n ≤ d → localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^n →
          b ∈ maximalIdeal ((space K).Os p.val)^(n-1) := by
    have hs' : Sole f p.val := sole_of_exceptional p.property.2
    have hstep : f p.val ∈ (m (labelStep hl p)).carrier := hm (labelStep hl p)
    exact moving_parameter_unit f hf hd hp hs' l l (m p) (m (labelStep hl p))
      hl p.property.1 (hm p) hstep (hne p) (hne (labelStep hl p))
      hs (ht p) (ht (labelStep hl p)) es (et p) (et (labelStep hl p))
  choose a b ha hab hord using exab
  exact ⟨⟨s,u,hs,es,hu,m,t,hm,hne,ht,et,σ,hσ,hcoeff,a,b,ha,hab,hord⟩⟩

theorem MovingFrames.system_obstruction {w : OriginalMarked f l d}
    (B : MovingFrames w hl) (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    ∃ p : BoundaryLabel f l, StrictReturns f p.val d ∧
      ∃ r : ℕ, 0 < r ∧ B.toSystem.step^[r] (0,p) = (0,p) := by
  obtain ⟨p,hp',r,hr,he⟩ := B.strict_periodic hf hd hp
  exact ⟨p,hp',r,hr,by rw [B.toSystem_step]; exact he⟩

theorem system_obstruction (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (w : OriginalMarked f l d) :
    ∃ S : BoundarySystem f l d hl, ∃ p : BoundaryLabel f l, StrictReturns f p.val d ∧
      ∃ r : ℕ, 0 < r ∧ S.step^[r] (0,p) = (0,p) := by
  exact ⟨(movingFrames hf hd hp l hl w).toSystem,
    (movingFrames hf hd hp l hl w).system_obstruction hf hd hp⟩

end DML.ProjectivePlane
