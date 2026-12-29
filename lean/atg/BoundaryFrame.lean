import ZeroCycleChange

/-! The residue polynomial uses only data at the vertex of two
distinct lines. We allow an arbitrary equation for each line. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}

structure BoundaryFrame (f : space K ⟶ space K) (l : Line K) (p : space K) (d : ℕ) where
  m : Line K
  different : l.carrier ≠ m.carrier
  onLine : p ∈ l.carrier
  cross : p ∈ m.carrier
  s : (space K).Raw
  t : (space K).Raw
  regS : (hyperplane K).Reg s
  regT : (hyperplane K).Reg t
  eqS : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier
  eqT : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier
  u : (space K).Os p
  a : (space K).Os p
  b : (space K).Os p
  unitU : IsUnit u
  unitA : IsUnit a
  pullS : f.rawMap s p = u * s p ^ d
  pullT : f.rawMap t p = a * t p ^ d + s p * b
  σ : (space K).Os p →+* K
  [localHom : IsLocalHom σ]
  coeff : ∀ k, σ ((base K).spOs p k) = k

attribute [instance] BoundaryFrame.localHom

def BoundaryFrame.periodic (B : BoundaryFrame f l p d) : Prop :=
  zeroCycle d (B.σ B.a) (B.σ B.b) (B.σ B.u)

def PeriodicBoundary (f : space K ⟶ space K) (l : Line K) (p : space K) (d : ℕ) : Prop :=
  ∃ B : BoundaryFrame f l p d, B.periodic

theorem boundary_frame_exists [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (hc : IsClosed {p})
    (hpl : p ∈ l.carrier) (hsing : (⇑f) ⁻¹' {p} = {p}) :
    Nonempty (BoundaryFrame f l p d) := by
  obtain ⟨m,hpm,hne⟩ := other_direction hc l hpl
  obtain ⟨s,u,hs,he,hpow⟩ := line_pull_power hf hd hp l hl
  obtain ⟨t,ht,he'⟩ := m.equation
  obtain ⟨a,ha,hh⟩ := transverse_mod_line hf hp l m hne hl hc hpl hpm hsing hs ht he he'
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hh
  obtain ⟨σ,hσ,hσ'⟩ := exists_stalk_coefficient_retraction (base K) p hc
  exact ⟨⟨m,hne,hpl,hpm,s,t,hs,ht,he,he',u.val p,a,b,u.isUnit.apply p,ha,
    congrFun hpow p,by rw [← hb,add_sub_cancel],σ,hσ'⟩⟩

theorem MarkedWitness.periodic_boundary [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (w : MarkedWitness f l d)
    (hz : p ∈ w.c.centres l.carrier 0) : PeriodicBoundary f l p d := by
  have hc := (w.maximal p hz).1
  have hpl : p ∈ l.carrier := by obtain ⟨z,h,rfl⟩ := hz; exact h
  obtain ⟨m,hpm,hne⟩ := other_direction hc l hpl
  obtain ⟨t,ht,he⟩ := m.equation
  obtain ⟨a,b,ha,hh,σ,hσ,hσ',n,hn,heq,_⟩ :=
    w.residue_obstruction hf hd hp l hl hz m hne hpm ht he
  exact ⟨⟨m,hne,hpl,hpm,w.s,t,w.regular,ht,w.equation,he,w.u.val p,a,b,w.u.isUnit.apply p,ha,
    congrFun w.power p,hh,σ,hσ'⟩,n,hn,heq⟩

end DML.ProjectivePlane
