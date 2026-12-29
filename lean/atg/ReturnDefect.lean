import ExcludeFullCentre

/-! A loss at every positive iterate of a marked witness persists at
every return time of the original map, even when only a subsequence
of times occurs in the construction of the witness. -/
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
open DML.Extension

theorem full_at_multiples {X : Scheme.{0}} (u : X ⟶ X) (z : X) {n b : ℕ}
    (hfix : (⇑u)^[n] z = z) (h : localIdeal u z n ≤ maximalIdeal (X.Os z)^b)
    (k : ℕ) : localIdeal u z (n*k) ≤ maximalIdeal (X.Os z)^(b^k) := by
  have hh : morphismIterate u n z = z := (iterate_apply u n z).trans hfix
  change fibreIdeal (morphismIterate u (n*k)) z ≤ _
  rw [← iterate_mul_hom]
  induction k with
  | zero =>
    rw [pow_zero, pow_one]
    exact map_maximalIdeal_le _
  | succ k ih =>
    have hh' : fibreIdeal (morphismIterate (morphismIterate u n) k) (morphismIterate u n z) ≤
        maximalIdeal (X.Os (morphismIterate u n z))^(b^k) := by rwa [hh]
    rw [iterate_first,fibre_comp,pow_succ',pow_mul]
    refine (Ideal.map_mono hh').trans ?_
    rw [Ideal.map_pow]
    exact pow_le_pow_left' h _

def StrictReturns {X : Scheme.{0}} (u : X ⟶ X) (z : X) (b : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → (⇑u)^[n] z = z → ¬ localIdeal u z n ≤ maximalIdeal (X.Os z)^(b^n)

include hf hd hp hl in
theorem MarkedWitness.strict (w : MarkedWitness f l d) {p : space K}
    (hz : p ∈ w.c.centres l.carrier 0) :
    ∀ n : ℕ, 0 < n → ¬ localIdeal f p n ≤ maximalIdeal ((space K).Os p)^(d^n) := by
  obtain ⟨hc,_,_,hs,_⟩ := w.maximal p hz
  have hline : p ∈ l.carrier := by obtain ⟨a,ha,rfl⟩ := hz; exact ha
  exact strict_marked_return hf hd hp l hl w.c w.off w.low w.grows hc hline
    (fun i => by rwa [w.constant i]) hs

include hf hd hp hl in
theorem LineChain.strict_returns {a : ℕ} (ha : 0 < a)
    (h : LineChain (morphismIterate f a) l (d^a)) :
    ∃ p ∈ l.carrier, p ∈ maximalCycles f d ∧ StrictReturns f p d := by
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f a).1
  have := iterate_dominant f a
  have hv := iterate_over f _ hf a
  have hd' := one_lt_pow₀ hd ha.ne'
  have hp' := polarized_iterate f hp a
  have hl' := line_invariant_iterate l f hl a
  obtain ⟨w⟩ := h.witness hv hd' hp' l hl'
  obtain ⟨p,hz⟩ := w.nonempty
  obtain ⟨hc,hfix,_,hs,hm,_⟩ := w.maximal p hz
  have hline : p ∈ l.carrier := by obtain ⟨x,hx,rfl⟩ := hz; exact hx
  refine ⟨p,hline,⟨hc,a,ha,(iterate_apply f a p).symm.trans hfix,
    fun z hz' => hs.le ((iterate_apply f a z).trans hz'),hm⟩,?_⟩
  intro n hn hr hfull
  have hbad := w.strict hv hd' hp' l hl' hz n hn
  change ¬ fibreIdeal (morphismIterate (morphismIterate f a) n) p ≤ _ at hbad
  rw [iterate_mul_hom,← pow_mul,mul_comm a n,pow_mul] at hbad
  exact hbad (full_at_multiples f p hr hfull a)

end DML.ProjectivePlane
