import LineFullCycle
import LineRate
import LineField

/-! A point on a totally invariant line is maximally attracting if
it has a singleton return fibre. The one-step order need not equal
the polarizing degree. -/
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

include hf hd hp hl

theorem full_on_line {p : space K} (hc : IsClosed {p}) (hline : p ∈ l.carrier)
    (hfix : f p = p) (hs : (⇑f) ⁻¹' {p} = {p}) : MaximalAttraction f p d :=
  full_of_shifted_order hf hd hp hc hfix (line_full_order hf hd hp l hl hc hline hfix hs)

theorem exceptional_on_line {p : space K} (hline : p ∈ l.carrier) :
    p ∈ exceptionalPoints f ↔ p ∈ maximalCycles f d := by
  refine ⟨?_,fun h => maximal_subset f d h⟩
  rintro ⟨hc,n,hn,hfix,hs⟩
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  have := iterate_dominant f n
  have he : morphismIterate f n p = p := (iterate_apply f n p).trans hfix
  have hsingle : (⇑(morphismIterate f n)) ⁻¹' {p} = {p} := by
    ext z
    rw [mem_preimage,mem_singleton_iff,mem_singleton_iff,iterate_apply]
    exact ⟨hs z,fun h => h ▸ hfix⟩
  exact ⟨hc,n,hn,hfix,hs,full_on_line (iterate_over f _ hf n) (one_lt_pow₀ hd hn.ne')
    (polarized_iterate f hp n) l (line_invariant_iterate l f hl n) hc hline he hsingle⟩

omit [IsFinite f] [IsDominant f] in
theorem line_without_maximal (hn : Disjoint l.carrier (maximalCycles f d)) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨_,p,hlp,he⟩ := line_field_obstruction f hf hd hp bad l hl
  exact disjoint_left.mp hn hlp ((exceptional_on_line hf hd hp l hl hlp).mp he)

theorem LineChain.maximal (h : LineChain f l d) :
    ∃ c : NormalizedChain (base K) f, (∀ i, c.x i ∉ l.carrier) ∧
      c.MarkedLow l.carrier ∧ Tendsto (c.deg (hyperplane K)) atTop atTop ∧
      (c.centres l.carrier 0).Nonempty ∧
      (∀ i, c.centres l.carrier i = c.centres l.carrier 0) ∧
      ∀ z ∈ c.centres l.carrier 0, IsClosed {z} ∧ f z = z ∧
        localLength f z = (d:ℕ∞)^2 ∧ (⇑f) ⁻¹' {z} = {z} ∧ MaximalAttraction f z d ∧
        ∀ k : ℕ, localIdeal f z (k+1) ≤ maximalIdeal ((space K).Os z)^(d^k) := by
  obtain ⟨c,ho,hm,hg,hn,he,hfix⟩ := line_chain_singletons hf hd hp l hl h
  refine ⟨c,ho,hm,hg,hn,he,fun z hz => ?_⟩
  obtain ⟨hc,hz',hlen,hs⟩ := hfix z hz
  have hline : z ∈ l.carrier := by obtain ⟨p,hp',rfl⟩ := hz; exact hp'
  exact ⟨hc,hz',hlen,hs,full_on_line hf hd hp l hl hc hline hz' hs,
    line_full_order hf hd hp l hl hc hline hz' hs⟩

end DML.ProjectivePlane
