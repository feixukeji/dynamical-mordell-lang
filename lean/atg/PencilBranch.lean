module

public import RadialCritical
public import ExceptionalDirections
public import VerticalCritical
public import PencilUniform
public import AttractionMultiplicity
public import RankOnePrime
public import MaximalCycle

/-! Exclusion of the growing chain for a pencil, including PCF base
dynamics. Apply the small-multiplicity theorem only to a curve which
misses every maximal cycle. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
open IsLocalRing Function Filter

variable {f : space K ⟶ space K} {d : ℕ} (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

theorem pcf_avoids_vertex [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {hc : IsClosed {p}} (h : Pencil f p d) (B : PencilBase f hc d)
    (hb : LinePCF B.b) {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) : p ∉ closure {x} := by
  intro he
  obtain ⟨l,hl,hl'⟩ := critical_ray hc h hf hx he
  exact wandering_not_ray B hf hb hx hi l hl hl'

include hf hd hp

theorem GrowingChain.meets_maximal (c : GrowingChain f)
    {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) :
    (closure {x} ∩ maximalCycles f d).Nonempty := by
  have := integral K
  by_contra hn
  obtain ⟨M,hm,hs⟩ := attraction_multiplicity (base K) (surface K) f hf (ample K)
    hd hp hx.1 hi (Set.disjoint_left.mpr (fun z h₁ h₂ => hn ⟨z,h₁,h₂⟩))
  have he := rank_one_positive (base K) (surface K) (ample K) hx.1 (numerical_rank K)
  obtain ⟨y,hy,hj,heq,hl,hg⟩ := c
  exact exclude_prime_chain (surface K) f hf (ample K) hd hp hx hi he hm hs y hy hj heq hl hg

theorem GrowingChain.avoids_vertex [IsFinite f] [IsDominant f] (c : GrowingChain f)
    (hc : IsClosed {p}) (h : Pencil f p d) {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) : p ∉ closure {x} := by
  obtain ⟨B⟩ := pencil_dynamics hc h hf (by omega) hp
  exact pcf_avoids_vertex hf h B (c.pcf hf hd hp h B) hx hi

theorem exclude_preserved_pencil (hc : IsClosed {p}) (h : Pencil f p d)
    (hn : NoInvariantLines f) {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) : ¬ GrowingChain f := by
  have := integral K
  obtain ⟨_,_,_⟩ := wandering_map_data (base K) (surface K) f hf (ample K) hd hp hi
  intro c
  obtain ⟨z,hz,hm⟩ := c.meets_maximal hf hd hp hx hi
  obtain ⟨B⟩ := pencil_dynamics hc h hf (by omega) hp
  have he : z = p := (pencil_exceptional B h hf hd hp hn).le (maximal_subset f d hm)
  exact c.avoids_vertex hf hd hp hc h hx hi (he ▸ hz)

end DML.ProjectivePlane
