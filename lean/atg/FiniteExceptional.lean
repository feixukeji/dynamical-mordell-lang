module

public import ExceptionalCurve

/-! The largest finite totally invariant set for a polarized surface map. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))

include dim hf ha hd hp

theorem finite_exceptional_on_prime {y : X} (hy : Order.height y = 1) :
    (exceptionalPoints f ∩ closure {y}).Finite := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hs := primes_finite π dim f hf
  by_contra hi
  have HH := exceptional_image π dim f hf ha hd hp hy hi
  have := hs.to_subtype
  obtain ⟨m,n,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨(⇑f)^[i] y,HH i⟩ : primes f))
  have he : (⇑f)^[m] y = (⇑f)^[n] y := congrArg Subtype.val heq
  have aux {i j : ℕ} (h : i < j) (e : (⇑f)^[i] y = (⇑f)^[j] y) : False := by
    have ep : (⇑f)^[j-i] ((⇑f)^[i] y) = (⇑f)^[i] y := by
      rw [← iterate_add_apply,Nat.sub_add_cancel h.le,e]
    have ht := exceptional_periodic_curve π dim f hf ha hd hp (HH i).1
      (Nat.sub_pos_of_lt h) ep
    have hav := ((cofinite_map f).iterate i).eventually ht.eventually_cofinite_notMem
    apply hi
    refine (eventually_cofinite.mp hav).subset ?_
    rintro z ⟨hz,hm⟩ hn
    exact hn ⟨exceptional_stable f hz i,specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hm).map (f.continuous.iterate i))⟩
  exact (lt_or_gt_of_ne hne).elim (fun h => aux h he) (fun h => aux h he.symm)

theorem exceptional_finite : (exceptionalPoints f).Finite := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have h := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [h.rdim,h.rdim])
  have hs := primes_finite π dim f hf
  refine (hs.biUnion fun y hy => finite_exceptional_on_prime π dim f hf ha hd hp hy.1).subset ?_
  intro z hz
  obtain ⟨y,hy,hm⟩ := critical_cover f π dim hf
    (exceptional_ramified f π (expanding_degree π f hf dim ha hd hp) hz)
  exact mem_iUnion₂.mpr ⟨y,hy,hz,hm⟩

theorem exceptional_maximal :
    (exceptionalPoints f).Finite ∧ (⇑f) ⁻¹' exceptionalPoints f = exceptionalPoints f ∧
    ∀ S : Set X, S.Finite → (∀ z ∈ S, IsClosed {z}) → (⇑f) ⁻¹' S = S →
      S ⊆ exceptionalPoints f := by
  refine ⟨exceptional_finite π dim f hf ha hd hp,exceptional_invariant f,?_⟩
  intro S hS hcl he z hz
  exact exceptional_period f (hcl z hz) Nat.one_pos hS (fun y => Set.ext_iff.mp he y) hz

end DML.Ramification
