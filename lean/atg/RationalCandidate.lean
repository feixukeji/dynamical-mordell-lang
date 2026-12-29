module

public import ClosedVisit
public import VisitModel

/-! Rationalize the candidate without assuming that specialization preserves
a dense orbit. A closed visit produces a finite extension. After restricting
the base-changed orbit, a later rational point lifts over a normalization
section. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory Set Filter TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K]

/-- Data needed by both the arithmetic model and the smooth curve lift. -/
structure RationalCandidate (K : Type) [Field K] [CharZero K] where
  c : Candidate K
  u : sectionsOf c.π
  z : Sp K
  point : u.val z = c.x

theorem rational_from_integral {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y)
    (hb : ¬ Visits f (u.val z) Y) :
    Nonempty (RationalCandidate K) := by
  have := qp_noetherian π
  obtain ⟨W,_,j,_,g,_,hgj,_,hqp,hnorm,U,hU,b,hb'⟩ := normal_return π f
  have hdense : DenseRange (fun n : ℕ => (⇑f)^[n] (u.val z)) := by
    apply denseRange_iff_closure_range.mpr
    exact of_not_not (fun he => hb (nondense_dml hdim f.continuous he hy))
  obtain ⟨n,hn⟩ := hdense.exists_mem_open U.isOpen hU
  let a := u.val ≫ morphismIterate f n
  have ha : a ≫ π = 𝟙 _ := by
    unfold a
    rw [Category.assoc,iterate_over f π hf,u.property]
  have hav : a z = (⇑f)^[n] (u.val z) :=
    (Scheme.Hom.comp_apply _ _ _).trans (iterate_apply _ _ _)
  have hsub : range a ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z,hav]
    exact hn
  let t := IsOpenImmersion.lift U.ι a hsub
  have ht : t ≫ U.ι = a := IsOpenImmersion.lift_fac ..
  let w := t ≫ b
  have hw : w ≫ j = a := by unfold w; rw [Category.assoc,hb',ht]
  have hpoint : HasSectionAt (j ≫ π) (w z) :=
    ⟨⟨w,by rw [← Category.assoc,hw,ha]⟩,z,rfl⟩
  have hbad : ¬ Visits g (w z) (j ⁻¹' Y) := by
    intro h
    have h' := (lift_visits j hgj (w z) Y).mp h
    rw [← Scheme.Hom.comp_apply w j,hw,hav] at h'
    exact hb (Visits.of_shift n h')
  have hg : g ≫ j ≫ π = j ≫ π := by rw [← Category.assoc,hgj,Category.assoc,hf]
  obtain ⟨c,hc⟩ := candidate_of_normal_orbit (j ≫ π)
    (j.dim_le_of_locallyQuasiFinite.trans hdim) hnorm g hg _ _ (hy.preimage j.continuous) hbad
  obtain ⟨u',z',hz⟩ := hc hpoint
  exact ⟨c,u',z',hz⟩

theorem rational_candidate_of_failure (hn : ¬ RationalDML K) : Nonempty (RationalCandidate K) := by
  unfold RationalDML at hn
  push Not at hn
  obtain ⟨X,π,hqp,hd,f,hf,u,z,Y,hy,hb⟩ := hn
  have := qp_noetherian π
  obtain ⟨k,m,_,Z,C,h⟩ := obstruction_of_bad f.continuous hy hb
  let B : Closeds X := ⟨Z,Z.isClosed⟩
  let j := (vanishingIdeal B).subschemeι
  let F := morphismIterate f k
  have he : (⇑F) = (⇑f)^[k] := funext (iterate_apply f k)
  have hZ : closure (F '' (B : Set X)) = (B : Set X) := by
    change closure (F '' (Z : Set X)) = (Z : Set X)
    rw [h.support,he]
    exact h.dense.dominates (f.continuous.iterate k)
  obtain ⟨g,hg,hgj⟩ := restrict_dominant B F hZ
  let v := u.val ≫ morphismIterate f m
  have hv : v ≫ π = 𝟙 _ := by
    unfold v
    rw [Category.assoc,iterate_over f π hf,u.property]
  have hvz : v z = (⇑f)^[m] (u.val z) :=
    (Scheme.Hom.comp_apply _ _ _).trans (iterate_apply _ _ _)
  have hsub : range v ⊆ B := by
    rintro _ ⟨w,rfl⟩
    change v w ∈ (Z : Set X)
    rw [Subsingleton.elim w z,hvz,h.support]
    exact in_hull _ _ 0
  obtain ⟨w,hw⟩ := lift_field_point v B hsub
  change w ≫ j = v at hw
  have hbase : g ≫ j ≫ π = j ≫ π := by
    rw [← Category.assoc,hgj,Category.assoc,iterate_over f π hf]
  have := integral_support B Z.isIrreducible
  have := IsQuasiProjective.of_isImmersion j
  refine rational_from_integral (j ≫ π) (j.isEmbedding.isInducing.topologicalKrullDim_le.trans hd)
    g hbase ⟨w,by rw [← Category.assoc,hw,hv]⟩ z _ (hy.preimage j.continuous) ?_
  intro hh
  have he' := (lift_visits j hgj (w z) Y).mp hh
  rw [← Scheme.Hom.comp_apply w j,hw,hvz,he] at he'
  exact h.bad he'

theorem RationalCandidate.refutes (r : RationalCandidate K) : ¬ RationalDML K := by
  intro h
  let A := r.c.chain.layer 0
  have hv := h r.c.π r.c.dim.le r.c.f r.c.over r.u r.z A.carrier A.minimal.closed
  rw [r.point] at hv
  obtain ⟨p,hp,he⟩ := hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨m,hm,hmem⟩ := frequently_atTop.mp A.minimal.hits N
  apply A.proper.2
  rw [← r.c.dense p m hp]
  apply hull_subset A.minimal.closed
  intro n
  rw [ap_apply]
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_right_comm]
    exact (hN _ (by omega : N ≤ p*n+m)).mpr ih

theorem rational_iff_no_candidate :
    RationalDML K ↔ IsEmpty (RationalCandidate K) :=
  ⟨fun h => ⟨fun r => r.refutes h⟩,fun h => by
    by_contra hn
    obtain ⟨r⟩ := rational_candidate_of_failure hn
    exact h.false r⟩

/-- It suffices to exclude candidates with a rational starting point,
allowing a finite field extension of the original ground field. -/
theorem qp_iff_no_rational_candidate :
    QuasiProjectiveDML K ↔
      ∀ (L : Type) [Field L] [CharZero L] (a : Sp L ⟶ Sp K) [IsFinite a],
        IsEmpty (RationalCandidate L) := by
  rw [qp_iff_finite_rational]
  constructor
  · intro h L _ _ a _
    exact rational_iff_no_candidate.mp (h L a)
  · intro h L _ a _
    let _ := (Sp.pre a).toAlgebra
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    intro X π _ hd f hf u z Y hy
    exact rational_iff_no_candidate.mpr (h L a) π hd f hf u z Y hy

end DML
