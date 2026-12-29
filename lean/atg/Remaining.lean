module

public import Normalize
public import OpenModel
public import DML.Expanding
public import DML.Sparse

/-! Combine the reductions for the quasi-projective theorem. A candidate
contains geometric and orbit data, not an assumption that DML fails. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Set Filter
open OAI.NumberTheory.Vojta.Geometry

def HasGeneralTypeChart {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) : Prop :=
  ∃ (U W : Scheme.{0}) (ρ : W ⟶ Sp K) (j : U ⟶ X) (p : U ⟶ W),
    GeometricallyIntegral ρ ∧ IsProjective ρ ∧ GeomLogGeneral ρ ∅ ∧
    IsOpenImmersion j ∧ IsDominant p ∧ LocallyQuasiFinite p ∧ QuasiCompact p ∧
    p ≫ ρ = j ≫ π

structure Candidate (K : Type) [Field K] [CharZero K] where
  X : Scheme.{0}
  [integral : AlgebraicGeometry.IsIntegral X]
  π : X ⟶ Sp K
  [qp : IsQuasiProjective π]
  dim : topologicalKrullDim X = 2
  normal : ∀ y : X, IsIntegrallyClosed (X.Os y)
  f : X ⟶ X
  [dom : IsDominant f]
  over : f ≫ π = π
  x : X
  full : hull f x = univ
  dense : TotallyDense f x
  distinct : Function.Injective (fun n : ℕ => (⇑f)^[n] x)
  chain : Chain f x
  different : Function.Injective (fun i => (chain.layer i).carrier)
  curves : ∀ i, height (chain.layer i).closed = 1
  sparse : ∀ E : Set X, IsClosed E → E ≠ univ → Sparse (fun n => (⇑f)^[n] x ∈ E)
  noExpansion : ∀ s : ℕ, 0 < s → ∃ j : Fin s,
    IsEmpty (Height.Estimates ((⇑f)^[s]) ((⇑f)^[j.val] x))
  noChart : (⊤ : IntermediateField ℚ K).FG → ¬ HasGeneralTypeChart π

attribute [instance] Candidate.integral Candidate.qp Candidate.dom

theorem iterate_dominant {X : Scheme} (f : X ⟶ X) [IsDominant f] (k : ℕ) :
    IsDominant (morphismIterate f k) := by
  induction k with
  | zero => rw [morphismIterate]; infer_instance
  | succ k ih => rw [morphismIterate]; infer_instance

variable {K : Type} [Field K] [CharZero K]

def HasSectionAt {Y : Scheme.{0}} (π : Y ⟶ Sp K) (x : Y) : Prop :=
  ∃ (u : sectionsOf π) (z : Sp K), u.val z = x

/-- Retain the structure map when extracting the bad iterate. -/
theorem candidate_of_normal_orbit_over {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (hnorm : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (x : X) (Y : Set X) (hy : IsClosed Y) (hbad : ¬ Visits f x Y)
    (P : ∀ Y : Scheme.{0}, (Y ⟶ Sp K) → (Y ⟶ Y) → Prop)
    (hP : ∀ k : ℕ, 0 < k → P X π (morphismIterate f k)) :
    ∃ c : Candidate K, (HasSectionAt π x → HasSectionAt c.π c.x) ∧ P c.X c.π c.f := by
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  obtain ⟨k,m,hk,Z,C,h⟩ := obstruction_of_bad f.continuous hy hbad
  let g := morphismIterate f k
  let y := (⇑f)^[m] x
  have he : (⇑g) = (⇑f)^[k] := funext (iterate_apply f k)
  have hg : Obstruction g y Y Z C := by rw [he]; exact h
  let W : IrreducibleCloseds X := ⟨univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  have hZ : Z = W := maximal_surface hd h.dimension.2 (subset_univ _)
  have full : hull g y = univ := hg.support.symm.trans
    (congrArg (fun B : IrreducibleCloseds X => (B : Set X)) hZ)
  have hdim : topologicalKrullDim X = 2 := by
    apply le_antisymm hd
    exact le_trans (show (2 : WithBot ℕ∞) ≤ ↑(height Z) from
      WithBot.coe_le_coe.mpr h.dimension.2) (height_le_krullDim Z)
  obtain ⟨D,hD,hinj⟩ := hg.backward g.continuous
  have dom : IsDominant g := iterate_dominant f k
  refine ⟨⟨X,π,hdim,hnorm,g,iterate_over f π hf k,y,full,hg.dense,hg.distinct,D,hinj,
    fun i => (D.layer i).height_one hd g.continuous hg.dense hg.distinct,?_,?_,?_⟩,?_,hP k hk⟩
  · intro E hE hnE
    exact sparse_proper hd g.continuous hg.dense hg.distinct hE
      (by rw [full]; exact ssubset_iff_subset_ne.mpr ⟨subset_univ _,hnE⟩)
  · intro s hs
    by_contra! hn
    exact Height.visits_of_large_step hd g.continuous hg.dense hg.distinct hs
      hn (D.layer 0).minimal.closed (D.layer 0).proper (D.layer 0).minimal.hits
  · rintro hK ⟨U,V,ρ,j,p,hint,hproj,hgt,hj,hp,hq,hqc,hcomm⟩
    exact hbad (open_model_dml hK hgt hd j p hcomm f hf x Y hy)

  · rintro ⟨u,z,hx⟩
    refine ⟨⟨u.val ≫ morphismIterate f m,by rw [Category.assoc,iterate_over f π hf,
      u.property]⟩,z,?_⟩
    exact (Scheme.Hom.comp_apply u.val (morphismIterate f m) z).trans
      (by rw [iterate_apply,hx])

/-- Keep an additional property of the endomorphism if it holds for all
positive iterates. This records the map on the original normal surface. -/
theorem candidate_of_normal_orbit_with {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (hnorm : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (x : X) (Y : Set X) (hy : IsClosed Y) (hbad : ¬ Visits f x Y)
    (P : ∀ Y : Scheme.{0}, (Y ⟶ Y) → Prop)
    (hP : ∀ k : ℕ, 0 < k → P X (morphismIterate f k)) :
    ∃ c : Candidate K, (HasSectionAt π x → HasSectionAt c.π c.x) ∧ P c.X c.f := by
  exact candidate_of_normal_orbit_over π hd hnorm f hf x Y hy hbad
    (fun Z _ g => P Z g) hP

/-- The extracted candidate retains rationality of the initial point. -/
theorem candidate_of_normal_orbit {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (hnorm : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (x : X) (Y : Set X) (hy : IsClosed Y) (hbad : ¬ Visits f x Y) :
    ∃ c : Candidate K, HasSectionAt π x → HasSectionAt c.π c.x := by
  obtain ⟨c,hc,_⟩ := candidate_of_normal_orbit_with π hd hnorm f hf x Y hy hbad
    (fun _ _ => True) (fun _ _ => trivial)
  exact ⟨c,hc⟩

theorem candidate_of_failure (hn : ¬ QuasiProjectiveDML K) : Nonempty (Candidate K) := by
  have hc := mt (qp_iff_normal K).mpr hn
  unfold NormalSurfaceDML SchemeDML at hc
  push Not at hc
  obtain ⟨X,intX,π,hqp,hd,hnorm,f,hdom,hf,x,Y,hy,hbad⟩ := hc
  obtain ⟨c,_⟩ := candidate_of_normal_orbit π hd hnorm f hf x Y hy hbad
  exact ⟨c⟩

theorem Candidate.refutes (c : Candidate K) : ¬ QuasiProjectiveDML K := by
  intro complete
  let A := c.chain.layer 0
  have hfull (a b : ℕ) (ha : 0 < a) :
      hull ((⇑c.f)^[a]) ((⇑c.f)^[b] c.x) = univ :=
    (c.dense a b ha).trans c.full
  have hproper : (A.closed : Set c.X) ≠ univ :=
    fun he => A.proper.2 ((subset_univ _).trans he.ge)
  exact (qp_iff_dense K).mp complete c.π c.dim.le c.f c.over c.x hfull
    c.distinct A.closed (c.curves 0) hproper A.minimal.hits

/-- Exact remaining task for a fixed characteristic-zero base. -/
theorem qp_iff_no_candidate : QuasiProjectiveDML K ↔ IsEmpty (Candidate K) :=
  ⟨fun h => ⟨fun c => c.refutes h⟩,fun he => by
    by_contra hn
    obtain ⟨c⟩ := candidate_of_failure hn
    exact he.false c⟩

end DML
