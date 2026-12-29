module

public import PointSamples
public import LayerValues

/-! A fixed finite set of visits on the initial curve suffices.
Each layer maps onto the previous one, so the same number of distinct
bounded-height points is available on every layer. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Function Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open DML.Equations

variable (t : ArithmeticCandidate)

theorem rational_samples (n r : ℕ) :
    ∃ u : Fin r → t.r.c.X.pt t.K, (∀ i, (u i).hom ≫ t.r.c.π = 𝟙 _) ∧
      (∀ i, (u i).support ∈ (t.r.c.chain.layer n).carrier) ∧
      Function.Injective (fun i => (u i).support) := by
  let c := t.r.c
  obtain ⟨τ,ht,hh⟩ := Nat.exists_strictMono_subsequence
    (P := fun m => (⇑c.f)^[m] c.x ∈ (c.chain.layer n).carrier)
    (fun i => frequently_atTop.mp (c.chain.layer n).minimal.hits (i+1))
  choose v hv using c.orbit_sections t.r.u t.r.z t.r.point
  let u (i : Fin r) : c.X.pt t.K := ⟨(v (τ i.val)).val⟩
  have e (i : Fin r) : (u i).support = (⇑c.f)^[τ i.val] c.x := by
    change (v _).val (IsLocalRing.closedPoint t.K) = _
    exact (congrArg (v (τ i.val)).val (Subsingleton.elim _ t.r.z)).trans (hv _)
  refine ⟨u,fun i => (v _).property,fun i => (e i).symm ▸ hh _,?_⟩
  exact fun i j eq => Fin.ext (ht.injective (c.distinct
    ((e i).symm.trans (eq.trans (e j)))))

variable [IsProjective t.r.c.π]

theorem closed_above {y : t.r.c.X} (hy : y ∈ (t.r.c.chain.layer 0).carrier)
    (hc : IsClosed {y}) (n : ℕ) :
    ∃ z ∈ (t.r.c.chain.layer n).carrier, IsClosed {z} ∧ (⇑t.r.c.f)^[n] z = y := by
  have := qp_noetherian t.r.c.π
  have := IsProjective.isProper t.r.c.π
  have : IsProper (t.r.c.f ≫ t.r.c.π) := by rw [t.r.c.over]; infer_instance
  have := IsProper.of_comp t.r.c.f t.r.c.π
  induction n with
  | zero => exact ⟨_,hy,hc,rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,hcl,he⟩ := ih
    let U := (t.r.c.chain.layer (n+1)).carrier
    have hu : IsClosed U := (t.r.c.chain.layer (n+1)).minimal.closed
    have eq : t.r.c.f '' U = (t.r.c.chain.layer n).carrier :=
      (t.r.c.f.isClosedMap _ hu).closure_eq.symm.trans (t.r.c.chain.link n)
    obtain ⟨z,hz,hez⟩ := eq.ge hx
    obtain ⟨a,⟨ha,ha'⟩,hca⟩ := (hu.inter (hcl.preimage t.r.c.f.continuous)).exists_closed_singleton
      ⟨z,hz,hez⟩
    exact ⟨a,ha,hca,by rw [iterate_succ_apply,show t.r.c.f a = x from ha',he]⟩

theorem bounded_samples [NumberField t.K] {H : t.r.c.X.Line} {d : ℕ}
    (hp : (t.r.c.f.lineMap H).Isomorphic (H^d)) (hd : 1 < d)
    {m n : ℕ} (s : Fin n → t.r.c.X.Raw) (hs : ∀ j, (H^m).Reg (s j)) (r : ℕ) :
    ∃ B : ℝ, ∀ l : ℕ, ∃ p : Fin r → t.r.c.X.pt (AlgebraicClosure t.K),
      (∀ i, (p i).hom ≫ t.r.c.π = geomBase t.K) ∧
      (∀ i, (p i).support ∈ (t.r.c.chain.layer l).carrier) ∧
      Function.Injective (fun i => (p i).support) ∧
      ∀ i, (fun j => (p i).eval (s j)) ≠ 0 →
        projectiveHeight (fun j => (p i).eval (s j)) ≤ B := by
  have := IsProjective.isProper t.r.c.π
  obtain ⟨u,hu,hm,hi⟩ := t.rational_samples 0 r
  have hc (i) : IsClosed {(u i).support} := by
    have : IsProper ((u i).hom ≫ t.r.c.π) := by rw [hu]; infer_instance
    have := IsProper.of_comp (u i).hom t.r.c.π
    have h := (u i).hom.isClosedMap.isClosed_range
    have e : range (u i).hom = {(u i).support} :=
      Subset.antisymm (by
        rintro _ ⟨z,rfl⟩
        exact congrArg (u i).hom (Subsingleton.elim _ _)) (singleton_subset_iff.mpr (mem_range_self _))
    rwa [e] at h
  obtain ⟨B,hB⟩ := bounded_lifts t.r.c.π t.r.c.f hp hd s hs (fun i => (u i).support)
  refine ⟨B,fun l => ?_⟩
  choose z hz hcl he using fun i => t.closed_above (hm i) (hc i) l
  choose p hp' hsup hb using fun i => hB i (z i) (hcl i) l (he i)
  refine ⟨p,hp',fun i => by rw [hsup]; exact hz i,?_,hb⟩
  intro i j eq
  apply hi
  have e : z i = z j := (hsup i).symm.trans (eq.trans (hsup j))
  exact (he i).symm.trans ((congrArg ((⇑t.r.c.f)^[l]) e).trans (he j))

end DML.ArithmeticCandidate
