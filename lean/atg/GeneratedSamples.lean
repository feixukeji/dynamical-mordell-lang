module

public import GeneratedLifts
public import LayerSamples

/-! Uniform tests for arbitrarily deep samples on actual backward layers. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable (t : ArithmeticCandidate) [IsProjective t.r.c.π]

theorem generated_samples
    (g : Specialization.Geometric t.K (AlgebraicClosure t.K) (AlgebraicClosure ℚ))
    {H : t.r.c.X.Line} (ha : H.IsAmple) {d : ℕ}
    (hp : (t.r.c.f.lineMap H).Isomorphic (H^d)) (hd : 1 < d)
    {m n : ℕ} (s : Fin n → t.r.c.X.Raw) (hs : ∀ j, (H^m).Reg (s j)) (r : ℕ) :
    ∃ B : ℝ, ∀ l : ℕ, ∃ p : Fin r → t.r.c.X.pt (AlgebraicClosure t.K),
      (∀ i, (p i).hom ≫ t.r.c.π = geomBase t.K) ∧
      (∀ i, (p i).support ∈ (t.r.c.chain.layer l).carrier) ∧
      Function.Injective (fun i => (p i).support) ∧
      ∀ i, (fun j => (p i).eval (s j)) ≠ 0 →
        g.Projective (fun j => (p i).eval (s j)) B := by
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
  obtain ⟨B,hB⟩ := Specialization.Geometric.backward_sections t.r.c.π g t.r.c.f
    t.r.c.over ha hp hd s hs u hu
  refine ⟨B,fun l => ?_⟩
  choose z hz hcl he using fun i => t.closed_above (hm i) (hc i) l
  choose p hp' hsup using fun i => Specialization.Geometric.geometric_lift t.r.c.π (z i) (hcl i)
  have hb (i) (_ : (fun j => (p i).eval (s j)) ≠ 0) :=
    hB (p i) (hp' i) i l (by rw [hsup]; exact he i)
  refine ⟨p,hp',fun i => by rw [hsup]; exact hz i,?_,hb⟩
  intro i j eq
  apply hi
  have e : z i = z j := (hsup i).symm.trans (eq.trans (hsup j))
  exact (he i).symm.trans ((congrArg ((⇑t.r.c.f)^[l]) e).trans (he j))

end DML.ArithmeticCandidate
