import SplitDegree
import NumericIterateDegrees

/-! Compare the two estimates on the same splitting curve. A large
one-step degree forces the degree of the bottom curve to be bounded,
unless the top curve is one of finitely many exceptional curves. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X D : Scheme.{0}}

variable [CharZero K] [X.IsSeparated] {π : X ⟶ Sp K} [IsProjective π] {f : X ⟶ X}
    {H : X.Line} {d l : ℕ}

theorem split_degree_bound_numeric (ht : TupleBound π f H d l) (ha : H.IsAmple)
    (hf : f ≫ π = π) (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H) :
    ∃ S : Set X, S.Finite ∧ ∃ E : ℤ,
      ∀ {A B : Scheme.{0}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
        (a : A ⟶ X) (b : B ⟶ X) [IsFinite a] [IsFinite b]
        [IsProjective (a ≫ π)] [IsProjective (b ≫ π)],
      SmoothN (a ≫ π) 1 → SmoothN (b ≫ π) 1 →
      degree (canonical (a ≫ π)) ≤ 0 → -2 ≤ degree (canonical (b ≫ π)) →
      degree (canonical (b ≫ π)) ≤ 0 →
      ∀ (s : A ⟶ B) [IsFinite s] [IsDominant s], s ≫ b = a ≫ morphismIterate f (l+1) →
      s ≫ b ≫ π = a ≫ π →
      ∀ {Ω : Type} [Field Ω] (y : Sp Ω ⟶ B) (_ : ∀ z, y z = genericPoint B)
        (x : Fin (d+1) → (Sp Ω ⟶ A)), (∀ i, x i ≫ s = y) →
        Function.Injective (fun i => x i ≫ a ≫ morphismIterate f l) →
        height (a (genericPoint A)) = 1 → a (genericPoint A) ∉ S →
        degree (b.lineMap H) ≤ E := by
  obtain ⟨S,hs,N,hn,h⟩ := ht
  refine ⟨S,hs,N * (4 * ↑(d+1 : ℕ)) * (d:ℤ)^(l+1),?_⟩
  intro A B _ _ a b _ _ _ _ wa wb hka hkb hkb' s _ _ hsb hπ Ω _ y hgen x hx hi hA hS
  obtain ⟨D,_,g,u,_,_,hproj,w,split,hsep⟩ :=
    exists_splitting wb s (a ≫ morphismIterate f l) y hgen x hx hi
  have := split.finite
  have := split.dominant
  have hbase (i) : u i ≫ a ≫ π = g ≫ b ≫ π := by
    rw [← hπ,← Category.assoc,split.common]
  have hb := ample_degree_pos wb (ha.pull_affine b)
  have slope := splitting_slope wb wa w s hπ g rfl u hbase split.common split.etale
    hka hkb hkb' hb
  let v (i) := u i ≫ a
  have hv (i) : v i ≫ morphismIterate f (l+1) = g ≫ b := by
    unfold v
    rw [Category.assoc,← hsb,← Category.assoc,split.common]
  have hi' : Function.Injective (fun i => v i ≫ morphismIterate f l) := by
    intro i j e
    apply hsep
    simpa only [v,Category.assoc] using e
  have h₀ : v 0 (genericPoint D) = a (genericPoint A) := by
    unfold v
    rw [Scheme.Hom.comp_apply,(u 0).genericPoint_map]
  have hpos := ample_degree_pos w (ha.pull_affine (v 0))
  have hupper := h _ w v (g ≫ b) (by unfold v; rw [Category.assoc,hbase]) hv hi'
    (by rw [h₀]; exact hA) (by rw [h₀]; exact hS) hpos
  refine cancel_splitting_degree hpos hb (Int.natCast_nonneg _) hupper slope ?_
  have eq := degree_after_iterate_numeric π (g ≫ b ≫ π) f hf ha hp (v 0)
    (by unfold v; rw [Category.assoc,hbase]) (dim_curve w) (l+1)
  rwa [hv,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at eq

end DML.Ramification
