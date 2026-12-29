module

public import OrderedModels
public import OAI.NumberTheory.Vojta.Geometry.Birational.Existence

/-! Apply the canonical estimate to the resolution of each integral
ordered cover. The coordinates on the cover itself need not be smooth. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} [IsProjective π] {f : X ⟶ X} {d l : ℕ}

theorem resolve_ordered (ho : OrderedBig π f d l)
    {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W] (ρ : W ⟶ Sp K)
    [IsProper ρ] (dim : topologicalKrullDim W = 2)
    (v : Fin (d+1) → (W ⟶ X)) (hv : ∀ i, IsDominant (v i))
    (hπ : ∀ i, v i ≫ π = ρ)
    (hi : Function.Injective (fun i => v i ≫ morphismIterate f l))
    (g : W ⟶ X) (hg : ∀ i, v i ≫ morphismIterate f (l+1) = g) :
    LogGeneral ρ ∅ := by
  have := IsProjective.isProper π
  have := sep_of_sep π
  obtain ⟨Y,p,hp⟩ := exists_resolves ρ isClosed_empty (Set.empty_ne_univ (α := W))
  have := hp.integral
  have := hp.projective
  have := hp.proper_comp
  have := hp.snc.smooth
  have := hp.birat.isDominant
  have hdim : topologicalKrullDim Y = 2 := by
    obtain ⟨U,j,_,_,_,_⟩ := hp.birat
    have : Nonempty U := j.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion j
    exact (dim_open (p ≫ ρ) j).symm.trans ((dim_open ρ (j ≫ p)).trans dim)
  have hb : Big (canonical (p ≫ ρ)) := by
    apply ho _ hdim (fun i => p ≫ v i) (fun i => by have := hv i; infer_instance)
      (fun i => by rw [Category.assoc,hπ]) _ (p ≫ g)
    · intro i; rw [Category.assoc,hg]
    · intro i j e
      apply hi
      apply ext_of_isDominant p
      simpa only [Category.assoc] using e
  refine ⟨Y,p,hp,?_⟩
  rw [Set.preimage_empty,logCanonical]
  have e := (LineBundle.Isomorphic.refl (canonical (p ≫ ρ))).mul boundaryLine_empty
  rw [mul_one] at e
  exact hb.of_isomorphic e.symm

end DML.Ramification
