module

public import DML.Schemes
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The geometric reduction to integral components, with the induced
reduced closed subscheme structure rather than just a subspace. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open AlgebraicGeometry.Scheme.IdealSheafData

variable {X S : Scheme}

theorem reduced_support (Z : Closeds X) :
    AlgebraicGeometry.IsReduced (vanishingIdeal Z).subscheme := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _
    (vanishingIdeal Z).subschemeCover.openCover).mpr
  change ∀ U : X.affineOpens, AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U.1) ⧸ (vanishingIdeal Z).ideal U)))
  intro U
  apply (affine_isReduced_iff _).mpr
  change _root_.IsReduced (Γ(X, U.1) ⧸ (vanishingIdeal Z).ideal U)
  rw [← Ideal.isRadical_iff_quotient_reduced,vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem integral_support (Z : Closeds X) (hi : IsIrreducible (Z : Set X)) :
    AlgebraicGeometry.IsIntegral (vanishingIdeal Z).subscheme := by
  have := reduced_support Z
  have : IrreducibleSpace (vanishingIdeal Z).subscheme :=
    Subtype.irreducibleSpace (show IsIrreducible ((vanishingIdeal Z).support : Set X) by
      rwa [coe_support_vanishingIdeal])
  exact isIntegral_of_irreducibleSpace_of_isReduced _

def morphismIterate (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n+1 => morphismIterate f n ≫ f

theorem iterate_apply (f : X ⟶ X) (n : ℕ) (x : X) :
    morphismIterate f n x = (⇑f)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [morphismIterate,Scheme.Hom.comp_apply,ih,Function.iterate_succ_apply']

theorem iterate_over (f : X ⟶ X) (π : X ⟶ S) (hf : f ≫ π = π) (n : ℕ) :
    morphismIterate f n ≫ π = π := by
  induction n with
  | zero => simp [morphismIterate]
  | succ n ih => rw [morphismIterate,Category.assoc,hf,ih]

theorem restrict_dominant (Z : Closeds X) (f : X ⟶ X)
    (he : closure (f '' (Z : Set X)) = (Z : Set X)) :
    ∃ g : (vanishingIdeal Z).subscheme ⟶ (vanishingIdeal Z).subscheme,
      IsDominant g ∧ g ≫ (vanishingIdeal Z).subschemeι = (vanishingIdeal Z).subschemeι ≫ f := by
  let I := vanishingIdeal Z
  let j := I.subschemeι
  have h : I ≤ I.map f := by
    unfold I
    rw [map_vanishingIdeal]
    exact vanishingIdeal_antimono (show closure (f '' (Z : Set X)) ⊆ Z from he.le)
  let g := subschemeMap I I f h
  have hg : g ≫ j = j ≫ f := subschemeMap_subschemeι I I f h
  refine ⟨g,⟨denseRange_iff_closure_range.mpr ?_⟩,hg⟩
  have hj : range j = (Z : Set X) := (range_subschemeι I).trans (coe_support_vanishingIdeal Z)
  have hm : j '' range g = f '' range j := by
    rw [← range_comp,← range_comp]
    exact congrArg (fun u => range (⇑(u : I.subscheme ⟶ X))) hg
  rw [j.isEmbedding.isInducing.closure_eq_preimage_closure_image,hm,hj,he,← hj]
  exact preimage_range _

theorem lift_visits {Z : Scheme} {g : Z ⟶ Z} {f : X ⟶ X} (j : Z ⟶ X)
    (h : g ≫ j = j ≫ f) (z : Z) (Y : Set X) :
    Visits g z (j ⁻¹' Y) ↔ Visits f (j z) Y := by
  have hs : Function.Semiconj j g f :=
    fun w => congrArg (fun u : Z ⟶ X => u w) h
  unfold Visits
  simp only [mem_preimage, (hs.iterate_right _).eq]

/-- Restriction to a genuine dominant self-morphism of a closed integral
subscheme over the same base. No assumption of reducedness or dominance
on the original endomorphism is necessary. -/
theorem reduce_to_integral [AlgebraicGeometry.IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (π : X ⟶ S) (f : X ⟶ X) (hf : f ≫ π = π)
    (core : ∀ (Z : Scheme) [AlgebraicGeometry.IsIntegral Z] (j : Z ⟶ X) [IsClosedImmersion j],
      topologicalKrullDim Z ≤ 2 → ∀ (g : Z ⟶ Z) [IsDominant g],
        g ≫ j ≫ π = j ≫ π → ∀ z : Z,
        (∀ a b : ℕ, 0 < a → hull ((⇑g)^[a]) ((⇑g)^[b] z) = univ) →
        ∀ T : Set Z, IsClosed T → Visits g z T) :
    SchemeDML f := by
  intro x Y hy
  by_contra hb
  obtain ⟨k,m,hk,Z,C,h⟩ := obstruction_of_bad f.continuous hy hb
  let B : Closeds X := ⟨Z,Z.isClosed⟩
  let I := vanishingIdeal B
  let j := I.subschemeι
  let F := morphismIterate f k
  have eq : (⇑F) = (⇑f)^[k] := funext (iterate_apply f k)
  have hZ : closure (F '' (B : Set X)) = (B : Set X) := by
    change closure (F '' (Z : Set X)) = (Z : Set X)
    rw [h.support,eq]
    exact h.dense.dominates (f.continuous.iterate k)
  obtain ⟨g,hg,hgj⟩ := restrict_dominant B F hZ
  have := integral_support B Z.isIrreducible
  have hj : range j = (Z : Set X) := (range_subschemeι I).trans (coe_support_vanishingIdeal B)
  have hx : (⇑f)^[m] x ∈ range j := by rw [hj,h.support]; exact in_hull _ _ 0
  obtain ⟨z,hz⟩ := hx
  have hbase : g ≫ j ≫ π = j ≫ π := by
    rw [← Category.assoc,hgj,Category.assoc,iterate_over f π hf]
  have hD := core _ j (j.isEmbedding.isInducing.topologicalKrullDim_le.trans hdim) g hbase
  have sem : Function.Semiconj j g ((⇑f)^[k]) := by
    rw [← eq]
    exact fun w => congrArg (fun u : I.subscheme ⟶ X => u w) hgj
  have dense (a b : ℕ) (ha : 0 < a) : hull ((⇑g)^[a]) ((⇑g)^[b] z) = univ := by
    unfold hull
    rw [j.isEmbedding.isInducing.closure_eq_preimage_closure_image, ← range_comp]
    have happ (n : ℕ) : j (((⇑g)^[a])^[n] ((⇑g)^[b] z)) =
        ((⇑f)^[k])^[a] ^[n] (((⇑f)^[k])^[b] ((⇑f)^[m] x)) := by
      rw [((sem.iterate_right a).iterate_right n).eq,(sem.iterate_right b).eq,hz]
    simp only [Function.comp_def,happ]
    change j ⁻¹' hull (((⇑f)^[k])^[a]) (((⇑f)^[k])^[b] ((⇑f)^[m] x)) = _
    rw [h.dense a b ha,← h.support,← hj,preimage_range]
  have hvisit := (lift_visits j hgj z Y).mp (hD z dense _ (hy.preimage j.continuous))
  rw [hz,eq] at hvisit
  exact h.bad hvisit

end DML
