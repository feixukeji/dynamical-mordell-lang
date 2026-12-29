module

public import ContractedCurve

/-! The deletion step of §12.3 in generic degree one. If only
finitely many curves eventually contract to dense closed orbits,
their complement is a nonempty forward invariant open. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Function
open OAI.NumberTheory.Vojta.Geometry
variable {X : Scheme.{0}}

/-- Generic points of curves contracted by some iterate to a closed point
whose forward orbit is dense. The whole surface cannot occur since
dominance preserves the generic point. -/
def contractedToDense (f : X ⟶ X) : Set X :=
  {z | ¬ IsClosed {z} ∧ ∃ n : ℕ, IsClosed {(⇑f)^[n] z} ∧ hull f ((⇑f)^[n] z) = univ}

theorem predecessor_in_open [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [JacobsonSpace X] (f : X ⟶ X) [LocallyOfFiniteType f] [IsSeparated f]
    (hn : ∀ x, IsIntegrallyClosed (X.Os x)) (hb : Birat f)
    (U : X.Opens) {x z : X} (hx : x ∈ U) (hz : z ∈ contractedToDense f) (h : z ⤳ f x) :
    ∃ w ∈ U, w ∈ contractedToDense f := by
  obtain ⟨w,hw,hc,hs⟩ : ∃ w ∈ U, ¬ IsClosed {w} ∧ z ⤳ f w := by
    by_cases hq : f.QuasiFiniteAt x
    · let V := f.quasiFiniteLocus
      have ho : IsOpenImmersion (V.ι ≫ f) := birat_quasi_open hn f hb
      have hopen : IsOpen ((V.ι ≫ f) '' (V.ι ⁻¹' (U : Set X))) :=
        (V.ι ≫ f).isOpenMap _ (U.isOpen.preimage V.ι.continuous)
      obtain ⟨w,hw,he⟩ := h.mem_open hopen ⟨⟨x,hq⟩,hx,rfl⟩
      change f (V.ι w) = z at he
      refine ⟨V.ι w,hw,fun hcl => ?_,by rw [he]⟩
      have ht : IsClosed {f (V.ι w)} := f.closePoints_subset_preimage_closedPoints
        (show V.ι w ∈ closedPoints X from hcl)
      exact hz.1 (he ▸ ht)
    · obtain ⟨w,hw,he,hc⟩ := nonclosed_in_open f U x hx hq
      exact ⟨w,hw,hc,by rwa [he]⟩
  obtain ⟨n,hcl,hd⟩ := hz.2
  have eq : (⇑f)^[n+1] w = (⇑f)^[n] z := by
    rw [iterate_succ_apply]
    exact (hs.map (f.continuous.iterate n)).mem_closed hcl rfl
  exact ⟨w,hw,hc,n+1,eq.symm ▸ hcl,eq.symm ▸ hd⟩

theorem deletion_open [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [JacobsonSpace X] (f : X ⟶ X) [LocallyOfFiniteType f] [IsSeparated f]
    (hn : ∀ x, IsIntegrallyClosed (X.Os x)) (hb : Birat f)
    (hfin : (contractedToDense f).Finite) :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ MapsTo f U U ∧
      ∀ w ∈ U, w ∉ contractedToDense f := by
  have := hb.isDominant
  have := hfin.to_subtype
  let D := ⋃ z : contractedToDense f, closure ({z.val} : Set X)
  have hd : IsClosed D := isClosed_iUnion_of_finite fun _ => isClosed_closure
  let U : X.Opens := ⟨Dᶜ,hd.isOpen_compl⟩
  have hu (w : X) (hw : w ∈ U) (hc : w ∈ contractedToDense f) : False :=
    hw (mem_iUnion.mpr ⟨⟨w,hc⟩,subset_closure rfl⟩)
  refine ⟨U,⟨genericPoint X,?_⟩,?_,hu⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp (show genericPoint X ∈ D from h)
    have eq : z.val = genericPoint X :=
      ((specializes_iff_mem_closure.mpr hz).antisymm (genericPoint_specializes _)).eq
    obtain ⟨hnc,n,hc,_⟩ := z.property
    have hfix : (⇑f)^[n] z.val = z.val := by
      rw [eq]
      exact iterate_fixed (fixes_generic f) n
    exact hnc (hfix ▸ hc)
  · intro x hx h
    obtain ⟨z,hz⟩ := mem_iUnion.mp (show f x ∈ D from h)
    obtain ⟨w,hw,hc⟩ := predecessor_in_open f hn hb U hx z.property
      (specializes_iff_mem_closure.mpr hz)
    exact hu w hw hc

end DML
