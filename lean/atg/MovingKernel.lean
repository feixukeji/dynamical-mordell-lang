import PencilFrame
import TangentLine
import ExpandingDegree
import SingleFibreLength

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical

private theorem pair_generates {K R : Type} [Field K] [CommRing R]
    [IsRegularLocalRing R] (ι : K →+* R) (σ : R →+* K) [IsLocalHom σ]
    (hι : ∀ a, σ (ι a) = a) (hd : embeddingDim R = 2)
    {x y : R} (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hxy : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → ι a * x + ι b * y ∉ maximalIdeal R ^ 2) :
    maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y} := by
  classical
  have hs (z : R) : z - ι (σ z) ∈ maximalIdeal R := subtract_constant ι σ hι z
  have hres : Function.Surjective (fun a : K => residue R (ι a)) := by
    intro b
    obtain ⟨z,rfl⟩ := residue_surjective b
    refine ⟨σ z, ?_⟩
    have h := (residue_eq_zero_iff _).mpr (hs z)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  let z : Fin 2 → maximalIdeal R := ![⟨x,hx⟩,⟨y,hy⟩]
  have hi : LinearIndependent (ResidueField R) (fun i => jet R (z i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    choose c hc using fun i => hres (g i)
    have hg' : (∑ i, ι (c i) * (z i).val) ∈ maximalIdeal R ^ 2 := by
      have hh : jet R (∑ i, (ι (c i)) • z i) = 0 := by
        rw [map_sum]
        calc
          _ = ∑ i, g i • jet R (z i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul, ← hc i]
            exact (IsScalarTower.algebraMap_smul (ResidueField R) (ι (c i)) _).symm
          _ = 0 := hg
      have hh' := ((maximalIdeal R).toCotangent_eq_zero _).mp hh
      change (↑(∑ i, ι (c i) • z i) : R) ∈ maximalIdeal R ^ 2 at hh'
      simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hh'
    have hc0 : c 0 = 0 ∧ c 1 = 0 := by
      by_contra! h
      apply hxy (c 0) (c 1) (by tauto)
      simpa [Fin.sum_univ_two, z] using hg'
    intro i
    fin_cases i
    · simpa [hc0.1] using (hc 0).symm
    · simpa [hc0.2] using (hc 1).symm
  have hker := IsRegularLocalRing.ker_eq_span (residue R) residue_surjective z
    (fun i => (residue_eq_zero_iff _).mpr (z i).property) hi
  have hc : Nat.card (Fin 2) = (RingHom.ker (residue R)).cotangentRank := by
    rw [show RingHom.ker (residue R) = maximalIdeal R from
      Ideal.ext fun t => residue_eq_zero_iff t]
    have ht : (maximalIdeal R).cotangentImage = ⊤ := by
      apply top_unique
      intro v _
      obtain ⟨a,rfl⟩ := (maximalIdeal R).toCotangent_surjective v
      exact Ideal.mem_cotangentImage.mpr ⟨a,a.property,rfl⟩
    rw [Ideal.cotangentRank,ht,finrank_top]
    change Nat.card (Fin 2) = embeddingDim R
    simpa using hd.symm
  specialize hker hc
  rw [show RingHom.ker (residue R) = maximalIdeal R from
    Ideal.ext fun t => residue_eq_zero_iff t] at hker
  rw [hker]
  have hr : range (fun i => (z i).val) = {x,y} := by
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [z]
    · intro ht
      rcases ht with rfl | ht
      · exact ⟨0,rfl⟩
      · exact ⟨1,ht.symm⟩
  rw [hr, Ideal.span_insert]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem moving_kernel {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p : space K} (hp' : p ∈ exceptionalPoints f) :
    ∃ m : Line K, f p ∈ m.carrier ∧ ∃ s : (space K).Raw, (hyperplane K).Reg s ∧
      (∀ z, ¬ IsUnit (s z) ↔ z ∈ m.carrier) ∧
      f.rawMap s p ∈ maximalIdeal ((space K).Os p)^2 := by
  classical
  have := integral K
  have hpc : IsClosed {p} := hp'.1
  have hfc : IsClosed {f p} := by simpa using f.isClosedMap _ hpc
  have hsing : (⇑f) ⁻¹' {f p} = {p} := by
    obtain ⟨_,n,hn,hfix,huniq⟩ := hp'
    apply Set.Subset.antisymm
    · intro y hy
      apply huniq y
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Function.iterate_succ_apply, show f y = f p from hy,
        ← Function.iterate_succ_apply, hfix]
    · exact singleton_subset_iff.mpr rfl
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K)
    (fun z => by rw [hdim.rdim, hdim.rdim])
  have := IsProjective.isProper (base K)
  have hlen := singleton_length (base K) f p hfc hsing
  have hdeg := expanding_degree (base K) f hf (surface K) (ample K) (by decide : 1 < 2) hp
  have hreg := (base K).isRegularLocalRing p
  obtain ⟨σ,hσ,hι⟩ := exists_stalk_coefficient_retraction (base K) p hpc
  have := hσ
  obtain ⟨u⟩ := PencilFrame.exists_frame hfc
  let x := f.mapOs p u.X
  let y := f.mapOs p u.Y
  let ι := (base K).spOs p
  have hx : x ∈ maximalIdeal ((space K).Os p) :=
    map_maximalIdeal_le _ (Ideal.mem_map_of_mem _
      (mem_nonunits_iff.mpr ((u.vanish _).mpr rfl).1))
  have hy : y ∈ maximalIdeal ((space K).Os p) :=
    map_maximalIdeal_le _ (Ideal.mem_map_of_mem _
      (mem_nonunits_iff.mpr ((u.vanish _).mpr rfl).2))
  have hcoef (k : K) : f.mapOs p ((base K).spOs (f p) k) = ι k := by
    dsimp [ι]
    rw [Scheme.Hom.spOs_apply, Scheme.Hom.spOs_apply]
    change f.rawMap ((base K).spCoord k) p = _
    rw [← Scheme.Hom.comp_spCoord f (base K) k, hf]
  have hval (a b : K) : f.rawMap (u.form a b) p = ι a * x + ι b * y := by
    rw [Scheme.Hom.rawMap_apply]
    rw [u.at_vertex, map_add, map_mul, map_mul, hcoef, hcoef]
  have hex : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧
      ι a * x + ι b * y ∈ maximalIdeal ((space K).Os p)^2 := by
    by_contra! hn
    have hm : maximalIdeal ((space K).Os p) = Ideal.span {x} ⊔ Ideal.span {y} :=
      pair_generates ι σ hι (plane_embedding_dim hpc) hx hy (fun a b hab => hn a b hab)
    have he : (maximalIdeal ((space K).Os (f p))).map (f.mapOs p) =
        maximalIdeal ((space K).Os p) := by
      rw [u.gen, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
        Set.image_singleton, Set.image_singleton, hm]
    change Module.length ((space K).Os p) ((space K).Os p ⧸ _) = _ at hlen
    rw [he] at hlen
    have hone : Module.length ((space K).Os p)
        (((space K).Os p) ⧸ maximalIdeal ((space K).Os p)) = 1 :=
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal _).out)
    rw [hone] at hlen
    have : coverDegree f = 1 := by exact_mod_cast hlen.symm
    omega
  obtain ⟨a,b,hab,hab'⟩ := hex
  obtain ⟨m,hm,hme⟩ := u.line hab
  exact ⟨m,hm,u.form a b,u.reg _ _,hme,by rw [hval]; exact hab'⟩

end DML.ProjectivePlane
