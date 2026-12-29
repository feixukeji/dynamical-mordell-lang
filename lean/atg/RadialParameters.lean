module

public import ProjectionForms
public import TangentLine
public import PencilDegreeMap

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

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

private theorem section_add_stalk {K : Type} [Field K] (p : space K)
    (a b : Fin 3 → K) (α β : K) :
    linearSection (α • a + β • b) p =
      (base K).spOs p α * linearSection a p + (base K).spOs p β * linearSection b p := by
  classical
  have he (c : Fin 3 → K) : linearSection c p =
      ∑ i, (base K).spOs p (c i) * PSpace.relX (Sp K) i p :=
    combination_stalk _ _ _ _
  simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem another_line {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hp : IsClosed {p}) (m : Line K) (hm : p ∈ m.carrier) :
    ∃ l : Line K, p ∈ l.carrier ∧ l.carrier ≠ m.carrier := by
  have := IsProjective.isProper (base K)
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  obtain ⟨q,hqm,hqc⟩ := nonempty_inter_closedPoints
    (show (m.carrierᶜ).Nonempty from Set.nonempty_compl.mpr m.proper) m.closed.isOpen_compl.isLocallyClosed
  have hne : p ≠ q := fun h => hqm (h ▸ hm)
  obtain ⟨l,hl,hlq⟩ := Line.through hp hqc hne
  exact ⟨l,hl,fun h => hqm (h ▸ hlq)⟩

theorem radial_parameters {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (p : space K) (hp : IsClosed {p}) :
    ∃ a b : Fin 3 → K,
      (∀ z : space K, (¬ IsUnit (linearSection a z) ∧ ¬ IsUnit (linearSection b z)) ↔ z = p) ∧
      (∀ α β : K, α ≠ 0 ∨ β ≠ 0 → α • a + β • b ≠ 0) ∧
      maximalIdeal ((space K).Os p) =
        Ideal.span {linearSection a p} ⊔ Ideal.span {linearSection b p} := by
  classical
  obtain ⟨a,b,hab,hi⟩ := projection_forms p hp
  obtain ⟨σ,hσ,hι⟩ := exists_stalk_coefficient_retraction (base K) p hp
  have := hσ
  have := (base K).isRegularLocalRing p
  have hpa : linearSection a p ∈ maximalIdeal ((space K).Os p) :=
    mem_nonunits_iff.mpr ((hab p).mpr rfl).1
  have hpb : linearSection b p ∈ maximalIdeal ((space K).Os p) :=
    mem_nonunits_iff.mpr ((hab p).mpr rfl).2
  have hxy (α β : K) (hn : α ≠ 0 ∨ β ≠ 0) :
      (base K).spOs p α * linearSection a p +
        (base K).spOs p β * linearSection b p ∉ maximalIdeal ((space K).Os p)^2 := by
    let c := α • a + β • b
    have hc : c ≠ 0 := hi α β hn
    obtain ⟨m,hm⟩ := Line.of_combination c hc
    have hpm : p ∈ m.carrier := by
      apply (hm p).mp
      change ¬ IsUnit (linearSection c p)
      rw [show linearSection c p = _ from section_add_stalk p a b α β]
      exact mem_nonunits_iff.mp ((maximalIdeal _).add_mem
        ((maximalIdeal _).mul_mem_left _ hpa) ((maximalIdeal _).mul_mem_left _ hpb))
    obtain ⟨l,hl,hne⟩ := another_line hp m hpm
    rw [← section_add_stalk]
    exact section_not_square l m hne hp hl hpm
      (DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _) hm
  exact ⟨a,b,hab,hi,pair_generates ((base K).spOs p) σ hι
    (plane_embedding_dim hp) hpa hpb hxy⟩

private theorem section_add_eval {K : Type} [Field K] (x : (space K).pt K)
    (hx : x.hom ≫ base K = 𝟙 _) (a b : Fin 3 → K) (r s : K) :
    x.eval (linearSection (r • a + s • b)) =
      r * x.eval (linearSection a) + s * x.eval (linearSection b) := by
  have he (c : Fin 3 → K) : x.eval (linearSection c) =
      ∑ i, c i * x.eval (PSpace.relX (Sp K) i) :=
    DML.Equations.evaluate _ _ _ _ hx
  simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

private theorem nonunit_eval {K : Type} [Field K] {X : Scheme.{0}}
    (x : X.pt K) (t : X.Raw) : ¬ IsUnit (t x.support) ↔ x.eval t = 0 := by
  rw [Scheme.pt.eval_eq_zero_iff]
  exact mem_nonunits_iff.symm

theorem radial_line_equation {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hp : IsClosed {p}) (a b : Fin 3 → K)
    (hab : ∀ z : space K, (¬ IsUnit (linearSection a z) ∧
      ¬ IsUnit (linearSection b z)) ↔ z = p)
    (hi : ∀ α β : K, α ≠ 0 ∨ β ≠ 0 → α • a + β • b ≠ 0)
    (l : Line K) (hl : p ∈ l.carrier) :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ z : space K, ¬ IsUnit (linearSection (α • a + β • b) z) ↔ z ∈ l.carrier := by
  classical
  obtain ⟨q,hql,hqp,hqc⟩ := l.second_image hp hl
  let P : (space K).pt K := ⟨pointOfClosedPoint (base K) p hp⟩
  let Q : (space K).pt K := ⟨pointOfClosedPoint (base K) q hqc⟩
  have := IsProjective.isProper (base K)
  have hP : P.support = p := pointOfClosedPoint_apply ..
  have hQ : Q.support = q := pointOfClosedPoint_apply ..
  have hPo : P.hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp ..
  have hQo : Q.hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp ..
  let A := Q.eval (linearSection a)
  let B := Q.eval (linearSection b)
  have hn : B ≠ 0 ∨ -A ≠ 0 := by
    by_contra! h
    have ha : A = 0 := neg_eq_zero.mp h.2
    have hb : B = 0 := h.1
    have he : q = p := (hab q).mp
      ⟨hQ ▸ (nonunit_eval Q _).mpr ha, hQ ▸ (nonunit_eval Q _).mpr hb⟩
    exact hqp he
  let c := B • a + (-A) • b
  obtain ⟨m,hm⟩ := Line.of_combination c (hi _ _ hn)
  have hpc : p ∈ m.carrier := by
    apply (hm p).mp
    change ¬ IsUnit (linearSection c p)
    rw [← hP, nonunit_eval]
    change P.eval (linearSection (B • a + (-A) • b)) = 0
    rw [section_add_eval P hPo]
    have ha := (nonunit_eval P _).mp (hP.symm ▸ ((hab p).mpr rfl).1)
    have hb := (nonunit_eval P _).mp (hP.symm ▸ ((hab p).mpr rfl).2)
    rw [ha,hb]
    simp
  have hqc' : q ∈ m.carrier := by
    apply (hm q).mp
    change ¬ IsUnit (linearSection c q)
    rw [← hQ, nonunit_eval]
    change Q.eval (linearSection (B • a + (-A) • b)) = 0
    rw [section_add_eval Q hQo]
    change B*A + -A*B = 0
    ring
  have he := Line.pair_unique m l hp hqp.symm hpc hqc' hl hql
  exact ⟨B,-A,hn,fun z => (hm z).trans (Set.ext_iff.mp he z)⟩

end DML.ProjectivePlane
