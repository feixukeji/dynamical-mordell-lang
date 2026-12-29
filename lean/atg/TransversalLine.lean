module

public import LineIncidence

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem exists_line_avoiding (p : space K) :
    ∃ l : Line K, p ∉ l.carrier := by
  classical
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp K) p
  let c : Fin 3 → K := Pi.single i 1
  have hc : c ≠ 0 := by
    intro h
    have := congrFun h i
    simp [c] at this
  obtain ⟨l,hl⟩ := Line.of_combination c hc
  refine ⟨l, fun h => ?_⟩
  have hn := (hl p).mpr h
  have he : DML.Equations.combination (base K) (PSpace.relX (Sp K)) c =
      PSpace.relX (Sp K) i := by
    simp [DML.Equations.combination, c, Pi.single_apply, apply_ite]
  rw [he] at hn
  exact hn ((PSpace.isUnit_relX (Sp K) i p).mpr hi)

omit [IsAlgClosed K] [CharZero K] in
private theorem line_has_closed (l : Line K) :
    ∃ p : space K, IsClosed {p} ∧ p ∈ l.carrier := by
  have := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set (source K)).Nonempty) isOpen_univ.isLocallyClosed
  have := l.closed_immersion
  exact ⟨l.incl z, by simpa using l.incl.isClosedMap _ hz, ⟨z,rfl⟩⟩

theorem lines_intersect (l m : Line K) (hne : l.carrier ≠ m.carrier) :
    ∃! q : space K, IsClosed {q} ∧ q ∈ l.carrier ∧ q ∈ m.carrier := by
  classical
  have := l.closed_immersion
  have := Line.integral_source K
  have := IsProjective.of_isClosedImmersion l.incl
  have := IsProjective.comp l.incl (base K)
  obtain ⟨s,hs,he⟩ := m.equation
  let t := l.incl.rawMap s
  have ht : (l.incl.lineMap (hyperplane K)).Reg t := hs.pull l.incl
  have hn : t ≠ 0 := by
    intro ht0
    have hsub : l.carrier ⊆ m.carrier := by
      rintro w ⟨v,rfl⟩
      exact (he _).mp (fun hu => ((l.incl.isUnit_rawMap s v).mpr hu).ne_zero
        (congrFun ht0 v))
    obtain ⟨p,hp,hl⟩ := line_has_closed l
    obtain ⟨q,hq,hqp,_⟩ := l.second_image hp hl
    exact hne (Line.pair_unique l m hp hqp.symm hl hq (hsub hl) (hsub hq))
  have hd := degree_eq_zeros (lineBase K) (Line.source_dim K) ht hn
  rw [l.degree_one] at hd
  have hzero : zeros t ≠ 0 := by omega
  have hex : ∃ z : source K, (vanishing t z).toNat ≠ 0 := by
    by_contra! hh
    apply hzero
    exact (finsum_congr hh).trans (by simp)
  obtain ⟨z,hz⟩ := hex
  have hf := finiteZeros (lineBase K) (Line.source_dim K).le ht hn
  have hv : vanishing t z ≠ 0 := fun h => hz (by rw [h]; rfl)
  have hc : IsClosed {z} := hf.closed z hv
  have hzm : l.incl z ∈ m.carrier := (he _).mp (fun hu =>
    (mt (vanishing_eq_zero z).mpr hv) ((l.incl.isUnit_rawMap s z).mpr hu))
  have hcl : IsClosed {l.incl z} := by simpa using l.incl.isClosedMap _ hc
  refine ⟨l.incl z, ⟨hcl, ⟨z,rfl⟩, hzm⟩, ?_⟩
  rintro q ⟨hq,hql,hqm⟩
  by_contra hqz
  exact hne (Line.pair_unique l m hq hqz hql ⟨z,rfl⟩ hqm hzm)

omit [IsAlgClosed K] [CharZero K] in
theorem exists_other_closed (l : Line K) {p : space K}
    (hp : IsClosed {p}) (hl : p ∈ l.carrier) :
    ∃ q ∈ l.carrier, IsClosed {q} ∧ q ≠ p := by
  obtain ⟨q,hq,hqp,hc⟩ := l.second_image hp hl
  exact ⟨q,hq,hc,hqp⟩

end DML.ProjectivePlane
