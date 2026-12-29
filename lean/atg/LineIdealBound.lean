import LineKernelPower
import TransversalLine
import LineJets
import FibreLength
import LocalColength

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Extension

set_option backward.isDefEq.respectTransparency false in
theorem line_ker_le {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) (z : source K)
    (hpcl : IsClosed {l.incl z}) :
    RingHom.ker (l.incl.mapOs z) ≤ Ideal.span {s (l.incl z)} := by
  classical
  have := integral K
  have := Line.integral_source K
  have := l.closed_immersion
  have hker : RingHom.ker (l.incl.mapOs z) ≤ Ideal.span {s (l.incl z)} := by
    obtain ⟨a,ha,_⟩ := line_kernel_power hf hp l hl z
    rw [ha]
    have hsm : s (l.incl z) ∈ Ideal.span {a} := by
      rw [← ha]
      change l.incl.mapOs z (s (l.incl z)) = 0
      have ht : (l.incl.lineMap (hyperplane K)).Reg (l.incl.rawMap s) := hs.pull l.incl
      have htgen : (source K).atGen (l.incl.rawMap s) = 0 := by
        let _ := (source K).fieldGeneric
        have hn : ¬ IsUnit (l.incl.rawMap s (genericPoint (source K))) :=
          fun h => (he _).mpr (mem_range_self _) ((l.incl.isUnit_rawMap _ _).mp h)
        have hz0 : l.incl.rawMap s (genericPoint (source K)) = 0 :=
          not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hn)
        have hh := (ht (genericPoint (source K))).toFn
        rw [hz0, map_zero] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left
          ((l.incl.lineMap (hyperplane K)).coeff_ne_zero _)
      have hz0 : l.incl.rawMap s = 0 := by
        apply ht.eq_of_atGen_eq (LineBundle.reg_zero _)
        simpa using htgen
      exact congrFun hz0 z
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hsm
    have han : a ∈ maximalIdeal ((space K).Os (l.incl z)) := by
      rw [← Ideal.span_singleton_le_iff_mem]
      rw [← ha]
      exact le_maximalIdeal (RingHom.ker_ne_top _)
    have hs2 : s (l.incl z) ∉ maximalIdeal ((space K).Os (l.incl z))^2 := by
      have := LocallyOfFiniteType.jacobsonSpace (base K)
      obtain ⟨q,hq,hqc⟩ := nonempty_inter_closedPoints
        (show (l.carrierᶜ : Set (space K)).Nonempty from Set.nonempty_compl.mpr l.proper)
        l.closed.isOpen_compl.isLocallyClosed
      have hne : l.incl z ≠ q := fun e => hq (e ▸ mem_range_self z)
      obtain ⟨m,hm,hqm⟩ := Line.through hpcl hqc hne
      have hml : m.carrier ≠ l.carrier := fun e => hq (e ▸ hqm)
      exact section_not_square m l hml hpcl hm (mem_range_self _) hs he
    have hbunit : IsUnit b := by
      by_contra hn
      have hb' : b ∈ maximalIdeal ((space K).Os (l.incl z)) := mem_nonunits_iff.mpr hn
      apply hs2
      rw [hb, pow_two]
      exact Ideal.mul_mem_mul han hb'
    rw [hb, Ideal.span_singleton_mul_right_unit hbunit]
  exact hker


theorem line_ideal_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (p : space K) (hpcl : IsClosed {p}) (hpL : p ∈ l.carrier) :
    maximalIdeal ((space K).Os p)^d ≤ DML.Extension.fibreIdeal f p ⊔ Ideal.span {s p} := by
  classical
  obtain ⟨z,hz⟩ := hpL
  subst p
  have := l.closed_immersion
  have := Line.integral_source K
  have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z hpcl
  have hr : range (l.incl ≫ f) ⊆ range l.incl := by
    rintro _ ⟨w,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hl.ge (mem_range_self _)
  obtain ⟨u,hfin,hdom,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl l.incl
    l.over l.over l.pull l.pull hr
  have := hfin
  have := hdom
  have : Smooth (lineBase K) := inferInstance
  have : Flat u := u.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (u x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have : IsProjective (lineBase K) := inferInstance
  have huc : IsClosed {u z} := image_closed u hzc
  have hlen := (length_degree (lineBase K) u z huc).1
  rw [hdeg] at hlen
  have hno := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have hpow : maximalIdeal ((source K).Os z)^d ≤ fibreIdeal u z :=
    power_of_length _ _ hlen
  have hsur : Function.Surjective (l.incl.mapOs z) := l.incl.stalkMap_surjective z
  have hinc (w : source K) : fibreIdeal l.incl w = maximalIdeal ((source K).Os w) :=
    map_maximalIdeal_of_surjective _ (l.incl.stalkMap_surjective w)
  have heq : (fibreIdeal f (l.incl z)).map (l.incl.mapOs z) = fibreIdeal u z := by
    rw [← fibre_comp, ← hu, fibre_comp, hinc]
    rfl
  have hm : (maximalIdeal ((space K).Os (l.incl z))^d).map (l.incl.mapOs z) ≤
      (fibreIdeal f (l.incl z)).map (l.incl.mapOs z) := by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ hsur, heq]
    exact hpow
  have hle := Ideal.map_le_iff_le_comap.mp hm
  rw [Ideal.comap_map_of_surjective' _ hsur] at hle
  have hker := line_ker_le hf hp l hl hs he z hpcl
  exact hle.trans (sup_le_sup_left hker _)

end DML.ProjectivePlane
