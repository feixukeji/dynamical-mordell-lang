import TwoBoundaries

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Extension

set_option backward.isDefEq.respectTransparency false in
theorem two_multiplicity {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {x : space K} (hx : Order.height x = 1) (c : CurveModel (base K) x)
    (hd : 1 < degree (c.map.lineMap (hyperplane K)))
    (z w : c.C) (hz : IsClosed {c.map z}) (hw : IsClosed {c.map w})
    (hne : c.map z ≠ c.map w) :
    (localLength c.map z).toNat + (localLength c.map w).toNat ≤
      (degree (c.map.lineMap (hyperplane K))).toNat := by
  classical
  obtain ⟨l,hl,hl'⟩ := Line.through hz hw hne
  obtain ⟨s,hs,he⟩ := l.equation
  have hunit : IsUnit (c.map.rawMap s (genericPoint c.C)) := by
    apply (c.map.isUnit_rawMap _ _).mpr
    rw [c.generic]
    exact of_not_not (mt (he _).mp (not_ray_of_degree hx c hd l))
  have hn : c.map.rawMap s ≠ 0 := fun h => hunit.ne_zero (congrFun h _)
  have hr := hs.pull c.map
  have := IsProjective.isProper (c.map ≫ base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.map ≫ base K)
  have hf := finiteZeros (c.map ≫ base K) (dim_curve c.smooth).le hr hn
  have hlp (v : c.C) (hv : c.map v ∈ l.carrier) :
      localLength c.map v ≤ vanishing (c.map.rawMap s) v := by
    have hle : Ideal.span {c.map.rawMap s v} ≤ fibreIdeal c.map v := by
      apply Ideal.span_le.mpr
      rintro _ rfl
      rw [Scheme.Hom.rawMap_apply]
      exact Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr ((he _).mpr hv))
    change Module.length _ (_ ⧸ fibreIdeal c.map v) ≤ Module.length _ (_ ⧸ Ideal.span {_})
    rw [Module.length_quotient, Module.length_quotient]
    exact Order.coheight_anti hle
  have h₁ := ENat.toNat_le_toNat (hlp z hl) (hf.length z).ne
  have h₂ := ENat.toNat_le_toNat (hlp w hl') (hf.length w).ne
  have hzw : z ≠ w := fun h => hne (congrArg c.map h)
  have hsum : (vanishing (c.map.rawMap s) z).toNat + (vanishing (c.map.rawMap s) w).toNat ≤
      zeros (c.map.rawMap s) := by
    let A := insert z (insert w hf.finite.toFinset)
    have hsub : Function.support (fun v => (vanishing (c.map.rawMap s) v).toNat) ⊆
        (A : Set c.C) := fun _ hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hf.finite.mem_toFinset.mpr (fun e => hv (congrArg ENat.toNat e))))
    change _ ≤ ∑ᶠ v : c.C, (vanishing (c.map.rawMap s) v).toNat
    rw [finsum_eq_sum_of_support_subset _ hsub,
      ← Finset.sum_pair (f := fun v => (vanishing (c.map.rawMap s) v).toNat) hzw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp [A]) (fun _ _ _ => Nat.zero_le _)
  have hdeg := degree_eq_zeros (c.map ≫ base K) (dim_curve c.smooth) hr hn
  have hdeg' : degree (c.map.lineMap (hyperplane K)) = (zeros (c.map.rawMap s) : ℤ) := hdeg
  rw [hdeg', Int.toNat_natCast]
  omega

theorem exists_two_multiplicity {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {x : space K} (hx : Order.height x = 1) (c : CurveModel (base K) x)
    (hd : 1 < degree (c.map.lineMap (hyperplane K))) :
    ∃ z w : c.C, IsClosed {z} ∧ IsClosed {w} ∧ z ≠ w ∧
      IsClosed {c.map z} ∧ IsClosed {c.map w} ∧ c.map z ≠ c.map w ∧
      (localLength c.map z).toNat + (localLength c.map w).toNat ≤
        (degree (c.map.lineMap (hyperplane K))).toNat := by
  classical
  have : IsFinite c.map := by unfold CurveModel.map; infer_instance
  have := LocallyOfFiniteType.jacobsonSpace (c.map ≫ base K)
  obtain ⟨z,_,hzc⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set c.C).Nonempty from ⟨genericPoint c.C,mem_univ _⟩)
    isOpen_univ.isLocallyClosed
  have hzi : IsClosed {c.map z} := by simpa using c.map.isClosedMap _ hzc
  have hne : x ≠ c.map z := by
    intro he
    have := height_zero_of_closed hzi
    rw [← he, hx] at this
    exact one_ne_zero this
  have hnon : ((⇑c.map) ⁻¹' ({c.map z}ᶜ : Set (space K))).Nonempty := by
    refine ⟨genericPoint c.C,?_⟩
    change c.map (genericPoint c.C) ≠ c.map z
    rwa [c.generic]
  obtain ⟨w,hw,hcw⟩ := nonempty_inter_closedPoints hnon
    (hzi.isOpen_compl.preimage c.map.continuous).isLocallyClosed
  have hwi : IsClosed {c.map w} := by simpa using c.map.isClosedMap _ hcw
  have hzw : c.map z ≠ c.map w := fun e => hw (by rw [← e]; rfl)
  exact ⟨z,w,hzc,hcw,fun e => hzw (congrArg c.map e),hzi,hwi,hzw,
    two_multiplicity hx c hd z w hzi hwi hzw⟩

end DML.ProjectivePlane
