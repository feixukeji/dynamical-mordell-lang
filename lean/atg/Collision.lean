module

public import IntegralCurve

/-! The collision argument once the marked sections have been spread out.
The lift is constructed from disjointness at closed fibers. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry

variable {K L A : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A L] [IsFractionRing A L]
    {C M V : Scheme.{0}} (π : C ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]
    {D : Set C} (hD : IsClosed D)
    (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]

/-- All but finitely many members of the given family must meet a marked
section at a closed point of the base. The starting family can be sparse. -/
theorem Candidate.collisions (c : Candidate K)
    (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    (hc : topologicalKrullDim C = 1) (hne : D ≠ univ) (hg : GeomLogGeneral π D)
    (e : pullback m (Sp.map (algebraMap A L)) ≅
      pullback ((complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (z : Sp L)
    (down : C → c.X)
    (q : V ⟶ Sp A) (j : M ⟶ V) [IsOpenImmersion j] (hj : j ≫ q = m)
    {I : Type*} (early : I → sectionsOf q)
    (cover : ∀ w : V, w ∉ range j → ∃ i, (early i).val (q w) = w)
    (F : V → c.X)
    (compat : ∀ s : sectionsOf m,
      F (j (s.val (Sp.map (algebraMap A L) z))) = down (sectionValue π hD m e z s)) :
    ∀ᶠ n in Filter.atTop, ∀ s : sectionsOf q,
      F (s.val (Sp.map (algebraMap A L) z)) = (⇑c.f)^[n] c.x →
      ∃ y ∈ closedPoints (Sp A), ∃ i, (early i).val y = s.val y := by
  have h := (c.finite_integral_times π hD m hK hL hc hne hg e he z down).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at h
  filter_upwards [h] with n hn
  intro s hs
  by_contra hnone
  have hsub : range s.val ⊆ range j := by
    rintro _ ⟨w,rfl⟩
    by_contra hw
    have hclosed := (j.isOpenEmbedding.isOpen_range.isClosed_compl).preimage s.val.continuous
    obtain ⟨y,hy,hcy⟩ := hclosed.exists_closed_singleton ⟨w,hw⟩
    obtain ⟨i,hi⟩ := cover (s.val y) hy
    have hqy : q (s.val y) = y := by rw [← Scheme.Hom.comp_apply,s.property]; rfl
    rw [hqy] at hi
    exact hnone ⟨y,hcy,i,hi⟩
  let t : sectionsOf m := ⟨IsOpenImmersion.lift j s.val hsub,by
    rw [← hj,IsOpenImmersion.lift_fac_assoc,s.property]⟩
  have heq : t.val ≫ j = s.val := IsOpenImmersion.lift_fac j s.val hsub
  apply hn
  refine ⟨t,?_⟩
  rw [← compat,← Scheme.Hom.comp_apply,heq,hs]


theorem periodic_avoidance {B : Type*} (g : B → B) (r : ℕ → B)
    (hstep : ∀ i, r (i+1) = g (r i)) {k n : ℕ} (hk : k < n) (he : r k = r n)
    {T : Set B} (ht : MapsTo g T T) (hout : r k ∉ T) :
    ∀ t ≥ k, r (t+(n-k)) = r t ∧ r t ∉ T := by
  have periodic (t) (h : k ≤ t) : r (t+(n-k)) = r t := by
    induction t,h using Nat.le_induction with
    | base => rwa [Nat.add_sub_of_le hk.le,eq_comm]
    | succ t _ ih => rw [Nat.succ_add,hstep,hstep t,ih]
  intro t h
  refine ⟨periodic t h,fun hin => hout ?_⟩
  have all (l) (hl : t ≤ l) : r l ∈ T := by
    induction l,hl using Nat.le_induction with
    | base => exact hin
    | succ l _ ih => rw [hstep]; exact ht ih
  have rep (i : ℕ) : r (k+i*(n-k)) = r k := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul,← Nat.add_assoc,periodic _ (by omega),ih]
  rw [← rep t]
  exact all _ (by have hle := Nat.le_mul_of_pos_right t (show 0 < n-k by omega); omega)

/-- Combine the closed-fiber collision with forward invariance of the
avoidance set. The comparison with section values need only hold at
the prescribed early visits and an infinite set of late visits. -/
theorem Candidate.avoiding_cycle (c : Candidate K)
    (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    (hc : topologicalKrullDim C = 1) (hne : D ≠ univ) (hg : GeomLogGeneral π D)
    (e : pullback m (Sp.map (algebraMap A L)) ≅
      pullback ((complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (z : Sp L)
    (down : C → c.X)
    (q : V ⟶ Sp A) (j : M ⟶ V) [IsOpenImmersion j] (hj : j ≫ q = m)
    {I : Type*} [Finite I] (early : I → sectionsOf q)
    (cover : ∀ w : V, w ∉ range j → ∃ i, (early i).val (q w) = w)
    (F : V → c.X)
    (compat : ∀ s : sectionsOf m,
      F (j (s.val (Sp.map (algebraMap A L) z))) = down (sectionValue π hD m e z s))
    (times : I → ℕ) {B : Type*} (proj : Sp A → V → B)
    (r : Sp A → ℕ → B) (g : Sp A → B → B) (T : Sp A → Set B)
    (step : ∀ y ∈ closedPoints (Sp A), ∀ i, r y (i+1) = g y (r y i))
    (inv : ∀ y ∈ closedPoints (Sp A), MapsTo (g y) (T y) (T y))
    (init : ∀ y ∈ closedPoints (Sp A), ∀ i,
      proj y ((early i).val y) = r y (times i) ∧ r y (times i) ∉ T y)
    (later : ∃ᶠ n in atTop, ∃ s : sectionsOf q,
      F (s.val (Sp.map (algebraMap A L) z)) = (⇑c.f)^[n] c.x ∧
      ∀ y ∈ closedPoints (Sp A), proj y (s.val y) = r y n) :
    ∃ y ∈ closedPoints (Sp A), ∃ i, ∃ a : ℕ, 0 < a ∧
      ∀ t ≥ times i, r y (t+a) = r y t ∧ r y t ∉ T y := by
  have hevent := c.collisions π hD m hK hL hc hne hg e he z down q j hj early cover F compat
  have hall : ∀ᶠ n in atTop, ∀ i, times i < n :=
    eventually_all.mpr fun i => eventually_gt_atTop (times i)
  obtain ⟨n,⟨s,hs,hval⟩,hc',hn⟩ := (later.and_eventually (hevent.and hall)).exists
  obtain ⟨y,hy,i,hi⟩ := hc' s hs
  have hstart := init y hy i
  have hr : r y (times i) = r y n := by rw [← hstart.1,hi,hval y hy]
  exact ⟨y,hy,i,n-times i,Nat.sub_pos_of_lt (hn i),
    periodic_avoidance (g y) (r y) (step y hy) (hn i) hr (inv y hy) hstart.2⟩

end DML
