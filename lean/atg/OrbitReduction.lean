module

public import ArithmeticOpen

/-! The collision is on the reduction of the actual self-map. First choose
the model. Every later restriction to a nonempty open of its base is allowed. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry

structure OrbitModel (t : ArithmeticCandidate) where
  A : Type
  [ring : CommRing A]
  [ft : Algebra.FiniteType ℤ A]
  [alg : Algebra A t.K]
  [frac : IsFractionRing A t.K]
  V : (Sp A).Opens
  e : Sp t.K ⟶ V.toScheme
  W : Scheme.{0}
  w : W ⟶ V.toScheme
  [sft : IsSFT w]
  r : t.r.c.X ⟶ W
  F : W ⟶ W
  s : V.toScheme ⟶ W
  generic : e ≫ V.ι = Sp.map (algebraMap A t.K)
  square : IsPullback r t.r.c.π w e
  over : F ≫ w = w
  section_eq : s ≫ w = 𝟙 _
  compatible : r ≫ F = t.r.c.f ≫ r
  orbit : ∀ n : ℕ, (s ≫ morphismIterate F n) ≫ w = 𝟙 _ ∧
    e ≫ s ≫ morphismIterate F n = t.r.u.val ≫ morphismIterate t.r.c.f n ≫ r

attribute [instance] OrbitModel.ring OrbitModel.ft OrbitModel.alg OrbitModel.frac OrbitModel.sft

theorem ArithmeticCandidate.has_model (t : ArithmeticCandidate) : Nonempty (OrbitModel t) := by
  obtain ⟨A,_,_,_,_,V,_,e,W,w,_,r,F,s,he,pb,hF,hs,hr,h⟩ :=
    t.r.c.orbit_model t.fg t.r.u
  exact ⟨A,V,e,W,w,r,F,s,he,pb,hF,hs,hr,h⟩

namespace OrbitModel
variable {t : ArithmeticCandidate} (M : OrbitModel t)

noncomputable def point (n : ℕ) := M.s ≫ morphismIterate M.F n

theorem point_apply (n : ℕ) (y : M.V.toScheme) : M.point n y = (⇑M.F)^[n] (M.s y) := by
  rw [point,Scheme.Hom.comp_apply,iterate_apply]

theorem point_generic (n : ℕ) :
    M.point n (M.e t.r.z) = M.r ((⇑t.r.c.f)^[n] t.r.c.x) := by
  rw [point,← Scheme.Hom.comp_apply M.e, (M.orbit n).2,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, iterate_apply,t.r.point]

theorem generic_mem (B : M.V.toScheme.Opens) (hB : (B : Set M.V.toScheme).Nonempty) :
    M.e t.r.z ∈ B := by
  have := Function.Injective.isDomain _ (IsFractionRing.injective M.A t.K)
  have : IsDominant (M.e ≫ M.V.ι) := by
    rw [M.generic]
    exact dominant_Sp _ (IsFractionRing.injective M.A t.K)
  have := IsDominant.of_comp_of_isOpenImmersion M.e M.V.ι
  obtain ⟨z,hz⟩ := M.e.denseRange.exists_mem_open B.isOpen hB
  rwa [Subsingleton.elim t.r.z z]

/-- The generic surface remains the generic fibre after shrinking the
arithmetic base. Each actual orbit section comes along by base change. -/
theorem restrict {R : Type} [CommRing R] [Algebra R t.K]
    (b : Sp R ⟶ M.V.toScheme) (hb : Sp.map (algebraMap R t.K) ≫ b = M.e) :
    ∃ (j : t.r.c.X ⟶ pullback M.w b) (a : ℕ → sectionsOf (pullback.snd M.w b)),
      IsPullback j t.r.c.π (pullback.snd M.w b) (Sp.map (algebraMap R t.K)) ∧
      (∀ n, Sp.map (algebraMap R t.K) ≫ (a n).val =
        t.r.u.val ≫ morphismIterate t.r.c.f n ≫ j) ∧
      ∀ n, (a n).val ≫ pullback.fst M.w b = b ≫ M.point n := by
  let η := Sp.map (algebraMap R t.K)
  let pb := IsPullback.of_hasPullback M.w b
  have e : M.r ≫ M.w = (t.r.c.π ≫ η) ≫ b := by rw [Category.assoc,hb,M.square.w]
  let j := pullback.lift M.r (t.r.c.π ≫ η) e
  have hj : j ≫ pullback.fst M.w b = M.r := pullback.lift_fst ..
  have hj' : j ≫ pullback.snd M.w b = t.r.c.π ≫ η := pullback.lift_snd ..
  let a (n : ℕ) : sectionsOf (pullback.snd M.w b) :=
    ⟨sectionBC ⟨M.point n,(M.orbit n).1⟩ b,pullback.lift_snd ..⟩
  have ha (n) : (a n).val ≫ pullback.fst M.w b = b ≫ M.point n := pullback.lift_fst ..
  refine ⟨j,a,IsPullback.of_right (by rw [hj,hb]; exact M.square) hj' pb,?_,ha⟩
  intro n
  apply pullback.hom_ext
  · rw [Category.assoc,ha,← Category.assoc,hb,Category.assoc,Category.assoc,hj]
    exact (M.orbit n).2
  · rw [Category.assoc,(a n).property,Category.comp_id,Category.assoc,Category.assoc,
      hj',← Category.assoc (morphismIterate _ _),iterate_over _ _ t.r.c.over,
      ← Category.assoc,t.r.u.property,Category.id_comp]

/-- Uniform in the base open. In particular, the early indices are
independent of any finite list of bad places that one wants to avoid. -/
theorem collisions (l : ℕ) (P : ℕ → Prop)
    (hP : ∃ᶠ n in atTop, P n ∧ (⇑t.r.c.f)^[n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) :
    ∃ (τ : ℕ → ℕ) (N : ℕ), StrictMono τ ∧
      (∀ n, P (τ n) ∧ (⇑t.r.c.f)^[τ n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) ∧
      ∀ B : M.V.toScheme.Opens, (B : Set M.V.toScheme).Nonempty →
      ∀ᶠ n in atTop, ∃ y ∈ closedPoints M.V.toScheme, y ∈ B ∧
        ∃ j < N, τ j < τ n ∧ M.point (τ j) y = M.point (τ n) y := by
  obtain ⟨τ,N,ht,hit,hcol⟩ := t.surface_collisions l P hP
  refine ⟨τ,N,ht,hit,fun B hB => ?_⟩
  obtain ⟨R,_,_,_,_,b,_,hb,sub,closed⟩ :=
    shrink_arithmetic_open M.e M.generic t.r.z B (M.generic_mem B hB)
  obtain ⟨j,a,sq,ha,hproj⟩ := M.restrict b hb
  have h := hcol _ j sq a ha
  filter_upwards [h] with n hn
  obtain ⟨y,hy,i,hi,hlt,he⟩ := hn
  refine ⟨b y,closed y hy,sub (mem_range_self y),i,hi,hlt,?_⟩
  have hpoint (k : ℕ) :
      M.point k (b y) = pullback.fst M.w b ((a k).val y) := by
    rw [← Scheme.Hom.comp_apply,← hproj,Scheme.Hom.comp_apply]
  rw [hpoint,hpoint,he]

end OrbitModel
end DML
