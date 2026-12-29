module

public import SmoothCycle

/-! A critical point on every lifted cycle. All quantifiers refer to the
same integral orbit on the model, with no local-coordinate assumptions. -/
@[expose] public noncomputable section
namespace DML.OrbitModel
open AlgebraicGeometry CategoryTheory IsLocalRing Set Function

variable {t : ArithmeticCandidate} (M : OrbitModel t)

theorem non_smooth_on_cycle {A k : Type} [CommRing A] [HenselianLocalRing A] [Field k]
    (π : A →+* k) [IsLocalHom π] (hπ : Surjective π)
    (b : Sp A ⟶ M.V.toScheme) {y : M.V.toScheme} (hy : b (closedPoint A) = y)
    {m a : ℕ} (he : M.point (m+a) y = M.point m y)
    (miss : ¬ Stalk.HasPredecessors (morphismIterate M.F a) (b ≫ M.point m)) :
    ∃ i < a, ¬ M.F.SmoothAt (M.point (m+i) y) := by
  by_contra! h
  apply miss
  let u := b ≫ M.point m
  have hβ (z : Sp k) : (Sp.map π ≫ b) z = y := by
    let w : M.V.toScheme.pt A := ⟨b⟩
    rw [Subsingleton.elim z (show Sp k from closedPoint k)]
    exact (w.support_map π).trans hy
  have hm : M.point m ≫ morphismIterate M.F a = M.point (m+a) := by
    clear h he miss
    induction a with
    | zero => simp [morphismIterate]
    | succ a ih => rw [morphismIterate,← Category.assoc,ih]; rfl
  apply Stalk.smooth_predecessors π hπ
  · apply Stalk.smooth_iterate
    intro i hi
    change M.F.SmoothAt ((⇑M.F)^[i] (M.point m (b (closedPoint A))))
    have hi' := h i hi
    rw [hy,point_apply,← iterate_add_apply,Nat.add_comm]
    rwa [point_apply] at hi'
  · rw [Category.assoc,Category.assoc,hm,← Category.assoc,← Category.assoc]
    exact M.point_eq_on_fiber _ hβ he

theorem closed_support {A k : Type} [CommRing A] [IsLocalRing A] [Field k]
    (π : A →+* k) [IsLocalHom π] (b : Sp A ⟶ M.V.toScheme) {y : M.V.toScheme}
    (hy : ∀ z, (Sp.map π ≫ b) z = y) : b (closedPoint A) = y := by
  let w : M.V.toScheme.pt A := ⟨b⟩
  exact (w.support_map π).symm.trans (hy (closedPoint k))

theorem generic_support {A L : Type} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L]
    (j : t.K →+* L) (b : Sp A ⟶ M.V.toScheme) (n : ℕ)
    (hg : Sp.map (algebraMap A L) ≫ b ≫ M.point n =
      Sp.map j ≫ t.r.u.val ≫ morphismIterate t.r.c.f n ≫ M.r) :
    ∃ η : PrimeSpectrum A, η.asIdeal = ⊥ ∧
      (b ≫ M.point n) η = M.r ((⇑t.r.c.f)^[n] t.r.c.x) := by
  let z : Sp L := closedPoint L
  refine ⟨Sp.map (algebraMap A L) z,?_,?_⟩
  · change Ideal.comap _ (maximalIdeal L) = ⊥
    rw [(maximalIdeal L).eq_bot_of_prime]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective A L)
  · rw [← Scheme.Hom.comp_apply,hg,Scheme.Hom.comp_apply,Subsingleton.elim (Sp.map j z) t.r.z,
      Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,iterate_apply,t.r.point]

theorem periodic_support {A : Type} [CommRing A] [IsLocalRing A]
    (b : Sp A ⟶ M.V.toScheme) {y : M.V.toScheme} (hy : b (closedPoint A) = y)
    {n a : ℕ} (cy : M.point (n+a) y = M.point n y) :
    morphismIterate M.F a ((b ≫ M.point n) (closedPoint A)) =
      (b ≫ M.point n) (closedPoint A) := by
  change morphismIterate M.F a (M.point n (b (closedPoint A))) = M.point n (b (closedPoint A))
  rw [hy,iterate_apply,point_apply,← iterate_add_apply,Nat.add_comm]
  rwa [point_apply,point_apply] at cy

end DML.OrbitModel
