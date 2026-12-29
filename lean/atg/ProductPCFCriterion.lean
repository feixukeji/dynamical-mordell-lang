import ProductPCF

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.ProjectivePlane

theorem line_pcf_repeats {X : Scheme.{0}} (f : X ⟶ X) (hf : LinePCF f)
    (x : X) (hx : ¬ f.EtaleAt x) :
    ∃ m n : ℕ, m < n ∧ (⇑f)^[m] x = (⇑f)^[n] x := by
  have hr : (range (fun n : ℕ => (⇑f)^[n] x)).Finite := by
    apply (hf.insert x).subset
    rintro y ⟨n,rfl⟩
    cases n with
    | zero => exact mem_insert _ _
    | succ n =>
      apply mem_insert_of_mem
      exact mem_iUnion.mpr ⟨n,⟨x,hx,rfl⟩⟩
  by_contra! hn
  have hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x) := by
    intro m n he
    rcases lt_trichotomy m n with h | h | h
    · exact (hn m n h he).elim
    · exact h
    · exact (hn n m h he.symm).elim
  exact (Set.infinite_range_of_injective hi) hr

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem product_pcf_critical_repeats {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {B C : Scheme.{0}} [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C]
    (ρ : B ⟶ Sp K) (σ : C ⟶ Sp K) [IsProjective ρ] [IsProjective σ]
    [GeometricallyIntegral ρ] [GeometricallyIntegral σ]
    (w : SmoothN ρ 1) (w' : SmoothN σ 1)
    (u : B ⟶ B) (v : C ⟶ C) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ ρ = ρ) (hv : v ≫ σ = σ) (h₁ : LinePCF u) (h₂ : LinePCF v) :
    ∀ x ∈ DML.Ramification.primes (productMap ρ σ u v hu hv),
      ∃ m n : ℕ, m < n ∧ (⇑(productMap ρ σ u v hu hv))^[m] x =
        (⇑(productMap ρ σ u v hu hv))^[n] x :=
  product_critical_repeats ρ σ w w' u v hu hv
    (line_pcf_repeats u h₁) (line_pcf_repeats v h₂)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem product_pcf_field_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {B C : Scheme.{0}} [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C]
    (ρ : B ⟶ Sp K) (σ : C ⟶ Sp K) [IsProjective ρ] [IsProjective σ]
    [GeometricallyIntegral ρ] [GeometricallyIntegral σ]
    (w : SmoothN ρ 1) (w' : SmoothN σ 1)
    (u : B ⟶ B) (v : C ⟶ C) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ ρ = ρ) (hv : v ≫ σ = σ) (h₁ : LinePCF u) (h₂ : LinePCF v) :
    ∃ hf : productMap ρ σ u v hu hv ≫ (pullback.fst ρ σ ≫ ρ) = pullback.fst ρ σ ≫ ρ,
      DML.FieldDML (pullback.fst ρ σ ≫ ρ) (productMap ρ σ u v hu hv) hf := by
  have hf : productMap ρ σ u v hu hv ≫ (pullback.fst ρ σ ≫ ρ) = pullback.fst ρ σ ≫ ρ := by
    dsimp [productMap]
    rw [Category.assoc, ← Category.assoc (rightMap ρ σ v hv), right_fst,
      ← Category.assoc, left_fst, Category.assoc, hu]
  exact ⟨hf, product_field_dml ρ σ w w' u v hu hv (line_pcf_repeats u h₁)
    (line_pcf_repeats v h₂)⟩

end DML.Product
