module

public import PrimeProducts

/-! An arithmetic candidate cannot have three independent prime
functions vanishing only along a thin boundary. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

variable {A : Type} [CommRing A] [IsDomain A]

theorem spFn_injective {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (g : X ⟶ Sp A) [IsDominant g] : Function.Injective g.spFn := by
  have : IsDominant (Sp.map g.spFn) := by rw [← g.ptFn_comp_sp]; infer_instance
  have he := (Sp.map g.spFn).genericPoint_map
  rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine] at he
  exact (RingHom.injective_iff_ker_eq_bot g.spFn).mpr (congrArg PrimeSpectrum.asIdeal he)

theorem ArithmeticCandidate.no_prime_boundary (t : ArithmeticCandidate)
    (g : t.r.c.X ⟶ Sp A) [IsDominant g] (ρ : t.K →+* A)
    (hover : g ≫ Sp.map ρ = t.r.c.π)
    (b : Fin 3 → A) (hp : ∀ i, Prime (b i))
    (hd : ∀ i j, i ≠ j → ¬ b i ∣ b j)
    (thin : ThinBoundary t.r.c.f
      (g ⁻¹' PrimeSpectrum.zeroLocus {∏ i, b i})) : False := by
  let a := ∏ i, b i
  let B := Localization.Away a
  let β := algebraMap A B
  let j := Sp.map β
  have : IsOpenImmersion j := by
    change IsOpenImmersion (Sp.map (algebraMap A (Localization.Away a)))
    exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A) a
  let U := g ⁻¹ᵁ (PrimeSpectrum.basicOpen a : (Sp A).Opens)
  have he : range j = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range B a
  have hu : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ := by
    have heq : (U : Set t.r.c.X)ᶜ = g ⁻¹' PrimeSpectrum.zeroLocus {a} := by
      ext x
      change ¬ a ∉ (show PrimeSpectrum A from g x).asIdeal ↔
        (show PrimeSpectrum A from g x) ∈ PrimeSpectrum.zeroLocus {a}
      rw [not_not,PrimeSpectrum.mem_zeroLocus,singleton_subset_iff]
      rfl
    rw [heq]
    exact thin
  have hne : (U : Set t.r.c.X).Nonempty := by
    by_contra h
    apply Sparse.not_all
    exact (t.r.c.sparse_boundary hu).mono fun i _ hsub =>
      h ((t.r.c.chain.layer i).minimal.irreducible.nonempty.mono hsub)
  have : Nonempty U.toScheme := Set.nonempty_coe_sort.mpr hne
  have := isIntegral_of_isOpenImmersion U.ι
  have := Opens.isDominant_ι (U.isOpen.dense hne)
  let p := U.ι ≫ g
  have hsub : range p ⊆ range j := by
    rw [he]
    rintro _ ⟨x,rfl⟩
    exact x.property
  let v := IsOpenImmersion.lift j p hsub
  have hv : v ≫ Sp.map β = p := IsOpenImmersion.lift_fac ..
  have hf (a : A) : v.spFn (β a) = p.spFn a := by rw [← v.spFn_comp_map,hv]
  have hx (i) : IsUnit (β (b i)) :=
    isUnit_of_dvd_unit (map_dvd β (Finset.dvd_prod_of_mem b (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit a)
  let w (i) := (hx i).unit
  obtain ⟨e,d,hed,r,hr,eq⟩ := t.three_units hu v w
  have val (m : Fin 3 →₀ ℕ) :
      v.spFn (↑(∏ i, w i ^ m i) : B) = p.spFn (powerProduct b m) := by
    rw [← hf]
    simp only [powerProduct,Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow]
    rfl
  have base : (U.ι ≫ t.r.c.π).spFn r = p.spFn (ρ r) := by
    rw [← p.spFn_comp_map,show p = U.ι ≫ g from rfl,Category.assoc,hover]
  rw [val,val,base,← map_mul] at eq
  exact hed (exponents_eq hp hd ((isUnit_iff_ne_zero.mpr hr).map ρ) (spFn_injective p eq))

end DML
