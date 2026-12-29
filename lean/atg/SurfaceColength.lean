module

public import BoxLength

/-! On a smooth surface, vanishing to order 2n costs at least n² in length. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

theorem regular_pair {R : Type} [CommRing R] [IsRegularLocalRing R] (h : embeddingDim R = 2) :
    ∃ x y : R, Prime x ∧ Prime y ∧ ¬ x ∣ y ∧
      maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y} := by
  obtain ⟨z,hi,he⟩ := parameter_basis R h
  have hp (j) : Prime (z j).val :=
    IsRegularLocalRing.prime_of_parameter R _ (z j).property fun ht =>
      hi.ne_zero j (((maximalIdeal R).toCotangent_eq_zero (z j)).mpr ht)
  have hr : range (fun i => (z i).val) = {(z 0).val,(z 1).val} := by
    ext a
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · rintro (rfl|h')
      · exact ⟨0,rfl⟩
      · exact ⟨1,h'.symm⟩
  rw [hr,Ideal.span_insert] at he
  refine ⟨_,_,hp 0,hp 1,?_,he⟩
  intro hd
  have hs : Ideal.span {(z 1).val} ≤ Ideal.span {(z 0).val} := by
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]; exact hd
  rw [sup_eq_left.mpr hs] at he
  have hh := Submodule.spanFinrank_span_le_ncard_of_finite
    (R := R) (Set.finite_singleton (z 0).val)
  rw [Ideal.submodule_span_eq,← he,← embeddingDim_eq_spanFinrank,h,Set.ncard_singleton] at hh
  omega

theorem quadratic_length {R : Type} [CommRing R] [IsRegularLocalRing R] [IsDomain R]
    (h : embeddingDim R = 2) (n : ℕ) {I : Ideal R} (hi : I ≤ maximalIdeal R ^ (n+n)) :
    (n : ℕ∞) * n ≤ Module.length R (R ⧸ I) := by
  obtain ⟨x,y,hx,hy,hne,he⟩ := regular_pair h
  rw [he] at hi
  have hb := hi.trans Ideal.sup_pow_add_le_pow_sup_pow
  have hh := length_box hx hy hne n n
  rw [← he,(Module.length_eq_one_iff (R := R) (M := R ⧸ maximalIdeal R)).mpr
    (isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out),mul_one] at hh
  rw [← hh,Module.length_quotient,Module.length_quotient]
  exact Order.coheight_anti hb

theorem surface_length {X : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
    (h : SmoothN π 2) (x : X) (hx : IsClosed {x}) (n : ℕ) {I : Ideal (X.Os x)}
    (hi : I ≤ maximalIdeal (X.Os x) ^ (n+n)) :
    (n : ℕ∞) * n ≤ Module.length (X.Os x) (X.Os x ⧸ I) := by
  have := h.smooth
  have := π.isRegularLocalRing x
  have := π.isDomain_os x
  have e := π.rdim_eq x
  rw [h.rdim,height_zero_of_closed hx,zero_add,Scheme.coheight_of_regular] at e
  exact quadratic_length (Nat.cast_injective (R := ℕ∞) e.symm) n hi

end DML.Ramification
