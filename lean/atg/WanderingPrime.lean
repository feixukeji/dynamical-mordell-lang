module

public import JacobianPrime

/-! A finite surface endomorphism preserves prime curves. For a
wandering critical curve one can discard all finitely many other
critical primes, and in fact every prescribed proper closed set. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order TopologicalSpace Filter
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    (hd : topologicalKrullDim X = 2) (f : X ⟶ X)

/-- Curve generic points are encoded by height one in the
specialization order used by Lean. -/
def primes (f : X ⟶ X) : Set X := {x | height x = 1 ∧ ¬ f.EtaleAt x}

omit [AlgebraicGeometry.IsIntegral X] in
include π in
theorem height_image [LocallyOfFiniteType π] [IsFinite f] (x : X) :
    height (f x) = height x := by
  refine le_antisymm (π.height_apply_le f x) (height_le_height_apply_of_strictMono f ?_ x)
  intro y z h
  have hs : f z ⤳ f y := Specializes.map h.le f.continuous
  exact lt_iff_le_not_ge.mpr ⟨hs,fun he =>
    h.ne (IntegralFibers.incomparable f h.le (hs.antisymm he).eq).symm⟩

omit [AlgebraicGeometry.IsIntegral X] in
include π in
theorem height_iterate [LocallyOfFiniteType π] [IsFinite f] (x : X) (n : ℕ) :
    height ((⇑f)^[n] x) = height x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',height_image π,ih]

include hd in
theorem generic_height : height (genericPoint X) = 2 := by
  apply WithBot.coe_eq_coe.mp
  exact (Scheme.dim_eq_height (x := genericPoint X)
    (fun z => genericPoint_specializes z)).symm.trans hd

include π hd in
theorem finite_primes_in [LocallyOfFiniteType π] [AlgebraicGeometry.IsNoetherian X]
    {S : Set X} (hs : IsClosed S) (hn : genericPoint X ∉ S) :
    {x ∈ S | height x = 1}.Finite := by
  obtain ⟨C,hfin,hcl,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  let _ := hfin.to_subtype
  let g (c : C) := (hi c c.property).genericPoint
  apply (finite_range g).subset
  rintro x ⟨hx,h1⟩
  obtain ⟨B,hb,hxB⟩ := he.le hx
  let b : C := ⟨B,hb⟩
  have hg : IsGenericPoint (g b) B := (hi B hb).isGenericPoint_genericPoint (hcl B hb)
  have hle : x ≤ g b := hg.specializes hxB
  refine ⟨b,?_⟩
  have hn' : g b ≠ genericPoint X := by
    intro h
    apply hn
    rw [← h]
    exact he.ge ⟨B,hb,hg.mem⟩
  have hlt : g b < genericPoint X :=
    lt_iff_le_not_ge.mpr ⟨genericPoint_specializes _,fun h =>
      hn' ((show g b ⤳ genericPoint X from h).antisymm (genericPoint_specializes _)).eq⟩
  have h2 := height_strictMono hlt (π.height_lt_top _)
  rw [generic_height hd] at h2
  by_contra hn''
  have h : x < g b := lt_iff_le_not_ge.mpr ⟨hle,fun he =>
    hn'' ((show g b ⤳ x from hle).antisymm he).eq⟩
  have h' := height_strictMono h (π.height_lt_top _)
  rw [h1] at h'
  exact h2.not_ge ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h')

include π hd in
theorem primes_finite [CharZero K] [Smooth π] [AlgebraicGeometry.IsNoetherian X]
    [IsDominant f] (hf : f ≫ π = π) : (primes f).Finite := by
  have ho : IsOpen {x | f.EtaleAt x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => Scheme.Hom.EtaleAt.eventually hx
  exact (finite_primes_in π hd ho.isClosed_compl
    (fun h => h (etale_generic π (rank_two π hd) f hf))).subset fun _ hx => ⟨hx.2,hx.1⟩

theorem finite_orbit_of_repeat {A : Type*} {g : A → A} {x : A}
    (h : ¬ Injective (fun n : ℕ => g^[n] x)) :
    (range (fun n : ℕ => g^[n] x)).Finite := by
  obtain ⟨i,p,hp,he⟩ := repeat_pair h
  change g^[p+i] x = g^[i] x at he
  apply ((finite_Iio (p+i)).image (fun n => g^[n] x)).subset
  rintro _ ⟨n,rfl⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p+i
    · exact ⟨n,hn,rfl⟩
    have eq : g^[n] x = g^[n-p] x := by
      conv_lhs => rw [show n = (n-(p+i))+(p+i) by omega,iterate_add_apply,he]
      rw [← iterate_add_apply,show n-(p+i)+i = n-p by omega]
    exact Set.mem_of_eq_of_mem eq (ih (n-p) (by omega))

include π hd in
theorem wandering [LocallyOfFiniteType π] [IsFinite f]
    (x : X) (hx : height x = 1) (h : hull f (f x) = univ) :
    Function.Injective (fun n : ℕ => (⇑f)^[n] x) := by
  by_contra hi
  let S := range (fun n : ℕ => (⇑f)^[n] x)
  have hfin : S.Finite := finite_orbit_of_repeat hi
  have sub : hull f (f x) ⊆ ⋃ z ∈ S, closure {z} := by
    apply hull_subset (hfin.isClosed_biUnion fun _ _ => isClosed_closure)
    intro n
    exact mem_iUnion₂.mpr ⟨_,⟨n+1,rfl⟩,subset_closure rfl⟩
  obtain ⟨y,⟨n,rfl⟩,hy⟩ := mem_iUnion₂.mp (sub (h.ge (mem_univ (genericPoint X))))
  have he : (⇑f)^[n] x = genericPoint X := ((specializes_iff_mem_closure.mpr hy).antisymm (genericPoint_specializes _)).eq
  have hh := height_iterate π f x n
  rw [he,generic_height hd,hx] at hh
  exact (by decide : (2 : ℕ∞) ≠ 1) hh

end DML.Ramification
