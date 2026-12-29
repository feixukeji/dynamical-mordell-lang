module

public import AvoidanceDML

/-! Singleton return fibres and finite totally invariant sets. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function

theorem finite_invariant_cycle {A : Type} (g : A → A) (hg : Function.Surjective g)
    {s : Set A} (hs : s.Finite) (he : ∀ z, g z ∈ s ↔ z ∈ s) {x : A} (hx : x ∈ s) :
    ∃ a : ℕ, 0 < a ∧ g^[a] x = x ∧ ∀ y, g^[a] y = x → y = x := by
  have := hs.to_subtype
  have hm : MapsTo g s s := fun z => (he z).mpr
  have hj : SurjOn g s s := by
    intro z hz
    obtain ⟨y,rfl⟩ := hg z
    exact ⟨y,(he _).mp hz,rfl⟩
  have hi := hm.restrict_inj.mp (Finite.injective_iff_surjective.mpr
    (hm.restrict_surjective_iff.mpr hj))
  obtain ⟨m,n,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨g^[i] x,hm.iterate i hx⟩ : s))
  have eq : g^[m] x = g^[n] x := congrArg Subtype.val heq
  have aux {i j : ℕ} (h : i < j) (e : g^[i] x = g^[j] x) :
      ∃ a : ℕ, 0 < a ∧ g^[a] x = x := by
    refine ⟨j-i,by omega,hi.iterate hm i (hm.iterate _ hx) hx ?_⟩
    rw [← iterate_add_apply,Nat.add_sub_of_le h.le,e]
  obtain ⟨a,ha,he'⟩ := (lt_or_gt_of_ne hne).elim (fun h => aux h eq) (fun h => aux h eq.symm)
  refine ⟨a,ha,he',?_⟩
  intro y hy
  have back (i : ℕ) : g^[i] y ∈ s → y ∈ s := by
    induction i with
    | zero => exact id
    | succ i ih => rw [iterate_succ_apply',he]; exact ih
  exact hi.iterate hm a (back a (hy.symm ▸ hx)) hx (hy.trans he'.symm)

variable {X C : Scheme.{0}} (f : X ⟶ X) [IsFinite f] [IsDominant f]

theorem exceptional_invariant :
    (⇑f) ⁻¹' exceptionalPoints f = exceptionalPoints f :=
  Set.ext fun _ => ⟨exceptional_back f,fun hz => exceptional_stable f hz 1⟩

theorem exceptional_period {z : X} (hc : IsClosed {z}) {a : ℕ} (ha : 0 < a)
    {s : Set X} (hs : s.Finite) (he : ∀ y, (⇑f)^[a] y ∈ s ↔ y ∈ s)
    (hz : z ∈ s) : z ∈ exceptionalPoints f := by
  obtain ⟨n,hn,h1,h2⟩ := finite_invariant_cycle _ (f.surjective.iterate a) hs he hz
  refine ⟨hc,a*n,Nat.mul_pos ha hn,?_,?_⟩
  · rwa [iterate_mul]
  · rwa [iterate_mul]

omit [IsFinite f] [IsDominant f] in
theorem exceptional_lift (g : C ⟶ C) [IsFinite g] [IsDominant g] (j : C ⟶ X) [IsFinite j]
    (b : ℕ) (he : g ≫ j = j ≫ morphismIterate f b) {z : C}
    (hz : j z ∈ exceptionalPoints f) : z ∈ exceptionalPoints g := by
  obtain ⟨hc,a,ha,hp,hu⟩ := hz
  have iff' (w : X) (n : ℕ) : (⇑f)^[a*n] w = j z ↔ w = j z := by
    induction n generalizing w with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,iterate_add_apply,ih]
      exact ⟨hu _,fun h => by rw [h,hp]⟩
  refine exceptional_period g (IntegralFibers.reflects_closed j z hc) ha
    (j.finite_preimage_singleton (j z)) ?_ rfl
  intro y
  change j ((⇑g)^[a] y) = j z ↔ j y = j z
  rw [← iterate_apply,← Scheme.Hom.comp_apply,repeated_map g j f he,Scheme.Hom.comp_apply,
    iterate_apply,Nat.mul_comm b a,iff']

end DML.Ramification
