module

public import StalkDML
public import ReductionSection

/-! Translate the local-ring criterion to scheme morphisms. Only the
closed-point support of an integral predecessor needs to be specified.
The scheme may be singular and the predecessors need not be compatible. -/
@[expose] public noncomputable section
namespace DML.Stalk
open AlgebraicGeometry CategoryTheory Set IsLocalRing

variable {X : Scheme.{0}} {S : Type} [CommRing S] [IsLocalRing S]

def germ (z : X) : Sp (X.Os z) ⟶ X := X.fromSpecStalk z

instance (z : X) : Mono (germ z) := inferInstanceAs (Mono (X.fromSpecStalk z))

theorem germ_closed (z : X) : germ z (closedPoint (X.Os z)) = z :=
  Scheme.fromSpecStalk_closedPoint

theorem factor_at (z : X) (u : Sp S ⟶ X) (h : u (closedPoint S) = z) :
    ∃ e : X.Os z →+* S, IsLocalHom e ∧ Sp.map e ≫ germ z = u := by
  subst z
  exact ⟨(Scheme.stalkClosedPointTo u).hom,Scheme.isLocalHom_stalkClosedPointTo' u,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk u⟩

theorem iterate_stalk {z : X} (F : X ⟶ X) (f : X.Os z →+* X.Os z)
    (hf : Sp.map f ≫ germ z = germ z ≫ F) (n : ℕ) :
    Sp.map (f^n) ≫ germ z = germ z ≫ morphismIterate F n := by
  induction n with
  | zero =>
    rw [morphismIterate,show f^0 = RingHom.id _ from rfl,Sp.map_id,Category.id_comp,Category.comp_id]
  | succ n ih =>
    rw [morphismIterate,show f^(n+1) = (f^n).comp f from pow_succ _ _,Sp.map_comp,
      Category.assoc,hf,← Category.assoc,ih,Category.assoc]

def HasPredecessors (F : X ⟶ X) (u : Sp S ⟶ X) : Prop :=
  ∀ d : ℕ, ∃ v : Sp S ⟶ X, v (closedPoint S) = u (closedPoint S) ∧
    v ≫ morphismIterate F d = u

theorem deep_of_segments {z : X} (F : X ⟶ X) (f : X.Os z →+* X.Os z)
    (hf : Sp.map f ≫ germ z = germ z ≫ F)
    (u : Sp S ⟶ X) (hu : u (closedPoint S) = z)
    (x : X.Os z →+* S) (hx : Sp.map x ≫ germ z = u)
    (back : HasPredecessors F u) : Deep f x := by
  intro d
  obtain ⟨v,hv,hd⟩ := back d
  obtain ⟨y,hy,ey⟩ := factor_at z v (hv.trans hu)
  refine ⟨y,hy,?_⟩
  have eq : Sp.map (y.comp (f^d)) = Sp.map x := by
    rw [← cancel_mono (germ z),Sp.map_comp,Category.assoc,iterate_stalk F f hf,
      ← Category.assoc,ey,hd,hx]
  simpa only [Sp.pre_map] using congrArg Sp.pre eq

theorem germ_equations {z : X} (T : Set X) (ht : IsClosed T) :
    ∃ E : Set (X.Os z), ∀ w : Sp (X.Os z), germ z w ∈ T ↔
      ∀ r ∈ E, r ∈ (show PrimeSpectrum (X.Os z) from w).asIdeal := by
  have h : IsClosed ((germ z) ⁻¹' T) := ht.preimage (germ z).continuous
  obtain ⟨E,he⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus (R := X.Os z) _).mp h
  refine ⟨E,fun w => ?_⟩
  change w ∈ (germ z) ⁻¹' T ↔ _
  rw [he]
  exact PrimeSpectrum.mem_zeroLocus _ _

/-- The fixed-reduction-class version of the local backward lemma,
expressed entirely in terms of morphisms and the arithmetic ring. -/
theorem return_dml [IsLocallyNoetherian X] [Finite (ResidueField S)]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {d : ℕ} (ram : maximalIdeal S ^ d ≤ Ideal.span {(p:S)})
    (sep : ∀ a : S, (∀ v : S →+ ℤ_[p], v a = 0) → a = 0)
    (F : X ⟶ X) (u : Sp S ⟶ X) (fix : F (u (closedPoint S)) = u (closedPoint S))
    (back : HasPredecessors F u) (η : PrimeSpectrum S) (hη : η.asIdeal = ⊥)
    (T : Set X) (ht : IsClosed T) : Visits F (u η) T := by
  let z := u (closedPoint S)
  obtain ⟨x,hl,hx⟩ := factor_at z u rfl
  obtain ⟨f,hlf,hf⟩ := factor_at (S := X.Os z) z (germ z ≫ F) (by
    change F (germ z (closedPoint (X.Os z))) = z
    rw [germ_closed]
    exact fix)
  have : IsNoetherianRing (X.Os z) := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk z))
  have : Finite (ResidueField (X.Os z)) :=
    Finite.of_injective _ (ResidueField.map x).injective
  obtain ⟨E,hE⟩ := germ_equations (z := z) T ht
  have hd := deep_dml hp ram sep f x (deep_of_segments F f hf u rfl x hx back) E
  have he (n : ℕ) : (⇑F)^[n] (u η) ∈ T ↔ ∀ r ∈ E, x ((f^n) r) = 0 := by
    have hn : Sp.map (x.comp (f^n)) ≫ germ z = u ≫ morphismIterate F n := by
      rw [Sp.map_comp,Category.assoc,iterate_stalk F f hf,← Category.assoc,hx]
    rw [← iterate_apply]
    change (u ≫ morphismIterate F n) η ∈ T ↔ _
    rw [← hn]
    change germ z (Sp.map (x.comp (f^n)) η) ∈ T ↔ _
    rw [hE]
    change (∀ r ∈ E, x ((f^n) r) ∈ η.asIdeal) ↔ _
    rw [hη]
    rfl
  unfold Visits
  simp only [he]
  exact hd

end DML.Stalk
