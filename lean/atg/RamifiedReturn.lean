module

public import StalkReturn
public import OAI.NumberTheory.Transcendence.Arith.Local.Adic
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! §12.4 for a finite extension of ℚ_p, including ramified extensions.
A return with fixed reduction suffices. All other time classes use
inverse images of the target along earlier iterates. -/
@[expose] public noncomputable section
namespace DML.Stalk
open AlgebraicGeometry CategoryTheory IsLocalRing Function
open OAI.NumberTheory.Transcendence.Arith.Local

variable {X : Scheme.{0}} {p : ℕ} [Fact p.Prime]

theorem separates {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    {ι : Type} (b : Module.Basis ι A S) (e : A ≃+* ℤ_[p]) (a : S)
    (h : ∀ u : S →+ ℤ_[p], u a = 0) : a = 0 := by
  apply b.ext_elem
  intro i
  have he := h (e.toAddEquiv.toAddMonoidHom.comp (b.coord i).toAddMonoidHom)
  rw [map_zero,Finsupp.zero_apply]
  exact e.injective (he.trans (map_zero e).symm)

theorem ramification (S : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [CharZero S] (p : ℕ) (hp : 0 < p) :
    ∃ d : ℕ, maximalIdeal S ^ d ≤ Ideal.span {(p:S)} := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hn : Ideal.span {(p:S)} ≠ ⊥ := by simpa using hp.ne'
  obtain ⟨d,hd⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hn hπ
  exact ⟨d,by rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ,
    Ideal.span_singleton_pow,hd]⟩

theorem cycle_dml {S : Type} [CommRing S] [IsLocalRing S] [Finite (ResidueField S)]
    [IsLocallyNoetherian X] (hp : 2 < p) {d : ℕ}
    (ram : maximalIdeal S ^ d ≤ Ideal.span {(p:S)})
    (sep : ∀ a : S, (∀ v : S →+ ℤ_[p], v a = 0) → a = 0)
    (F : X ⟶ X) (u : Sp S ⟶ X) {a : ℕ} (ha : 0 < a)
    (fix : morphismIterate F a (u (closedPoint S)) = u (closedPoint S))
    (back : HasPredecessors (morphismIterate F a) u)
    (η : PrimeSpectrum S) (hη : η.asIdeal = ⊥)
    (T : Set X) (ht : IsClosed T) : Visits F (u η) T := by
  apply PeriodicTail.of_classes ha
  intro i
  have hd := return_dml hp ram sep (morphismIterate F a) u fix back η hη
    ((⇑F)^[i.val] ⁻¹' T) (ht.preimage (F.continuous.iterate _))
  have he : (⇑(morphismIterate F a)) = (⇑F)^[a] := funext (iterate_apply F a)
  unfold Visits at hd
  simp only [he,Set.mem_preimage,← iterate_mul,← iterate_add_apply,Nat.add_comm i.val] at hd
  exact hd

variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

/-- No integrality, norm estimate or local Taylor expansion is required
as input from the caller. The index a can be any positive return time. -/
theorem local_field_dml [IsLocallyNoetherian X] (hp : 2 < p)
    (F : X ⟶ X) (u : Sp (integers L) ⟶ X) {a : ℕ} (ha : 0 < a)
    (fix : morphismIterate F a (u (closedPoint (integers L))) = u (closedPoint (integers L)))
    (back : HasPredecessors (morphismIterate F a) u)
    (T : Set X) (ht : IsClosed T) :
    Visits F (u (⟨⊥,inferInstance⟩ : PrimeSpectrum (integers L))) T := by
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have : CharZero L := charZero (p := p) L
  have : Finite (ResidueField (integers L)) := inferInstanceAs (Finite (res L))
  obtain ⟨d,hd⟩ := ramification (integers L) p (by omega)
  exact cycle_dml hp hd
    (separates (Module.Free.chooseBasis ℤ_[p] (integers L)) (RingEquiv.refl _))
    F u ha fix back ⟨⊥,inferInstance⟩ rfl T ht

end DML.Stalk
