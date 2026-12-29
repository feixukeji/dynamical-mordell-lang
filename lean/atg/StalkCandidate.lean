module

public import RamifiedReturn
public import LocalObstruction

/-! Geometric use of the stalk criterion. Every lift of an actual orbit
point with periodic reduction misses some depth of integral predecessors. -/
@[expose] public noncomputable section
namespace DML.OrbitModel
open AlgebraicGeometry CategoryTheory IsLocalRing Set Function

variable {t : ArithmeticCandidate} (M : OrbitModel t)

theorem locally_noetherian : IsLocallyNoetherian M.W := by
  have := Algebra.FiniteType.isNoetherianRing ℤ M.A
  have : IsLocallyNoetherian M.V.toScheme := LocallyOfFiniteType.isLocallyNoetherian M.V.ι
  exact LocallyOfFiniteType.isLocallyNoetherian M.w

theorem generic_nonperiodic (n : ℕ) :
    ¬ Visits M.F (M.r ((⇑t.r.c.f)^[n] t.r.c.x))
      (closure (M.r '' (t.r.c.chain.layer 0).carrier)) := by
  have hη : IsPreimmersion (M.e ≫ M.V.ι) := by
    rw [M.generic]
    exact IsPreimmersion.of_isLocalization (nonZeroDivisors M.A)
  have hpre := IsPreimmersion.of_comp M.e M.V.ι
  have hr : IsPreimmersion M.r := MorphismProperty.of_isPullback M.square.flip hpre
  let T := (t.r.c.chain.layer 0).carrier
  have he : M.r ⁻¹' closure (M.r '' T) = T :=
    (M.r.isEmbedding.isInducing.closure_eq_preimage_closure_image T).symm.trans
      (t.r.c.chain.layer 0).minimal.closed.closure_eq
  have hc : Semiconj M.r t.r.c.f M.F := by
    intro z
    rw [← Scheme.Hom.comp_apply,← M.compatible,Scheme.Hom.comp_apply]
  intro h
  have hd := Visits.of_shift n (f := (⇑t.r.c.f)) (x := t.r.c.x) (Y := T) (by
    unfold Visits at h ⊢
    have eq (i : ℕ) : (⇑M.F)^[i] (M.r ((⇑t.r.c.f)^[n] t.r.c.x)) ∈ closure (M.r '' T) ↔
        (⇑t.r.c.f)^[i] ((⇑t.r.c.f)^[n] t.r.c.x) ∈ T := by
      rw [← hc.iterate_right i,← mem_preimage,he]
    change PeriodicTail (fun i => (⇑M.F)^[i] (M.r ((⇑t.r.c.f)^[n] t.r.c.x)) ∈ closure (M.r '' T)) at h
    simpa only [eq] using h)
  apply t.r.c.aperiodic (a := 1) Nat.zero_lt_one 0 0
  · simp only [one_mul,Nat.add_zero]
    exact (t.r.c.chain.layer 0).minimal.hits
  · simp only [one_mul,Nat.add_zero]
    exact hd

theorem missing_depth {S : Type} [CommRing S] [IsLocalRing S] [Finite (ResidueField S)]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {d : ℕ}
    (ram : maximalIdeal S ^ d ≤ Ideal.span {(p:S)})
    (sep : ∀ a : S, (∀ v : S →+ ℤ_[p], v a = 0) → a = 0)
    (u : Sp S ⟶ M.W) (η : PrimeSpectrum S) (hη : η.asIdeal = ⊥)
    {n : ℕ} (hgen : u η = M.r ((⇑t.r.c.f)^[n] t.r.c.x))
    {a : ℕ} (ha : 0 < a)
    (fix : morphismIterate M.F a (u (closedPoint S)) = u (closedPoint S)) :
    ¬ Stalk.HasPredecessors (morphismIterate M.F a) u := by
  have := M.locally_noetherian
  intro back
  apply M.generic_nonperiodic n
  rw [← hgen]
  exact Stalk.cycle_dml hp ram sep _ u ha fix back η hη _ isClosed_closure

end DML.OrbitModel
