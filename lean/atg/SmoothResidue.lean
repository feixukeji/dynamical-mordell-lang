module

public import ArithmeticEmbedding

/-! Interpolation after a finite residue orbit enters its cycle.
All iterates are smooth, so Hensel lifting gives every predecessor
needed by the stalk criterion. No dimension bound is used. -/
@[expose] public noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
variable {X : Scheme.{0}}

theorem residue_return {k : Type} [Field k] [Finite (Sp k ⟶ X)]
    (F : X ⟶ X) (x : Sp k ⟶ X) :
    ∃ m a : ℕ, 0 < a ∧ (x ≫ morphismIterate F m) ≫ morphismIterate F a =
      x ≫ morphismIterate F m := by
  let u (n : ℕ) := x ≫ morphismIterate F n
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite u
  obtain ⟨m,n,hlt,e⟩ : ∃ m n, m < n ∧ u m = u n := by
    rcases hne.lt_or_gt with h|h
    · exact ⟨_,_,h,he⟩
    · exact ⟨_,_,h,he.symm⟩
  have add (d : ℕ) : u m ≫ morphismIterate F d = u (m+d) := by
    induction d with
    | zero => rw [morphismIterate,Category.comp_id,Nat.add_zero]
    | succ d ih => rw [morphismIterate,← Category.assoc,ih]; exact Category.assoc _ _ _
  exact ⟨m,n-m,by omega,(add _).trans (by rw [Nat.add_sub_of_le hlt.le]; exact e.symm)⟩

theorem smooth_residue [IsLocallyNoetherian X] {S k : Type}
    [CommRing S] [HenselianLocalRing S] [Finite (ResidueField S)]
    [Field k] [Finite (Sp k ⟶ X)] (ρ : S →+* k) [IsLocalHom ρ] (hs : Surjective ρ)
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {d : ℕ}
    (ram : maximalIdeal S ^ d ≤ Ideal.span {(p:S)})
    (sep : ∀ a : S, (∀ v : S →+ ℤ_[p], v a = 0) → a = 0)
    (F : X ⟶ X) [Smooth F] (u : Sp S ⟶ X)
    (η : PrimeSpectrum S) (hη : η.asIdeal = ⊥) (Y : Set X) (hy : IsClosed Y) :
    Visits F (u η) Y := by
  obtain ⟨m,a,ha,h⟩ := residue_return F (Sp.map ρ ≫ u)
  let w := u ≫ morphismIterate F m
  let G := morphismIterate F a
  have he : (Sp.map ρ ≫ w) ≫ G = Sp.map ρ ≫ w := by
    unfold w G
    rwa [Category.assoc (Sp.map ρ) u] at h
  have back := Stalk.smooth_predecessors ρ hs G w
    (Stalk.smooth_iterate F _ (fun i _ => F.smoothAt _)) he
  have fix : G (w (closedPoint S)) = w (closedPoint S) := by
    let y : X.pt S := ⟨w⟩
    have ht : G.pt (y.map ρ) = y.map ρ := Scheme.pt.ext he
    have hh := congrArg Scheme.pt.support ht
    rw [Scheme.pt.support_pt,y.support_map] at hh
    exact hh
  have hf := Stalk.cycle_dml hp ram sep F w ha fix back η hη Y hy
  apply Visits.of_shift m
  rw [← iterate_apply]
  exact hf

end DML.Reduction
