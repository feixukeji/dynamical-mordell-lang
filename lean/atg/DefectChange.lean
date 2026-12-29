module

public import AttractionChange

@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open DML.Ramification OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

def OrderDefect {X : Scheme.{0}} (f : X ⟶ X) (d : ℕ) : Prop :=
  ∃ z ∈ maximalCycles f d, ¬ localIdeal f z 1 ≤ maximalIdeal (X.Os z)^d

private theorem localIdeal_one {X : Scheme.{0}} (f : X ⟶ X) (z : X) :
    localIdeal f z 1 = fibreIdeal f z := by
  have h : morphismIterate f 1 = f := by simp [morphismIterate]
  change fibreIdeal (morphismIterate f 1) z = fibreIdeal f z
  rw [h]

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [IsAlgClosed F]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] (q : Y ⟶ Sp F)
    (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)
    (f : X ⟶ X) [IsFinite f] (g : Y ⟶ Y) (he : g ≫ j = j ≫ f)

include sq he in
private theorem defect_at_iff (z : Y) (hz : IsClosed {j z}) (d : ℕ) :
    (¬ localIdeal g z 1 ≤ maximalIdeal (Y.Os z)^d) ↔
      (¬ localIdeal f (j z) 1 ≤ maximalIdeal (X.Os (j z))^d) := by
  rw [localIdeal_one, localIdeal_one, fibreIdeal_pow_iff π q j e sq f g he z hz d]

variable [AlgebraicGeometry.IsIntegral X] [Smooth π] (dim : topologicalKrullDim X = 2)
    (hf : f ≫ π = π) (hg : g ≫ q = q) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d)) (y : X)
    (hy : Order.height y = 1)

include sq he dim hf hg ha hd hp hy in
theorem orderDefect_change : OrderDefect g d ↔ OrderDefect f d := by
  constructor
  · rintro ⟨z,hz,hbad⟩
    have hz' := maximal_down π q j e sq f g he dim hf hg ha hd hp y hy hz
    exact ⟨j z,hz', (defect_at_iff π q j e sq f g he z hz'.1 d).mp hbad⟩
  · rintro ⟨w,hw,hbad⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq w
      (show Sp F from IsLocalRing.closedPoint F) (Subsingleton.elim ..)
    have hz' : z ∈ maximalCycles g d := maximal_up π q j e sq f g he (hz ▸ hw)
    exact ⟨z,hz', (defect_at_iff π q j e sq f g he z (hz.symm ▸ hw.1) d).mpr
      (by rw [hz]; exact hbad)⟩

end DML.Extension
