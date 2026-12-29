module
public import MaximalCycle
public import PlaneGeometry

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane

theorem maximalCycles_iterate_subset {X : Scheme.{0}} (f : X ⟶ X)
    (d n : ℕ) (hn : 0 < n) :
    maximalCycles (morphismIterate f n) (d^n) ⊆ maximalCycles f d := by
  rintro z ⟨hz, a, ha, he, hu, ht⟩
  have he' (x : X) : (⇑(morphismIterate f n))^[a] x = (⇑f)^[n*a] x := by
    rw [← iterate_apply, iterate_mul_hom, iterate_apply]
  refine ⟨hz, n*a, Nat.mul_pos hn ha, (he' z).symm.trans he, ?_, ?_⟩
  · intro w hw
    exact hu w ((he' w).trans hw)
  · rw [iterate_mul_hom, ← pow_mul] at ht
    exact ht

set_option backward.isDefEq.respectTransparency false in
private theorem localIdeal_comp_bound {X : Scheme.{0}} (f g : X ⟶ X) (z : X)
    (a b : ℕ) (hf : localIdeal f z 1 ≤ maximalIdeal (X.Os z)^a)
    (hg : localIdeal g (f z) 1 ≤ maximalIdeal (X.Os (f z))^b) :
    localIdeal (f ≫ g) z 1 ≤ maximalIdeal (X.Os z)^(a*b) := by
  have hi (h : X ⟶ X) (x : X) : localIdeal h x 1 = DML.Extension.fibreIdeal h x := by
    exact congrArg (fun m : X ⟶ X =>
      (maximalIdeal (X.Os (m x))).map (m.mapOs x))
        (show morphismIterate h 1 = h by simp [morphismIterate])
  rw [hi] at hf hg
  rw [hi, DML.Extension.fibre_comp]
  calc
    _ ≤ ((maximalIdeal (X.Os (f z)))^b).map (f.mapOs z) := Ideal.map_mono hg
    _ = ((maximalIdeal (X.Os (f z))).map (f.mapOs z))^b := Ideal.map_pow _ _ _
    _ ≤ (maximalIdeal (X.Os z)^a)^b := pow_le_pow_left' hf _
    _ = _ := by rw [← pow_mul]

set_option backward.isDefEq.respectTransparency false in
theorem maximalCycles_localIdeal_iterate {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (h : ∀ z ∈ maximalCycles f d,
      localIdeal f z 1 ≤ maximalIdeal ((space K).Os z)^d) :
    ∀ n : ℕ, ∀ z ∈ maximalCycles f d,
      localIdeal (morphismIterate f n) z 1 ≤ maximalIdeal ((space K).Os z)^(d^n) := by
  classical
  have := integral K
  have := (rank_two (base K) (surface K)).smooth
  have : IsProjective (base K) := inferInstance
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun x => by
    rw [(rank_two (base K) (surface K)).rdim, (rank_two (base K) (surface K)).rdim])
  have hr := polarized_rank (base K) (surface K) f hf (ample K) hd hp
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero, pow_one]
    unfold localIdeal
    exact map_maximalIdeal_le _
  | succ n ih =>
    intro z hz
    have hf' := h z hz
    have hg' := ih (f z) (maximal_forward f (base K) (surface K) hd hr hz)
    rw [pow_succ']
    rw [iterate_first]
    exact localIdeal_comp_bound f (morphismIterate f n) z d (d^n) hf' hg'

end DML.Ramification
