module

public import SurfaceEquations

/-! A section on an integral projective curve is determined by
more distinct geometric points than its degree. Both bounded-height
samples and rational orbit samples will determine the same kernel. -/
@[expose] public noncomputable section
namespace DML.Equations
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {C X : Scheme.{0}} {L : Type} [Field L]

theorem zero_count {s : C.Raw} (hz : FiniteZeros s) {n : ℕ} (p : Fin n → C)
    (hi : Function.Injective p) (hu : ∀ i, ¬ IsUnit (s (p i))) : n ≤ zeros s := by
  classical
  let F := hz.finite.toFinset
  have hsub : ∀ i, p i ∈ F := fun i =>
    hz.finite.mem_toFinset.mpr fun he => hu i ((vanishing_eq_zero _).mp he)
  have hle := Fintype.card_le_of_injective (fun i => (⟨p i,hsub i⟩ : F))
    (fun _ _ h => hi (congrArg Subtype.val h))
  rw [Fintype.card_fin,Fintype.card_coe] at hle
  apply hle.trans
  change F.card ≤ ∑ᶠ x, (vanishing s x).toNat
  rw [finsum_eq_sum_of_support_subset (s := F),Finset.card_eq_sum_ones]
  · exact Finset.sum_le_sum fun x hx =>
      ENat.toNat_pos (hz.finite.mem_toFinset.mp hx) (hz.length x).ne
  · exact fun x hx => hz.finite.mem_toFinset.mpr fun he => hx (congrArg ENat.toNat he)

theorem eval_on_curve (x : X) (p : X.pt L) (hp : p.support ∈ closure {x})
    (s : X.Raw) (h : (incl x).rawMap s = 0) : p.eval s = 0 := by
  obtain ⟨z,hz⟩ := (locus_range x).ge hp
  rw [Scheme.pt.eval_eq_zero_iff]
  apply mem_nonunits_iff.mpr
  intro hu
  have e := ((incl x).isUnit_rawMap s z).mpr (by rwa [hz])
  exact e.ne_zero (congrFun h z)

theorem zero_on_curve [IsAlgClosed L] (π : X ⟶ Sp L) [IsProjective π]
    (x : X) (hx : Order.height x = 1) {H : X.Line} {m B : ℕ}
    (hd : weight H x ≤ B) {s : X.Raw} (hs : (H^m).Reg s)
    (p : Fin (m*B+1) → X.pt L) (hp : ∀ i, (p i).support ∈ closure {x})
    (hi : Function.Injective fun i => (p i).support) :
    (∀ i, (p i).eval s = 0) ↔ (incl x).rawMap s = 0 := by
  refine ⟨fun h => ?_,fun h i => eval_on_curve x _ (hp i) _ h⟩
  by_contra hn
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  choose z hz using fun i => (locus_range x).ge (hp i)
  have hz' : Function.Injective z := fun i j e => hi
    ((hz i).symm.trans ((congrArg (incl x) e).trans (hz j)))
  have hdim := locus_dim x hx
  have hf := finiteZeros (incl x ≫ π) hdim.le (hs.pull _) hn
  have hc := zero_count hf z hz' (by
    intro i hu
    have h' := ((incl x).isUnit_rawMap s (z i)).mp hu
    rw [hz] at h'
    exact mem_nonunits_iff.mp (((p i).eval_eq_zero_iff _).mp (h i)) h')
  have e := degree_eq_zeros (incl x ≫ π) hdim (hs.pull _) hn
  rw [map_pow,Numeric.power_degree (incl x ≫ π) hdim] at e
  have hle := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg m)
  unfold weight at hle
  rw [e,← Nat.cast_mul] at hle
  exact (by omega : ¬m*B+1 ≤ m*B) (hc.trans (by exact_mod_cast hle))

end DML.Equations
